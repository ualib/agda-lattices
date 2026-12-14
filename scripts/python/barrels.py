#!/usr/bin/env python3
"""
File: scripts/python/barrels.py

Description: Keep the library's barrel layout, and keep slow modules out of
  its barrels.

  A *barrel* lets a reader import a family of modules at once, and defines
  nothing itself: once its comments and pragmas are set aside, its code is
  module headers (its own, and perhaps ``module _ {α : Level} where`` around
  an import that needs a parameter), import statements, and ``open``
  statements.  The full build does not need barrels, since ``make check``
  type-checks the generated aggregator, ``src/EverythingLattices.agda``, which
  imports every module directly; so what a barrel imports is paid for only by
  whoever imports the barrel.

  The layout (CONTRIBUTING.md, "Cost and barrels") is as follows.  A module that
  has a directory of its own name is a barrel, and re-exports the modules
  directly under that directory, what its theme declares first living in
  ``M.Basic``; the root barrel ``Lattices`` re-exports the top-level modules
  and barrels.  A module is re-exported whole, or with a ``using`` or
  ``hiding`` list where a name would be ambiguous or a module declares names
  for its own proofs.  Three kinds of module stay out: a heavy module and one
  that reaches it, an example, and a module whose names would clash.  A
  module whose own check takes 3 s or more is *heavy*: its front matter says
  ``check-cost: heavy``, its prose states the cost, it stays in the build,
  and no barrel imports it.  A module that imports a heavy module, directly
  or through others, is heavy too, without a marker of its own.

  This checker reads files and never times anything, so CI stays
  deterministic.  It fails in the following cases:

  +  a barrel reaches a marked module through its imports (the report names
     the barrel, the import, and the chain from the barrel to the module);
  +  a module that has a directory with a module in it is not a barrel;
  +  a module is not re-exported whole by the barrel of its directory, and the
     allowlist (``barrels-allowlist``, beside this file) does not give it a
     reason that holds: ``heavy`` (it is marked), ``heavy-by-reach`` (it
     reaches a marked module), ``example`` (it is under an ``Examples``
     namespace), ``clash`` (the barrel leaves it out, since its names would be
     ambiguous), or ``partly`` (the barrel re-exports it with a ``using``,
     ``hiding`` or ``renaming`` list); an entry that names no module, or whose
     reason no longer holds, fails too;
  +  a module imports the barrel of its own directory or of a directory above
     it, which Agda rejects as a cycle as soon as the barrel re-exports it;
  +  a marked module is missing from the generated aggregator, so the build
     no longer checks it;
  +  a ``check-cost`` entry the checker would not honor (a value other than
     ``heavy``, or a front-matter line that mentions the marker but is not
     read as it);
  +  a module it cannot classify (no front matter, no module header or one
     that disagrees with the path, an import statement it cannot parse, an
     ``import`` it did not read as a statement, an import of a module of the
     library with no file).  Each of these could hide a barrel, a marker, or
     an edge, so each is counted, printed, and fails.

  Barrels are found by the shape of their code, not by ``public``.  Imports
  before a parameterized header are allowed.  What is code is what Agda reads
  as code (``_utils/literate.py`` follows its reader of literate Markdown and
  its lexer's comments), so fences hidden in HTML comments are code; plain
  ``.agda`` modules under the root are read too, all of them code, though they
  have no front matter to carry a marker.

  ``--audit LOG …`` is the cheap answer to a marker outliving the slowness it
  records.  It reads ``make profile`` logs run with ``--profile=modules`` (one
  run per log; the last table in a log is the one read) and lists the modules
  at or over the threshold without a marker, and the marked modules under it.
  It never gates.  Given several logs it takes each module's least time,
  because a module's figure depends on the core that ran it.

Usage::

    python3 scripts/python/barrels.py                  # check src/
    python3 scripts/python/barrels.py --list           # and list the census
    python3 scripts/python/barrels.py --json           # machine-readable
    python3 scripts/python/barrels.py --audit run1.log run2.log run3.log

Exit status is 0 when clean, 1 when anything above fails, and 2 on a usage or
IO error (an unreadable module, aggregator, allowlist, or log).

Design Principles:
  Pure core, effectful shell.  Classification, the graph, the chains, the
  layout rules and the audit are total functions of the texts read; reading
  files, printing and the exit status happen only in ``main``.

Provenance:
  Adapted from ualib/agda-algebras, scripts/python/barrels.py at commit
  1590693 (issue 603 there).  See NOTICE.  The reading of modules, the import
  graph, the chains, the marker checks and the audit are unchanged.  The
  frozen ``Legacy/`` tree, which this library does not have, gave way to the
  layout rules (a module with a directory is a barrel, coverage with the
  allowlist, imports upward); the aggregator is ``EverythingLattices.agda``.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import re
import sys
from dataclasses import dataclass
from enum import Enum
from itertools import takewhile
from pathlib import Path
from types import MappingProxyType
from typing import Mapping, Optional, Sequence

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

from _utils import ErrorType, PipelineError, Result  # noqa: E402
from _utils.agda_imports import (  # noqa: E402
    ImportStmt,
    collect_statements,
    parse_statement,
    split_semicolons,
    take_balanced,
)
from _utils.file_ops import read_text  # noqa: E402
from _utils.literate import (  # noqa: E402
    clean_code_lines,
    file_code_lines,
    front_matter,
    front_matter_end,
    gather_files,
)


# =============================================================================
# The policy's constants
# =============================================================================

#: The front-matter entry that declares a module heavy, and its one value.
MARKER = "check-cost"
HEAVY = "heavy"

#: The policy's line, in seconds of a module's own check time under
#: ``--profile=modules`` from an empty build.  Only ``--audit`` reads it; the
#: gate reads markers.
THRESHOLD = 3.0

#: The generated aggregator, which is what ``make check`` checks.
AGGREGATORS = ("EverythingLattices.agda",)

#: The reasons the allowlist may give for a module its barrel does not
#: re-export whole.
REASONS = ("heavy", "heavy-by-reach", "example", "clash", "partly")

#: The default allowlist, beside this file.
ALLOWLIST = _SCRIPT_DIR / "barrels-allowlist"

_IMPORT_KEYWORDS = frozenset({"open import", "import"})


# =============================================================================
# Immutable data model
# =============================================================================

class Shape(Enum):
    """What a module's code consists of, apart from comments and pragmas."""

    BARREL = "barrel"              # the header and imports
    HEADER_ONLY = "header only"    # defines and imports nothing: nothing to check
    MODULE = "module"              # anything more


@dataclass(frozen=True)
class Edge:
    """One import statement: where it is, what it imports, and whether it
    re-exports (``public``)."""

    line: int
    target: str
    public: bool
    whole: bool = True             # no using, hiding or renaming list


@dataclass(frozen=True)
class Module:
    """One literate module, as far as the policy is concerned."""

    path: Path
    name: str
    shape: Shape
    imports: tuple[Edge, ...]      # every import statement, in source order
    marked: bool
    marker_line: int               # where the marker sits (1 when unmarked)


class Kind(Enum):
    """What a problem is about; every kind fails the gate."""

    BARREL = "barrel"              # a barrel reaches a heavy module
    LAYOUT = "layout"              # a module with a directory is not a barrel
    COVERAGE = "coverage"          # a module its barrel does not re-export, unexplained
    UPWARD = "upward"              # a module imports a barrel above it
    BUILD = "build"                # a marked module is not in an aggregator
    MARKER = "marker"              # a check-cost entry the checker would not honor
    UNCLASSIFIED = "unclassified"  # a module the checker cannot read correctly


@dataclass(frozen=True)
class Problem:
    path: Path
    line: int
    kind: Kind
    message: str
    chain: tuple[str, ...] = ()

    def render(self) -> str:
        head = f"{self.path}:{self.line}: {self.message}"
        return head if not self.chain else head + "\n    chain: " + " → ".join(self.chain)

    def to_dict(self) -> dict[str, object]:
        return {"path": str(self.path), "line": self.line, "kind": self.kind.value,
                "message": self.message, "chain": list(self.chain)}


@dataclass(frozen=True)
class Tree:
    """Every module under the root, and what reading them turned up."""

    root: Path
    modules: Mapping[str, Module]
    graph: Mapping[str, tuple[str, ...]]   # imports within the tree, deduplicated
    problems: tuple[Problem, ...]          # markers and blind spots, from reading


@dataclass(frozen=True)
class Allowed:
    """One allowlist line: a module name or an fnmatch pattern of names, and
    the reason the barrel of its directory does not re-export it whole."""

    line: int
    pattern: str
    reason: str


@dataclass(frozen=True)
class Report:
    tree: Tree
    gated: tuple[Module, ...]              # the library's barrels
    problems: tuple[Problem, ...]
    through: Mapping[str, tuple[str, ...]]  # heavy through imports: module -> chain


# =============================================================================
# Reading one module
# =============================================================================

def module_name(root: Path, path: Path) -> str:
    """The module a file under the include root defines, by Agda's rule."""
    relative = path.relative_to(root).as_posix()
    return relative.removesuffix(".lagda.md").removesuffix(".agda").replace("/", ".")


# Characters at which an Agda name ends, besides whitespace (a name may contain
# `-`, `'`, and most symbols, so a regex word boundary is not one).
_DELIMS = r"(){}⦃⦄;"

# A module header: the name, a telescope, and `where` as a token of its own
# (`module M (A : Set)where` is legal).  Any layout, since a parameterized
# header may span lines.
_HEADER = re.compile(rf"module\s+(?P<name>[^\s{_DELIMS}]+)(?P<telescope>.*?)"
                     rf"(?<![^\s{_DELIMS}])where(?![^\s{_DELIMS}])", re.DOTALL)

# A parameter that is not bracketed: a bare name (`ℓ`), or a modality or
# irrelevance mark before the next group (`@0`, `.`).
_BARE = re.compile(rf"[^\s{_DELIMS}]+")
_NOT_A_PARAMETER = re.compile(r"[:=→]|->")


def _binds_only(telescope: str) -> bool:
    """Is a header's telescope nothing but parameters?  Bracketed groups,
    ``(x : A)``, ``{𝑆 : Signature 𝓞 𝓥}``, ``⦃ _ : C ⦄``, and bare names,
    ``module M ℓ {A : Set ℓ} where``.  Recursion over the parameters."""
    rest = telescope.replace("⦃", "{").replace("⦄", "}").strip()
    if not rest:
        return True
    if rest[0] in "({":
        _, tail = take_balanced(rest)
        return _binds_only(tail)
    bare = _BARE.match(rest)
    return (bare is not None and not _NOT_A_PARAMETER.search(bare.group(0))
            and _binds_only(rest[bare.end():]))


@dataclass(frozen=True)
class _Statements:
    """A module's statements, sorted by what the classification needs."""

    imports: tuple[ImportStmt, ...]
    public: tuple[bool, ...]       # per import: re-exported, by itself or by an `open ... public`
    partial: tuple[bool, ...]      # per import: has a using, hiding or renaming list
    others: int                    # other code sharing a line with a statement
    unparsed: tuple[int, ...]      # lines of statements the parser could not read
    stray: tuple[int, ...]         # lines with an `import` read as no statement
    consumed: frozenset[int]       # 0-based lines the statements occupy


# What a statement begins with; a `;`-separated piece that does not is other
# code on the statement's line (`open R ; p = lhs e` in a `where` block).  And
# the keyword `import` anywhere, as a token (`import-all` is a name).
_STATEMENT_START = re.compile(rf"(?:open|import)(?![^\s{_DELIMS}])")
_IMPORT_TOKEN = re.compile(rf"(?<![^\s{_DELIMS}])import(?![^\s{_DELIMS}])")
_LIST_CLAUSE = re.compile(rf"(?<![^\s{_DELIMS}])(?:using|hiding|renaming)(?![^\s{_DELIMS}])")


def _statements(code: list[str]) -> _Statements:
    """Every import/open statement in the comment-free code, and every
    ``import`` the statements do not account for.  The collector reads a
    statement only where it begins a line, so ``private open import M``, or
    ``module _ where open import M``, is not one; the import would be an edge
    missing from the graph, so its line is reported instead."""
    raws = collect_statements(code)
    consumed = frozenset(i for _, span, _ in raws for i in span)
    pieces = [(start, piece, parse_statement(start, piece))
              for start, _, joined in raws for piece in split_semicolons(joined)]
    imports = [(piece, s) for _, piece, s in pieces if s and s.keyword in _IMPORT_KEYWORDS]
    opens = [(piece, s) for _, piece, s in pieces if s and s.keyword == "open" and s.public]
    reexports = [_reexport(piece, s, opens) for piece, s in imports]
    return _Statements(
        imports=tuple(s for _, s in imports),
        public=tuple(public for public, _ in reexports),
        partial=tuple(partial for _, partial in reexports),
        others=sum(1 for _, piece, s in pieces
                   if s is None and not _STATEMENT_START.match(piece)),
        unparsed=tuple(start for start, piece, s in pieces
                       if s is None and _STATEMENT_START.match(piece)),
        stray=tuple(sorted(
            {start for start, piece, s in pieces
             if s is None and not _STATEMENT_START.match(piece)
             and _IMPORT_TOKEN.search(piece)}
            | {index + 1 for index, line in enumerate(code)
               if index not in consumed and _IMPORT_TOKEN.search(line)})),
        consumed=consumed,
    )


def _reexport(piece: str, stmt: ImportStmt,
              opens: Sequence[tuple[str, ImportStmt]]) -> tuple[bool, bool]:
    """Whether an import is re-exported, and whether with a list.  ``import M``
    or ``import M as X``, followed by ``open M public`` or ``open X public``,
    re-exports what ``open import M public`` does, so the ``open`` makes the
    import's edge public; a ``using``, ``hiding`` or ``renaming`` list on
    either statement makes it partial.  A bare import is opened under its
    alias if it has one (Agda then has no name ``M`` to open), else under
    ``M``."""
    own = bool(_LIST_CLAUSE.search(piece))
    if stmt.public or stmt.keyword != "import":
        return stmt.public, own
    name = stmt.in_scope[0].local if stmt.in_scope else stmt.module
    lists = [bool(_LIST_CLAUSE.search(p)) for p, o in opens if o.module == name]
    return (bool(lists), own or all(lists)) if lists else (False, own)


def _headers_only(code: str) -> bool:
    """Is ``code`` nothing but module headers whose telescopes only bind?  The
    top-level header comes first; a further one opens a nested module, as
    ``module _ {α : Level} where`` does around an import that needs a level."""
    rest = code.strip()
    if not rest:
        return True
    header = _HEADER.match(rest)
    return (header is not None and _binds_only(header.group("telescope"))
            and _headers_only(rest[header.end():]))


def _shape(residual: str, statements: _Statements) -> Shape:
    """The shape of a module whose code, less its statements, is ``residual``.
    A barrel defines nothing: what is left once its import and ``open``
    statements are gone is module headers, and no other code shares a
    statement's line.  (An ``open`` defines nothing either: ``import M`` and
    ``open M public`` re-export what ``open import M public`` does.)

    Such a module that imports nothing is header-only rather than a barrel,
    whatever it opens: Agda refuses ``open M`` unless ``M`` is imported
    (``NoSuchModule``), except for ``Agda.Primitive``, which it imports
    implicitly and which lies outside the tree.  Every edge of the graph is
    an import, so a module without one reaches nothing, and the gate has
    nothing to hold it to."""
    if not (_headers_only(residual) and statements.others == 0):
        return Shape.MODULE
    return Shape.BARREL if statements.imports else Shape.HEADER_ONLY


# The marker as the front-matter reader reads it: the key at the start of the
# line, exactly so spelled (see _utils.literate.front_matter).
_MARKER_ENTRY = re.compile(rf"{MARKER}\s*:.*")


def _marker_problems(path: Path, text: str) -> tuple[tuple[bool, int], tuple[Problem, ...]]:
    """Whether a module is marked (and on which line), and any front-matter line
    the checker would not honor.  A line that mentions the marker in any
    spelling (`check_cost`, `Check-Cost`, `check cost`, an indented or quoted
    key) but is not read as it would be silently ignored, so it is reported."""
    lines = text.split("\n")
    end = front_matter_end(lines)
    if end == 0:
        return (False, 1), (Problem(
            path, 1, Kind.UNCLASSIFIED,
            "no front matter (the first line is not `---`, or the block never "
            "closes), so a check-cost marker here could not be read"),)
    block = [(index + 1, line) for index, line in enumerate(lines[1:end - 1], 1)]
    read = [number for number, line in block if _MARKER_ENTRY.fullmatch(line)]
    marker_line = read[-1] if read else 1    # the last one wins, as in YAML
    misread = tuple(
        Problem(path, number, Kind.MARKER,
                f"`{line.strip()}` mentions the marker but is not read as it; "
                f"write `{MARKER}: {HEAVY}` at the start of a line")
        for number, line in block
        if "checkcost" in re.sub(r"[^a-z]", "", line.lower())
        and not _MARKER_ENTRY.fullmatch(line))
    value = front_matter(text).get(MARKER)
    unknown = (() if value is None or value == HEAVY else (Problem(
        path, marker_line, Kind.MARKER,
        f"`{MARKER}: {value}` is not a value the policy defines; the only one is `{HEAVY}`"),))
    return (value == HEAVY, marker_line), misread + unknown


def scan_module(root: Path, path: Path, text: str) -> tuple[Module, tuple[Problem, ...]]:
    """Classify one module and collect what about it the checker cannot honor.
    A plain ``.agda`` module is code throughout and has no front matter, so it
    cannot be marked, and is not asked for a marker it could not carry."""
    name = module_name(root, path)
    literate = path.name.endswith(".lagda.md")
    code = file_code_lines(text) if literate else clean_code_lines(text.split("\n"))
    statements = _statements(code)
    rest = [(index + 1, line) for index, line in enumerate(code)
            if index not in statements.consumed and line.strip()]
    residual = "\n".join(line for _, line in rest).strip()
    first = rest[0][0] if rest else 1        # where the code after the imports begins
    header = _HEADER.match(residual)
    (marked, marker_line), marker_problems = (
        _marker_problems(path, text) if literate else ((False, 1), ()))
    header_problems = (
        (Problem(path, first, Kind.UNCLASSIFIED,
                 "no top-level module header found where the code begins"),)
        if header is None else
        (Problem(path, first, Kind.UNCLASSIFIED,
                 f"the header declares `{header.group('name')}`, but the path "
                 f"makes the module `{name}`"),)
        if header.group("name") != name else ())
    unparsed = tuple(Problem(path, line, Kind.UNCLASSIFIED,
                             "an import or open statement the parser cannot read")
                     for line in statements.unparsed)
    stray = tuple(Problem(path, line, Kind.UNCLASSIFIED,
                          "an `import` the parser does not read as a statement; "
                          "begin a line with it")
                  for line in statements.stray)
    module = Module(
        path=path, name=name,
        # A module the checker cannot classify is treated as an ordinary one,
        # and the problem above says so.
        shape=_shape(residual, statements) if header else Shape.MODULE,
        imports=tuple(Edge(s.line, s.module, public, public and not partial)
                      for s, public, partial in zip(statements.imports, statements.public,
                                                    statements.partial)),
        marked=marked, marker_line=marker_line)
    return module, marker_problems + header_problems + unparsed + stray


def scan_tree(root: Path, sources: Sequence[tuple[Path, str]]) -> Tree:
    """Read every module and build the import graph within the tree.

    An import whose module has no file is outside the tree (the standard
    library) unless its first segment is one of the tree's own top-level
    names, in which case it is a module that should be here and is not.
    """
    scanned = [scan_module(root, path, text) for path, text in sources]
    modules = MappingProxyType({m.name: m for m, _ in scanned})
    namespaces = frozenset(name.split(".")[0] for name in modules)
    missing = tuple(
        Problem(m.path, edge.line, Kind.UNCLASSIFIED,
                f"imports `{edge.target}`, which names no module under {root}")
        for m in modules.values() for edge in m.imports
        if edge.target not in modules and edge.target.split(".")[0] in namespaces)
    graph = MappingProxyType({
        m.name: tuple(dict.fromkeys(e.target for e in m.imports if e.target in modules))
        for m in modules.values()})
    return Tree(root, modules, graph,
                tuple(p for _, ps in scanned for p in ps) + missing)


# =============================================================================
# The graph:  which modules reach a marked one, and by what chain
# =============================================================================

def nearest_marked(start: str, graph: Mapping[str, tuple[str, ...]],
                   marked: frozenset[str]) -> Optional[tuple[str, ...]]:
    """The shortest import chain from ``start`` to a marked module, both ends
    included, or ``None``.  Breadth first, so the chain is a shortest one, and
    imports are followed in source order, so the answer is deterministic.  The
    ``seen`` set makes it total on a cyclic graph, which Agda would refuse but
    a misparse could produce."""
    def search(frontier: tuple[tuple[str, ...], ...],
               seen: frozenset[str]) -> Optional[tuple[str, ...]]:
        hit = next((chain for chain in frontier if chain[-1] in marked), None)
        if hit is not None or not frontier:
            return hit
        reached = [(nxt, chain + (nxt,)) for chain in frontier
                   for nxt in graph.get(chain[-1], ()) if nxt not in seen]
        # The first chain to reach each new module, in the order reached: a
        # dict built from the reversed list keeps each module's first chain.
        first = dict(reversed(reached))
        fresh = tuple(first[name] for name in dict.fromkeys(n for n, _ in reached))
        return search(fresh, seen | frozenset(first))
    return search(((start,),), frozenset({start}))


def barrel_problems(module: Module, tree: Tree,
                    marked: frozenset[str]) -> tuple[Problem, ...]:
    """One problem per import of a barrel that reaches a marked module."""
    return tuple(
        Problem(module.path, edge.line, Kind.BARREL,
                f"barrel `{module.name}` imports `{edge.target}`, which "
                + (f"is heavy (`{MARKER}: {HEAVY}`)" if len(chain) == 1 else
                   f"reaches the heavy module `{chain[-1]}`"),
                (module.name,) + chain)
        for edge in module.imports if edge.target in tree.modules
        for chain in [nearest_marked(edge.target, tree.graph, marked)]
        if chain is not None)


def build_problems(tree: Tree, built: frozenset[str],
                   aggregators: Sequence[Path]) -> tuple[Problem, ...]:
    """Marked modules the aggregators do not import: the build would no longer
    check them, which is the one thing the policy promises it still does."""
    named = ", ".join(str(a) for a in aggregators)
    return tuple(
        Problem(m.path, m.marker_line, Kind.BUILD,
                f"`{m.name}` is marked heavy but missing from {named}; a heavy "
                "module leaves the barrels, never the build")
        for m in tree.modules.values() if m.marked and m.name not in built)


def marked_names(tree: Tree) -> frozenset[str]:
    return frozenset(name for name, m in tree.modules.items() if m.marked)


def heavy_through(tree: Tree) -> Mapping[str, tuple[str, ...]]:
    """The unmarked modules that are heavy because of what they import, each
    with a shortest chain to a marked module."""
    marked = marked_names(tree)
    return MappingProxyType({
        name: chain for name in sorted(tree.modules) if name not in marked
        for chain in [nearest_marked(name, tree.graph, marked)] if chain is not None})


# =============================================================================
# The layout:  directories, coverage, imports upward
# =============================================================================

def parent(name: str) -> Optional[str]:
    """The barrel a module belongs to: the module named by its directory."""
    return name.rsplit(".", 1)[0] if "." in name else None


def children(tree: Tree, name: str) -> tuple[Module, ...]:
    """The modules directly under a module's directory."""
    return tuple(m for m in tree.modules.values() if parent(m.name) == name)


def layout_problems(module: Module, tree: Tree) -> tuple[Problem, ...]:
    """A module with a directory holding a module is a barrel."""
    mine = [c.name for c in children(tree, module.name)]
    return (() if module.shape is Shape.BARREL or not mine else (Problem(
        module.path, 1, Kind.LAYOUT,
        f"`{module.name}` has a directory of its own name ({len(mine)} "
        f"{'module' if len(mine) == 1 else 'modules'}, `{mine[0]}` first) but "
        f"declares things; move its contents to `{module.name}.Basic` and make it a "
        "barrel that re-exports them"),))


def allowed_reason(name: str, allowlist: Sequence[Allowed]) -> Optional[Allowed]:
    """The allowlist line that covers a module: its own name before a pattern."""
    exact = [a for a in allowlist if a.pattern == name]
    return (exact or [a for a in allowlist if fnmatch.fnmatchcase(name, a.pattern)] or [None])[0]


def reason_holds(module: Module, entry: Allowed, barrel: Optional[Module], edge: Optional[Edge],
                 marked: frozenset[str], through: Mapping[str, tuple[str, ...]]) -> Optional[str]:
    """None when the allowlist's reason for a module is true of it, or why not.
    A clash needs a barrel that leaves the module out: with no barrel, no
    names can clash."""
    reasons = {
        "heavy": (module.name in marked, "it is not marked `check-cost: heavy`"),
        "heavy-by-reach": (module.name in through,
                           "it reaches no module marked `check-cost: heavy`"),
        "example": ("Examples" in module.name.split(".")[:-1],
                    "it is not under an `Examples` namespace"),
        "clash": (barrel is not None and edge is None,
                  "its barrel imports it" if barrel is not None else
                  f"its directory has no barrel (`{parent(module.name)}`)"),
        "partly": (edge is not None and edge.public and not edge.whole,
                   "its barrel does not re-export it with a using, hiding or renaming list"),
    }
    holds, why_not = reasons[entry.reason]
    return None if holds else why_not


def coverage_problems(module: Module, tree: Tree, allowlist: Sequence[Allowed],
                      marked: frozenset[str],
                      through: Mapping[str, tuple[str, ...]]) -> tuple[Problem, ...]:
    """A module is re-exported whole by the barrel of its directory, or the
    allowlist gives a reason that holds.  The barrel of a top-level module is
    the root; a module directly under the include root has none."""
    up = parent(module.name)
    if up is None:
        return ()
    barrel = tree.modules.get(up)
    if barrel is not None and barrel.shape is not Shape.BARREL:
        return ()                          # the barrel's layout problem says it
    edge = (next((e for e in barrel.imports if e.target == module.name), None)
            if barrel is not None else None)
    entry = allowed_reason(module.name, allowlist)
    if edge is not None and edge.public and edge.whole:
        return (() if entry is None or entry.pattern != module.name else (Problem(
            module.path, 1, Kind.COVERAGE,
            f"`{module.name}` is re-exported whole by `{up}`, but the allowlist "
            f"(line {entry.line}) says `{entry.reason}`; remove the line"),))
    if entry is None:
        where = (f"`{up}` does not re-export it whole" if barrel is not None else
                 f"its directory has no barrel (`{up}`)")
        return (Problem(
            module.path, 1, Kind.COVERAGE,
            f"`{module.name}`: {where}; add `open import {module.name} public` to "
            f"`{up}`, or a line `{module.name}  <reason>` to the allowlist with one "
            f"of {', '.join(REASONS)}"),)
    why_not = reason_holds(module, entry, barrel, edge, marked, through)
    return (() if why_not is None else (Problem(
        module.path, 1, Kind.COVERAGE,
        f"`{module.name}` is in the allowlist (line {entry.line}) as `{entry.reason}`, "
        f"but {why_not}; correct the line or the barrel"),))


def upward_problems(module: Module, tree: Tree) -> tuple[Problem, ...]:
    """No module imports the barrel of its own directory, or one above it."""
    return tuple(
        Problem(module.path, edge.line, Kind.UPWARD,
                f"`{module.name}` imports `{edge.target}`, the barrel of a directory it "
                f"lies in; import the module it needs (`{edge.target}.Basic`, say) instead")
        for edge in module.imports
        if module.name.startswith(edge.target + ".") and edge.target in tree.modules
        and tree.modules[edge.target].shape is Shape.BARREL)


def rules(module: Module, tree: Tree, allowlist: Sequence[Allowed],
          marked: frozenset[str], through: Mapping[str, tuple[str, ...]]) -> tuple[Problem, ...]:
    """Every layout rule, for one module."""
    return (layout_problems(module, tree)
            + coverage_problems(module, tree, allowlist, marked, through)
            + upward_problems(module, tree)
            + (barrel_problems(module, tree, marked) if module.shape is Shape.BARREL else ()))


def re_exported_whole(name: str, tree: Tree) -> bool:
    """The barrel of a module's directory re-exports it whole."""
    up = parent(name)
    barrel = tree.modules.get(up) if up is not None else None
    return barrel is not None and any(
        e.target == name and e.public and e.whole for e in barrel.imports)


def allowlist_problems(tree: Tree, allowlist: Sequence[Allowed],
                       path: Path) -> tuple[Problem, ...]:
    """An allowlist line that names no module, or no reason; or a pattern that
    no module needs: each module it matches is re-exported whole by its
    barrel, or has a line of its own.  (A module's own line, when the module
    is re-exported whole, is reported at the module.)"""
    names = list(tree.modules)

    def unneeded(entry: Allowed) -> bool:
        if entry.pattern in tree.modules:
            return False
        decided = [n for n in names if allowed_reason(n, allowlist) is entry]
        return (any(fnmatch.fnmatchcase(n, entry.pattern) for n in names)
                and all(re_exported_whole(n, tree) for n in decided))

    return tuple(
        Problem(path, entry.line, Kind.COVERAGE, message)
        for entry in allowlist
        for message in (
            ([f"`{entry.reason}` is not a reason; use one of {', '.join(REASONS)}"]
             if entry.reason not in REASONS else [])
            + ([f"`{entry.pattern}` names no module; remove the line"]
               if not any(fnmatch.fnmatchcase(n, entry.pattern) for n in names) else [])
            + ([f"`{entry.pattern}`: no module needs it (each it matches is re-exported "
                "whole by its barrel, or has a line of its own); remove the line"]
               if unneeded(entry) else [])))


def check(tree: Tree, built: frozenset[str], aggregators: Sequence[Path],
          allowlist: Sequence[Allowed] = (), allowlist_path: Path = ALLOWLIST) -> Report:
    """The whole verdict, as a value."""
    marked = marked_names(tree)
    through = heavy_through(tree)
    valid = tuple(a for a in allowlist if a.reason in REASONS)
    return Report(
        tree=tree,
        gated=tuple(m for m in tree.modules.values() if m.shape is Shape.BARREL),
        problems=(tuple(p for m in tree.modules.values() for p in rules(m, tree, valid, marked, through))
                  + allowlist_problems(tree, allowlist, allowlist_path)
                  + build_problems(tree, built, aggregators)
                  + tree.problems),
        through=through)


# =============================================================================
# The aggregators
# =============================================================================

_AGGREGATED = re.compile(r"import\s+(\S+)\s*")


def aggregated(text: str) -> frozenset[str]:
    """The modules a generated aggregator imports, one ``import M`` per line."""
    return frozenset(m.group(1) for line in text.split("\n")
                     if (m := _AGGREGATED.fullmatch(line)))


# =============================================================================
# The audit:  a profile against the markers
# =============================================================================

# A row of the `--profile=modules` table: a name, then its time in
# milliseconds, which Agda prints with thousands separators (`5,242ms`).  The
# table opens with a `Total` row and carries a `Miscellaneous` one, neither of
# them a module; rows under 10 ms are not printed at all.
_PROFILE_ROW = re.compile(r"(?P<name>\S+)\s+(?P<ms>\d[\d,]*)ms\s*")
_NOT_MODULES = frozenset({"Total", "Miscellaneous"})


def profile_times(log: str) -> Result[Mapping[str, float], PipelineError]:
    """Each profiled module's own check time, in seconds, from the table that
    begins at the log's last ``Total`` row."""
    lines = log.split("\n")
    starts = [index for index, line in enumerate(lines)
              if (m := _PROFILE_ROW.fullmatch(line)) and m.group("name") == "Total"]
    if not starts:
        return Result.err(PipelineError(
            ErrorType.PARSING_ERROR,
            "no `Total` row: not the log of `make PROFILE=modules profile`"))
    # The table is one contiguous run of rows.
    rows = takewhile(bool, (_PROFILE_ROW.fullmatch(line) for line in lines[starts[-1]:]))
    return Result.ok(MappingProxyType({
        m.group("name"): int(m.group("ms").replace(",", "")) / 1000
        for m in rows if m.group("name") not in _NOT_MODULES}))


def least_times(runs: Sequence[Mapping[str, float]]) -> Mapping[str, float]:
    """Each module's least time across the runs whose tables list it.  Load
    only ever adds time, so the least is the best estimate of a module's own
    cost; a module a table omits ran under 10 ms there, or was not checked."""
    names = sorted({name for run in runs for name in run})
    return MappingProxyType({name: min(run[name] for run in runs if name in run)
                             for name in names})


@dataclass(frozen=True)
class Audit:
    threshold: float
    runs: int                                     # profile logs read
    profiled: int                                 # module rows in the tables
    unmarked_over: tuple[tuple[str, float], ...]  # at or over, no marker
    marked_under: tuple[tuple[str, float], ...]   # marked, under
    marked_absent: tuple[str, ...]                # marked, no row
    outside: int                                  # rows naming no module of the tree


def audit(tree: Tree, runs: Sequence[Mapping[str, float]], threshold: float) -> Audit:
    """Compare profiles with the markers.  Advisory: the markers are what the
    gate reads, and profile runs are the evidence for changing one."""
    modules = tree.modules
    times = least_times(runs)
    by_time = sorted(times.items(), key=lambda item: (-item[1], item[0]))
    return Audit(
        threshold=threshold,
        runs=len(runs),
        profiled=len(times),
        unmarked_over=tuple((n, t) for n, t in by_time
                            if n in modules and not modules[n].marked and t >= threshold),
        marked_under=tuple((n, t) for n, t in by_time
                           if n in modules and modules[n].marked and t < threshold),
        marked_absent=tuple(sorted(n for n, m in modules.items()
                                   if m.marked and n not in times)),
        outside=sum(1 for n in times if n not in modules))


# =============================================================================
# Rendering
# =============================================================================

def _plural(count: int, word: str) -> str:
    return f"{count} {word}{'' if count == 1 else 's'}"


def summary(report: Report) -> str:
    """The closing line: the census, then the verdict by kind."""
    tree = report.tree
    modules = tree.modules.values()
    header_only = sum(1 for m in modules if m.shape is Shape.HEADER_ONLY)
    marked = sum(1 for m in modules if m.marked)
    by_kind = {kind: sum(1 for p in report.problems if p.kind is kind) for kind in Kind}
    return (
        f"Scanned {len(tree.modules)} modules under {tree.root}: "
        f"{_plural(len(report.gated), 'barrel')}, "
        f"{header_only} header-only; "
        f"{marked} marked heavy, {len(report.through)} heavy through imports; "
        f"{_plural(len(report.problems), 'problem')} "
        f"({by_kind[Kind.BARREL]} barrel, {by_kind[Kind.LAYOUT]} layout, "
        f"{by_kind[Kind.COVERAGE]} coverage, "
        f"{by_kind[Kind.UPWARD]} upward, {by_kind[Kind.BUILD]} build, "
        f"{by_kind[Kind.MARKER]} marker, "
        f"{by_kind[Kind.UNCLASSIFIED]} cannot classify).")


def census(report: Report) -> list[str]:
    """The ``--list`` section: barrels, marked modules, and the modules heavy
    through their imports, each with what makes it so."""
    def barrel_row(m: Module) -> str:
        public = sum(1 for e in m.imports if e.public)
        partly = sum(1 for e in m.imports if e.public and not e.whole)
        exports = ("re-exports all" if public == len(m.imports) else
                   "re-exports none" if public == 0 else f"re-exports {public}")
        return (f"  {m.name}  ({_plural(len(m.imports), 'import')}, {exports}"
                + (f", {partly} in part" if partly else "") + ")")
    gated = sorted(report.gated, key=lambda m: m.name)
    marked = sorted(n for n, m in report.tree.modules.items() if m.marked)
    return (
        [f"Barrels ({len(gated)}):"] + [barrel_row(m) for m in gated]
        + [f"Marked heavy ({len(marked)}):"] + [f"  {n}" for n in marked]
        + [f"Heavy through imports ({len(report.through)}):"]
        + [f"  {n}  ({' → '.join(c)})" for n, c in report.through.items()])


def report_json(report: Report) -> str:
    modules = report.tree.modules.values()
    return json.dumps({
        "root": str(report.tree.root),
        "modules": len(report.tree.modules),
        "barrels": [{"module": m.name, "path": str(m.path),
                     "imports": [{"line": e.line, "module": e.target, "public": e.public,
                                  "whole": e.whole} for e in m.imports]}
                    for m in sorted(report.gated, key=lambda m: m.name)],
        "header_only": sorted(m.name for m in modules if m.shape is Shape.HEADER_ONLY),
        "marked": sorted(m.name for m in modules if m.marked),
        "heavy_through_imports": {n: list(c) for n, c in report.through.items()},
        "problems": [p.to_dict() for p in report.problems],
    }, ensure_ascii=False, indent=2)


def render_audit(result: Audit, logs: Sequence[Path], tree: Tree,
                 through: Mapping[str, tuple[str, ...]]) -> list[str]:
    def rows(items: Sequence[tuple[str, float]], why: bool) -> list[str]:
        if not items:
            return ["    (none)"]
        return [f"    {n}  {t:.2f} s"
                + (f"  (heavy already, through `{through[n][-1]}`)"
                   if why and n in through else "")
                for n, t in items]
    t = f"{result.threshold:g} s"
    source = (f"{logs[0]}" if result.runs == 1 else
              f"{result.runs} logs, each module at its least time across them")
    return (
        [f"Audit of {source}: {result.profiled} profiled modules (Agda omits rows "
         f"under 10 ms), threshold {t}."]
        + [f"  unmarked, at or over {t}:"] + rows(result.unmarked_over, True)
        + [f"  marked, under {t}:"] + rows(result.marked_under, False)
        + ["  marked, with no row (not checked in that run, or under 10 ms):"]
        + ([f"    {n}" for n in result.marked_absent] or ["    (none)"])
        + ([f"  {_plural(result.outside, 'row')} "
            f"{'names' if result.outside == 1 else 'name'} no module under "
            f"{tree.root} (the aggregator, say)."] if result.outside else []))


# =============================================================================
# Driver
# =============================================================================

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Fail when the library's barrel layout is broken, or when a barrel "
                    "reaches a module marked `check-cost: heavy`.")
    parser.add_argument("root", nargs="?", default="src",
                        help="the include root (default: src).  The whole tree is read, "
                             "since a barrel's cost is everything it imports transitively")
    parser.add_argument("--everything", action="append", metavar="FILE",
                        help="a generated aggregator; repeatable (default: "
                             "EverythingLattices.agda in the root)")
    parser.add_argument("--allowlist", metavar="FILE", default=str(ALLOWLIST),
                        help="the modules a barrel does not re-export whole, with "
                             "their reasons (default: %(default)s)")
    parser.add_argument("--list", action="store_true",
                        help="list the barrels, the marked modules, and the "
                             "modules heavy through their imports")
    parser.add_argument("--json", action="store_true",
                        help="emit the census and the problems as JSON")
    parser.add_argument("--exit-zero", action="store_true",
                        help="always exit 0 (do not signal problems)")
    parser.add_argument("--audit", nargs="+", metavar="LOG",
                        help="instead of the check, compare `--profile=modules` logs "
                             "with the markers, taking each module's least time "
                             "across them (never gates)")
    parser.add_argument("--threshold", type=float, default=THRESHOLD, metavar="SECONDS",
                        help="the audit's line (default: %(default)g)")
    return parser


def read_all(files: Sequence[Path]) -> tuple[list[tuple[Path, str]], list[tuple[Path, PipelineError]]]:
    """IO boundary: read every file in the Result monad, splitting successes
    from failures so a bad read is reported rather than raised."""
    reads = [(f, read_text(f)) for f in files]
    return ([(f, r.unwrap()) for f, r in reads if r.is_ok],
            [(f, r.unwrap_err()) for f, r in reads if r.is_err])


_ALLOWED = re.compile(r"(?P<pattern>\S+)\s+(?P<reason>\S+)")


def parse_allowlist(text: str) -> Result[tuple[Allowed, ...], PipelineError]:
    """One entry per line, a module or an fnmatch pattern and a reason; `#`
    starts a comment, which says why."""
    rows = [(number, line.split("#", 1)[0].strip())
            for number, line in enumerate(text.split("\n"), 1)]
    bad = [number for number, body in rows if body and not _ALLOWED.fullmatch(body)]
    if bad:
        return Result.err(PipelineError(
            ErrorType.PARSING_ERROR,
            f"allowlist line {bad[0]} is not `<module or pattern>  <reason>`"))
    return Result.ok(tuple(Allowed(number, m.group("pattern"), m.group("reason"))
                           for number, body in rows if body
                           for m in [_ALLOWED.fullmatch(body)]))


def main(argv: list[str]) -> int:
    args = build_parser().parse_args(argv)
    root = Path(args.root)
    if not root.is_dir():
        sys.stderr.write(f"error: {root} is not a directory\n")
        return 2
    # Literate modules, and plain ones, which the Makefile's aggregator builds
    # too; the aggregator itself is not a module of the library.
    plain = sorted(p for p in root.rglob("*.agda")
                   if not (p.parent == root and p.name in AGGREGATORS))
    sources, failures = read_all(gather_files([root]) + plain)
    for _, error in failures:
        sys.stderr.write(f"error: {error.message}\n")
    if failures or not sources:
        if not sources:
            sys.stderr.write(f"error: no modules under {root}\n")
        return 2
    allowlist = read_text(Path(args.allowlist)).and_then(parse_allowlist)
    if allowlist.is_err:
        sys.stderr.write(f"error: allowlist: {allowlist.unwrap_err().message}\n")
        return 2
    tree = scan_tree(root, sources)

    if args.audit:
        logs = [Path(log) for log in args.audit]
        runs = [(log, read_text(log).and_then(profile_times)) for log in logs]
        for log, run in runs:
            if run.is_err:
                sys.stderr.write(f"error: {log}: {run.unwrap_err().message}\n")
        if any(run.is_err for _, run in runs):
            return 2
        result = audit(tree, [run.unwrap() for _, run in runs], args.threshold)
        print("\n".join(render_audit(result, logs, tree, heavy_through(tree))))
        return 0

    aggregators = [Path(p) for p in (args.everything or [root / a for a in AGGREGATORS])]
    reads, unreadable = read_all(aggregators)
    for path, error in unreadable:
        sys.stderr.write(f"error: {path}: {error.message} (run `make EverythingLattices.agda`, "
                         "or name the aggregator with --everything)\n")
    if unreadable:
        return 2
    built = frozenset().union(*(aggregated(text) for _, text in reads))
    report = check(tree, built, aggregators, allowlist.unwrap(), Path(args.allowlist))

    if args.json:
        print(report_json(report))
    else:
        lines = ([p.render() for p in report.problems]
                 + (census(report) if args.list else [])
                 + [summary(report)])
        print("\n".join(lines))
    return 0 if (args.exit_zero or not report.problems) else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
