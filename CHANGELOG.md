<!-- File: CHANGELOG.md -->

# Changelog

The releases of the library, newest first.  The README's section on releases
says how versions are numbered, and `RELEASING.md` how a version is cut.
Each section lists the modules the release added, changed and removed.  Up to
`v0.3.0` the modules were written in the library's source repository, and
each of those sections names the commit whose modules `src/` holds, byte for
byte; since then they are written here.

## v0.3.0 (2026-12-01)

Since v0.2.0.  `src/` holds, byte for byte, the library's 111 modules at commit
`986ac5b0daa776f95915e6d69d6df77855c5e932` of its source repository.

This release moves the library to the released Agda 2.9.0 and
standard-library 2.4.1, on the Agda Universal Algebra Library at commit
`66c324f8`, from the pre-release Agda 2.9.0 and the standard library 2.3
patched for it.  The library's file depends on `standard-library-2.4`, and
the modules use the names that standard-library 2.4 gives where 2.3's are
deprecated.

It proves Nation's theorem: `Lattices.Nation.Theorem` proves the hard
direction of Theorem 5.55 of Freese, Ježek and Nation's *Free Lattices*
(FJN), that a finite semidistributive lattice satisfying Whitman's condition
is a sublattice of a free lattice (of `FL(3)`), and so inhabits the record
`NationsTheorem`, which earlier versions took as a hypothesis; it reaches the
heavy lemmas of Nation's argument, so no barrel imports it.  It adds Theorem
2.20 (a lower bounded lattice is join semidistributive) and, for lattices
given by their operation tables, Theorem 2.56 (a finite lattice is meet
semidistributive if and only if `κ(a)` exists for every join irreducible
`a`) and Day's Theorem 2.64 (a finite lower bounded lattice is bounded if and
only if it is meet semidistributive).  In Theorem 2.64 a finite lattice is
lower bounded when it has no D-cycle, and bounded when it has no D-cycle and
no dual one: the right-hand side of FJN Corollary 2.39.  The library proves
the half of that corollary which Nation's theorem uses, that a lattice with
no D-cycle has `D(L) = L`, and states the other.  These four theorems are one
statement each, `FJN-2·20`, `FJN-2·56`, `FJN-2·64` and `FJN-5·55`, in the
modules that prove them.  It also proves that an
epimorphism from a finite lattice onto a lattice with a decided order is
bounded, gives every finite lattice its table form, derives the
semidistributive laws and Whitman's condition from statements about pairs of
elements, proves that the ladder over three elements of a modular lattice
stops at its first rung, and runs Day's and Nation's theorems on `N₅`, `M₃`
and the seven-element lattice of FJN Figure 2.2.

The modules now follow a barrel layout.  The root barrel `Lattices`
re-exports every top-level module and barrel, and a module with a directory
of its own name is a barrel, which declares nothing: what nine themes
declared moved to a new `Basic` module beside them (`Lattices.Table.Basic`
beside `Lattices.Table`), which the barrel re-exports with the other modules
of its directory.  A client that imports one of those themes by its old name
still gets every name the theme declared, now with the names of the other
modules of its directory beside them.  A client that opens such a module
wholesale and declares one of those names, or opens two modules that export
one name, needs a `using` or `hiding` list, since Agda 2.9.0 rejects the
clash.

+  **Added** (20): `Lattices`, `Lattices.Bounded`, `Lattices.Bounded.Day`,
   `Lattices.Bounded.Epimorphism`, `Lattices.Bounded.Semidistributive`,
   `Lattices.Central.Basic`, `Lattices.DirectLimit.Basic`,
   `Lattices.Distributive.Basic`, `Lattices.Examples.Day`,
   `Lattices.Examples.Nation`, `Lattices.Free.Whitman.Basic`,
   `Lattices.Kostinsky.Basic`, `Lattices.Modular.Basic`,
   `Lattices.Modular.Ladder`, `Lattices.Nation.Basic`,
   `Lattices.Nation.Theorem`, `Lattices.Semidistributive.Basic`,
   `Lattices.Semidistributive.Criteria`, `Lattices.Table.Basic`,
   `Lattices.Table.Transport`.
+  **Changed** (82): `Lattices.Bounded.Covers`, `Lattices.Bounded.Finite`,
   `Lattices.Bounded.Homomorphism`, `Lattices.Bounded.Preimage`,
   `Lattices.Bounded.Sublattice`, `Lattices.Breadth`, `Lattices.Central`,
   `Lattices.Central.Decomposition`, `Lattices.DirectLimit`,
   `Lattices.DirectLimit.Union`, `Lattices.Distributive`,
   `Lattices.Distributive.Bundle`, `Lattices.Distributive.Small`,
   `Lattices.Examples.Central`, `Lattices.Examples.FreeLattice3`,
   `Lattices.Examples.L2Distributive`, `Lattices.Examples.L3Heyting`,
   `Lattices.Examples.M3`, `Lattices.Examples.Mn`, `Lattices.Examples.N5`,
   `Lattices.Examples.Partitions`, `Lattices.Examples.SublatticesOfFree`,
   `Lattices.Examples.TwoByThree`, `Lattices.Examples.WhitmanTable`,
   `Lattices.Free`, `Lattices.Free.Bounded`,
   `Lattices.Free.Canonical.Algorithm`, `Lattices.Free.Canonical.Basic`,
   `Lattices.Free.Canonical.JoinIrreducible`,
   `Lattices.Free.Canonical.Joinands`, `Lattices.Free.Canonical.LeastRank`,
   `Lattices.Free.Canonical.Minimality`, `Lattices.Free.Canonical.Recognition`,
   `Lattices.Free.Canonical.Uniqueness`, `Lattices.Free.Complexity`,
   `Lattices.Free.Countable`, `Lattices.Free.Derivability`,
   `Lattices.Free.Duality`, `Lattices.Free.Embedding`, `Lattices.Free.Extrema`,
   `Lattices.Free.FJN`, `Lattices.Free.FixedPointFree`,
   `Lattices.Free.Generation`, `Lattices.Free.Membership`,
   `Lattices.Free.Prime`, `Lattices.Free.Semidistributive`,
   `Lattices.Free.Small`, `Lattices.Free.Substitution`,
   `Lattices.Free.Universal`, `Lattices.Free.Whitman`,
   `Lattices.Free.Whitman.Polynomial`, `Lattices.Free.WhitmanChains`,
   `Lattices.Free.WhitmanPolynomials`, `Lattices.Generation`,
   `Lattices.Kostinsky`, `Lattices.Kostinsky.Finite`, `Lattices.Modular`,
   `Lattices.Modular.Birkhoff`, `Lattices.Modular.Dedekind`, `Lattices.Nation`,
   `Lattices.Nation.Alternating`, `Lattices.Nation.BType`,
   `Lattices.Nation.Bounded`, `Lattices.Nation.Configurations`,
   `Lattices.Nation.Cycle`, `Lattices.Nation.Extension`,
   `Lattices.Nation.Kappa`, `Lattices.Nation.Lemma542`,
   `Lattices.Nation.Lemma547`, `Lattices.Nation.Lemma548`,
   `Lattices.Nation.Lemma551`, `Lattices.Nation.Lemma554`,
   `Lattices.Nation.NoCycle`, `Lattices.Nation.Order`,
   `Lattices.Nation.Subsequences`, `Lattices.Prime`, `Lattices.Product`,
   `Lattices.Projective`, `Lattices.Quotient`, `Lattices.Semidistributive`,
   `Lattices.Semidistributive.FiniteJoins`, `Lattices.Table`.
+  **Removed**: none.

## v0.2.0 (2026-10-30)

Since v0.1.0.  `src/` holds, byte for byte, the library's 91 modules at commit
`4866e0a5790715466d3630a24c24600b8cdf752f` of its source repository.

This release adds direct limits of sequences of lattices, with their universal
property, and the union of an ascending chain of sublattices as a direct
limit.  It proves that a term of least rank is canonical, which completes
Theorems 1.17 and 1.18 of Freese, Ježek and Nation's *Free Lattices* (FJN);
FJN Lemmas 1.3 and 1.4 and Corollary 1.6 for any lattice generated by a set,
under FJN's condition (†) where the book assumes it; and Lemma 1.2 and
Corollary 1.5 in `FL(X)`, whose automorphism group is the symmetric group on
`X`.  It enumerates `FL(X)` when `X` has at most two elements, says when
`FL(X)` has a least or a greatest element, and decides membership in a finitely
generated sublattice of a free lattice.  Each result of FJN's Chapter I that
the library proves in full, and Lemma 9.13, is now one Agda definition whose
type is its statement, listed in the book's order by `Lattices.Free.FJN`, and
three classical clauses that no earlier version stated are proved: the second
sentence of Theorem 1.19, the converse half of the second sentence of Theorem
1.21, and the nontriviality in Corollary 1.31 (the 4-distributive law fails in
`FL(6)`).

+  **Added** (10): `Lattices.DirectLimit`, `Lattices.DirectLimit.Union`,
   `Lattices.Free.Canonical.LeastRank`, `Lattices.Free.Extrema`,
   `Lattices.Free.FJN`, `Lattices.Free.Membership`, `Lattices.Free.Prime`,
   `Lattices.Free.Small`, `Lattices.Prime`, `Lattices.Sublattice`.
+  **Changed** (14): `Lattices.Breadth`, `Lattices.Free`,
   `Lattices.Free.Canonical`, `Lattices.Free.Canonical.JoinIrreducible`,
   `Lattices.Free.Countable`, `Lattices.Free.Embedding`,
   `Lattices.Free.FixedPointFree`, `Lattices.Free.Generation`,
   `Lattices.Free.Semidistributive`, `Lattices.Free.Universal`,
   `Lattices.Free.WhitmanChains`, `Lattices.Generation`, `Lattices.Nation`,
   `Lattices.Semidistributive.FiniteJoins`.
+  **Removed**: none.

## v0.1.0 (2026-10-28)

The first release.  `src/` holds, byte for byte, the library's 81 modules at
commit `1d1607dd633d75042ef49700749578725fea3df2` of its source repository.
The README lists them.

This is the library as it stood when releases began: the modules of its setup
(pull request 1), the lattice theory moved from the Agda Universal Algebra
Library (pull request 4), that library pinned at commit `b4d0ab6c`, and the
documentation site (pull request 7).
