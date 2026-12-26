<!-- File: probes/README.md -->

# The comparison-cost probes

These modules measure what it costs Agda to compare two spellings of one meet
or join at a concrete lattice, the question of issue [#30].  The Agda
Universal Algebra Library found that a lemma about groups can be very slow to
apply at a concrete group whose operations compute, when a statement and the
term given for it spell one product through two openings of the group's
operations module.  Its [probes][algebras-probes] measure the cause, which
Agda issue [4060][agda-4060] records, and its sealed views
(`Setoid.Algebras.Sealed`) are the remedy.  This library's table lattices
(`tableLattice` of `Lattices.Table.Basic`) compute their meets and joins
through the same curried encoding, in `Lattice-Op`, and so do its products and
its intervals, so the same probes are run here.  The rules and the decision
they led to are recorded in `CONTRIBUTING.md`, in [Comparisons at a concrete
lattice][decision]; this file is the record of the measurements.

## Running them

`make probes` runs the safety check over `probes/`, then
`scripts/check-probes.sh`, which checks each module under `probes/` on its own
(every `.agda` and `.lagda.md` file at any depth, the files the safety check
reads), from a removed interface, under a 4 GB heap and a 600 s timeout, with
`--profile=definitions`, and prints each definition that the profile lists
with its time.  A definition the profile does not list took under about 10 ms.
The target fails when a module does not check, exhausts the heap or times out,
when one of its definitions takes 20 s or more (`PROBE_ROW_LIMIT`), and when
Agda's output has no profile or no `Checking` line for it: a module loaded
from an interface is not checked, its profile is empty, and every probe would
read as under 10 ms.  It needs the interfaces of the library's modules, so run
it after `make check`.  It is not part of `make check`, the aggregator or the
site.  `make probes-test` runs the script's own cases
(`scripts/test-check-probes.sh`), with a stub in place of Agda.

CI runs `make probes` after `make check`, so that a change to the library that
breaks a probe fails there.  CI judges whether each probe checks, and that no
definition has reached the limit of 20 s; below that, the times of a shared
runner mean nothing.

The times depend on the machine, on the core that ran the check, on what the
other cores are doing, and on the power state: on a laptop of the model of the
sitting below (an Intel i9-12900H), agda-algebras' probes took nearly twice as
long on battery as on mains power, and here the calibration module of the
sitting below read up to 1.4 times its level (2,351 against 1,656 ms) while
other sessions' checks ran on other cores.  So pin the run to one performance
core, read the power state first (1 is mains power), and compare only figures
from one sitting, by their ratios, as follows:

    cat /sys/class/power_supply/AC*/online
    taskset -c 2 make probes

A probe that a module leaves out, and a copy of a module with another flag in
its pragma, is checked from a directory outside `probes/`, since under
`probes/` the safety check accepts only the library's pragma and `make probes`
checks every module.  A probe that is left out goes in a module that holds its
section's header and that one probe.  The copy of `Probes.Tables` with
`--call-by-name` is made and checked as follows, from the repository's root
inside `nix develop`:

    d=$(mktemp -d)
    sed -e 's/--safe #-}/--safe --call-by-name #-}/' \
        -e 's/^module Probes.Tables where/module CBN_Tables where/' \
        probes/Probes/Tables.agda > "$d/CBN_Tables.agda"
    agda +RTS -M4G -RTS -i "$d" --profile=definitions "$d/CBN_Tables.agda"

## The modules

The modules are the following:

+  `Probes.Control`: an arbitrary lattice, a module parameter, where nothing
   computes.
+  `Probes.Tables`: M₃, N₅, 2 × 3 and L₇ (`Lattices.Examples.M3`, `N5`,
   `Central` and `Day`), whose meet and join look an entry up in a literal
   table (`⟦ t ⟧` of `Overture.Cayley`).
+  `Probes.Cases`: `M 3` and `M 30` (`Lattices.Examples.Mn`), whose meet and
   join are defined by cases on decisions of `_≟_` about their arguments
   (`x ≟ y`, and each argument against the top or the bottom).  So n
   changes the carrier and not the term, and `M 3` is M₃ in another
   encoding.
+  `Probes.Constructions`: the product `_×ˡ_` of `Lattices.Product` and the
   interval `_[_,_]` of `Lattices.Interval`, each at lattices that are
   module parameters and at a lattice of `Lattices.Examples.Central`: the
   product of the chains, `𝟐 ×ˡ 𝟑`, and the interval `𝟐×𝟑 [ 0F , 3F ]` of
   2 × 3.  A member of an interval is an element with the two proofs that
   it lies in the interval, so a meet of members carries proofs built from
   those of its arguments.
+  `Probes.Spelling`: `M 3`, L₇, `𝟐 ×ˡ 𝟑` and an interval of a lattice
   parameter again, where one statement is spelled in each of the ways a
   contributor can choose between.

In the first four modules each lattice has a section of its own, which takes a
predicate `K` on the carrier (after the lattices and an interval's two ends,
where those are parameters) and names the lattice in two openings of
`Lattice-Op` (`module O₁ = Lattice-Op M₃` and `module O₂ = Lattice-Op M₃`).
Its probes are the following:

+  `meetₖ` and `joinₖ`: a meet or a join of k elements written through `O₁` in
   the type of a hypothesis, `((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄ ∈ K`, and
   given where the same meet or join through `O₂` is expected;
+  `transₖ`: `Lattice-Order`'s `≤-trans` with its elements left implicit, its
   hypotheses written through `O₁` and its conclusion through `O₂`, where
   x, y and z are single elements (`trans₁`) or meets of k elements (not at
   the intervals, where it does not check);
+  `one₈`, at the interval of a parameter only: a meet of eight elements
   through `O₁` in the hypothesis and in the conclusion.

Every meet and join of these probes is nested on the left,
`((x₁ ∧ x₂) ∧ x₃) ∧ x₄`.

A section of `Probes.Spelling` has one opening, `module O = Lattice-Op 𝑳`; a
private definition of the lattice's meet, `_⊓_ = meet 𝑳`, where `meet` is
`Lattice-Op`'s own `_∧_`, opened without an argument; `Lattice-Order`'s `_≤_`;
and a lemma about one element, `lemma : (x : C) → x ∈ K → x ∈ K`.  The
interval's section leaves out the probes that do not check there, and the last
two are at `M 3` and L₇ only.  Its probes are the following:

+  `copyₖ`, `ownₖ` and `fullₖ`: the lemma applied at a meet of k elements,
   which the statement and the term both write out, through `O` (`copyₖ`),
   with `_⊓_` (`ownₖ`) or with `meet 𝑳` (`fullₖ`); and `inferₖ`, where the
   statement writes the meet through `O` and the term leaves it to Agda
   (`lemma _ p`);
+  `trans-copyₖ` and `trans-handₖ`: `≤-trans` at meets of k elements with the
   order written out as an equation, `x ∧ y ≈ x`, through `O` and with its
   elements implicit (`trans-copyₖ`), or with `_⊓_` and its elements given
   (`trans-handₖ`);
+  `trans-implicitₖ`, `trans-givenₖ` and `trans-fullₖ`: `≤-trans` at meets of
   k elements with the order stated by `_≤_`, the meets written with `_⊓_`
   and the elements implicit (`trans-implicitₖ`) or given (`trans-givenₖ`),
   or the meets written with `meet 𝑳` and the elements given
   (`trans-fullₖ`);
+  `lower` and `closed`: `Lattice-Order`'s `∧-lowerˡ` with its two elements
   given, and `≤-trans` at closed elements with its third element given.

The probes are written out at each lattice, never once in a module over a
lattice parameter that is then applied at each lattice: Agda checks such a
module once, at the parameter, where nothing computes, and an application of
it checks nothing again.  Each module stops at probes of one to three seconds.
The larger sizes that its comments name were checked in modules of their own,
and what each did is below (the join of eight elements at `𝟐 ×ˡ 𝟑` was not
tried).

## The sitting

Every figure below comes from one sitting, on 2026-12-23 between 21:14 and
22:52, with Agda 2.9.0, the standard library 2.4.1, agda-algebras `v3.0.0`
(its release `v3.1.0` where a figure says so), and this library's modules as
at `d44e816` (the probes change none of them).  It ran on an Intel i9-12900H
laptop on mains power, pinned to core 2, a performance core.  Its log, with
machine paths stripped, is [`sitting-2026-12-23.log`](sitting-2026-12-23.log),
beside this file; the modules that it checked on their own are not in the
repository.

Other sessions' work on the other cores slows the core that runs a check, and
a first attempt at this sitting was discarded for that.  So one fixed module,
the calibration module (the section `M-3` of `Probes.Cases` cut down to
`meet₇`, in a module of its own), was checked before and after the two runs of
`make probes`, and before and after each module that was measured on its own.
The two runs were kept when the three readings around them agreed within
7 percent, and a module's figure when the readings before and after it were
within 7 percent of the mean of those three (1,656 ms).  The readings kept ran
from 1,652 to 1,770 ms; 12 of the 43 modules measured on their own had to be
run again for it.

`make probes` ran twice, and the two runs agreed within 4 percent on every row
of 100 ms or more (the median difference was under 1 percent); the first is
given.  Below 100 ms a row is not a measurement to two figures: garbage
collection alone moves it by tens of milliseconds, and where a collection
falls depends on the module around the definition.  L₇'s join of eight
elements read 88 and 89 ms in `Probes.Tables` in the two runs, 76 ms in a
module of its own, and 101 ms in the copy of `Probes.Tables` that differs from
it by one flag (below).  Above 100 ms a row is good to about a fifth, whatever
the calibration says: `M 3`'s meet of seven read 1,652 to 1,770 ms as the
calibration module, 1,693 ms in `Probes.Cases`, and 2,033 ms in a module that
differs from the calibration module by its name alone.  "Under 10" means that
the profile did not list the definition.  A figure for a probe that a module
leaves out, or for a copy with another pragma, is from one run.

## The measurements

### Two spellings of a meet or a join

A meet or a join of k elements, through two openings of `Lattice-Op`, took the
following (milliseconds):

| Lattice | | 2 | 4 | 6 | 7 | 8 | 10 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| an arbitrary lattice | meet | under 10 | under 10 | under 10 |  | under 10 | under 10 | under 10 |
|  | join | under 10 | under 10 | under 10 |  | under 10 | under 10 | under 10 |
| M₃, by its tables | meet | under 10 | under 10 | under 10 |  | 22 | 94 | 432 |
|  | join | under 10 | under 10 | under 10 |  | 27 | 109 | 849 |
| N₅, by its tables | meet | under 10 | under 10 | under 10 |  | 18 | 76 | 303 |
|  | join | under 10 | under 10 | under 10 |  | 27 | 107 | 456 |
| 2 × 3, by its tables | meet | under 10 | under 10 | under 10 |  | 65 | 107 | 421 |
|  | join | under 10 | under 10 | under 10 |  | 38 | 225 | 944 |
| L₇, by its tables | meet | under 10 | under 10 | under 10 |  | 35 | 138 | 556 |
|  | join | under 10 | under 10 | 13 |  | 88 | 226 | 1,144 |
| `M 3`, by cases | meet | under 10 | under 10 | 240 | 1,693 | heap exhausted |  |  |
|  | join | under 10 | under 10 | 284 | 1,679 | heap exhausted |  |  |
| `M 30`, by cases | meet | under 10 | under 10 | 210 | 1,687 | heap exhausted |  |  |
|  | join | under 10 | under 10 | 209 | 1,677 | heap exhausted |  |  |

The four entries "heap exhausted" come from modules of their own: each ran out
of a 4 GB heap, after 21 to 22 s.  At the tables, the same way, a meet of
fourteen elements took 1,794 ms at M₃ and 5,063 ms at L₇, and a meet of
sixteen at L₇ ran out of the heap after 14 s.

At the constructions (milliseconds):

| Lattice | | 2 | 3 | 4 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| the product of two lattice parameters | meet |  |  |  |  |  | 13 |
|  | join |  |  |  |  |  | 12 |
| `𝟐 ×ˡ 𝟑` | meet | under 10 |  | 38 | 595 | 2,352 |  |
|  | join | under 10 |  | 33 | 510 | 2,635 |  |
| an interval of a lattice parameter | meet | under 10 | 687 | 1,790 |  |  |  |
|  | join | under 10 | 516 | 1,523 |  |  |  |
| `𝟐×𝟑 [ 0F , 3F ]` | meet | under 10 |  |  |  |  |  |
|  | join | under 10 |  |  |  |  |  |

In modules of their own, a meet of eight elements at `𝟐 ×ˡ 𝟑` took 11,453 ms
and reached 4.1 GB of memory, the edge of the 4 GB heap; a meet at the
interval of a lattice parameter took 5,405 ms at six elements and 10,964 ms at
eight; and a meet of three elements at `𝟐×𝟑 [ 0F , 3F ]` ran out of the heap
after 35 s.  At the interval of a parameter, a meet of eight elements through
one opening on both sides (`one₈`) took under 10 ms: the cost there is that of
the two spellings, and it starts at three elements.

### `≤-trans` with its elements implicit

`≤-trans` with its elements implicit, its hypotheses through `O₁` and its
conclusion through `O₂`, took the following (milliseconds):

| Lattice | single elements | meets of 2 | meets of 3 | meets of 4 |
| --- | --- | --- | --- | --- |
| an arbitrary lattice | under 10 | under 10 | under 10 | under 10 |
| M₃ | under 10 | under 10 | under 10 | 19 |
| N₅ | under 10 | under 10 | under 10 | 19 |
| 2 × 3 | under 10 | under 10 | 13 | 26 |
| L₇ | under 10 | under 10 | 15 | 35 |
| `M 3` | under 10 | under 10 | 25 | 160 |
| `M 30` | under 10 | under 10 | 24 | 158 |
| the product of two lattice parameters | under 10 |  |  |  |
| `𝟐 ×ˡ 𝟑` | under 10 | 67 |  |  |

Every one of these checks, and that is a fact about `≤-trans` and about these
lattices' equality, not about lemmas in general.  `x ≤ y` is `x ∧ y ≈ x`, and
at a table lattice `≈` is `_≡_`, so the hypotheses name x and y outright, on a
right-hand side, and only z is read through a meet.  At M₃, at `M 3` and at
L₇, each in a module of its own, two applications fail with
`UnsolvedConstraints`, as follows:

+  `≤-trans` at closed elements, `1F ≤ 4F → 4F ≤ 4F → 1F ≤ 4F`, where the meet
   that holds z computes; with `{z = 4F}` it checks (`closed` of
   `Probes.Spelling`);
+  `∧-lowerˡ`, at `(x ⊓ y) ≤ x`, whose type names neither element outright;
   with both given it checks (`lower`).

At a lattice that is a module parameter `∧-lowerˡ` checks with its elements
implicit, since nothing computes there.  At the interval of one, and at
`𝟐×𝟑 [ 0F , 3F ]`, where the equality is the lattice's on the first components
and so names no member outright, `≤-trans` at single elements does not check
(`UnsolvedMetaVariables`).  agda-groups found the same of `∼-sym` and
`∼-trans` at its groups given by their tables (its issue [66][groups-66]),
where `a ∼ b` puts both elements under the product.

### How the statement is spelled

In `Probes.Spelling`, at meets of k elements (milliseconds; "at 4 and 6" gives
k):

| The statement and the term | `M 3` | L₇ | `𝟐 ×ˡ 𝟑` | an interval of a parameter |
| --- | --- | --- | --- | --- |
| a lemma at a meet written out through one opening, in the statement and in the term (`copy`) | 13 and 548 at 4 and 6 | 88 and 381 at 8 and 10 | 62 and 1,149 at 4 and 6 | 1,391 at 3 |
| the same, the element left to Agda (`infer`) | under 10 at 8 | under 10 at 12 | under 10 at 8 | under 10 at 8 |
| the meet written out with the private definition (`own`) | under 10 at 8 | under 10 at 12 | under 10 at 8 | under 10 at 8 |
| the meet written out with `Lattice-Op`'s own name (`full`) | under 10 at 8 | 15 at 12 | 10 at 8 | 11 at 8 |
| `≤-trans`, elements implicit, the order as an equation, the meets through the opening (`trans-copy`) | 154 at 4 | 648 at 8 | 1,415 at 4 | does not check |
| `≤-trans`, elements implicit, `_≤_` and the private definition (`trans-implicit`) | 158 at 4 | 702 at 8 | 1,431 at 4 | does not check |
| `≤-trans`, elements given, the order as an equation of the private definition (`trans-hand`) | 197 at 4 | 314 at 8 | 1,178 at 4 | under 10 at 3 |
| `≤-trans`, elements given, `_≤_` and the private definition (`trans-given`) | under 10 at 8 | under 10 at 12 | under 10 at 8 | under 10 at 8 |
| `≤-trans`, elements given, `_≤_` and `Lattice-Op`'s own name (`trans-full`) | 39 at 8 | 67 at 12 | 41 at 8 | 42 at 8 |

So one opening of `Lattice-Op` used on both sides is not a remedy.  A name
opened at the lattice is a copy, and agda-algebras' README has the reason:
Agda keeps a copy in a type and replaces it by its original in a term, so the
two never match syntactically.  A private definition and `Lattice-Op`'s own
name are not copies.  With either, and with the order stated by `_≤_`, what is
left to pay for at `≤-trans` is an element that Agda must find: `≤-trans` with
its elements implicit costs what the opening costs (158 and 154, 702 and 648,
1,431 and 1,415 ms), and with them given it took under 10 ms with the private
definition at each of the four lattices, and 39 to 67 ms with `Lattice-Op`'s
own name.  A lemma whose type holds a meet or a join outside `_≤_`
(`∧-lowerˡ`, `∧-greatest`) stays slow with all of that followed:
`Lattice-Order` opens `Lattice-Op 𝑳` itself, so the lemma's type holds that
opening's copy of the operation, which neither name matches.  Restated once at
variables, as `lower` is, and applied, it matches as written.  The sitting has
no probe of this.  Checked after it, at `M 3`, in modules of their own:
`∧-lowerˡ` with its elements given and the meets by `_⊓_` exhausted the heap
at meets of six, and `lower` applied at meets of eight took under 10 ms.  The
guide has this as its fourth rule, and the probe is left to issue [#34].
Written out as an equation, the order is slow at the first three lattices even
with the elements given (197, 314 and 1,178 ms), so `_≤_` is part of the
spelling; the sitting did not find out why.  At the interval that equation was
cheap at three elements, and the two probes with implicit elements do not
check at all (`UnsolvedMetaVariables`, at single elements, in modules of their
own).  An element that a hypothesis's type already names costs nothing when it
is left to Agda (`infer`).

### The shape of the meet

All the growth above is that of a meet nested on the left, where each meet's
first argument is the meet before it.  A meet can also be nested on the right,
`x₁ ∧ (x₂ ∧ (x₃ ∧ x₄))`, or balanced, split into two halves and each half
again, `(x₁ ∧ x₂) ∧ (x₃ ∧ x₄)`.  In modules of their own, through two
openings, as follows:

+  at M₃, by its tables, a meet of twelve elements took 340 ms nested on the
   left, under 10 ms nested on the right and under 10 ms balanced; a meet
   of twenty-four took 10 ms nested on the right and 13 ms balanced;
+  at `M 3`, by cases, a meet nested on the right took 159 ms at eight
   elements and 12,487 ms at twelve, and a balanced one 129 ms at sixteen
   and 251 ms at twenty-four.

So at M₃ only the nesting on the left costs, and at `M 3` every shape does,
the balanced one least.

### Memory

The peak memory of a whole module, read by `/usr/bin/time`, was 0.34 GB for
`Probes.Control`, 2.1 GB for `Probes.Tables`, 1.8 GB for `Probes.Cases`,
2.3 GB for `Probes.Constructions` and 2.5 GB for `Probes.Spelling`, under the
4 GB heap.

### `--call-by-name` and `--lossy-unification`

With `--call-by-name` in the pragma, every probe of the copy of
`Probes.Tables` was under 10 ms, and a meet of twenty elements at L₇, in a
module of its own, took 10 ms.  In the copy of `Probes.Cases`, a meet or a
join of six elements took 15 to 16 ms, of seven 45 ms, and `≤-trans` at meets
of four 16 ms.  So at the tables the cost is that of Agda's evaluation by
need, all of it as far as measured, which Agda issue [4060][agda-4060]
records, as agda-algebras found at its groups.

At `M n` the flag leaves an exponential.  A meet at `M 3`, in modules of their
own with the flag, took 135, 408, 1,204, 3,462 and 10,553 ms at eight to
twelve elements: about three times as long with each element (2.9 to 3.0),
where it grew about seven times without the flag from six elements to seven
(5.9 to 8.0).  The meet of `M n` writes each argument three times (`meet x y
(x ≟ y) (x ≟ ⊤ᴹ) (y ≟ ⊤ᴹ)`), so a repair of that issue in Agda would leave
`M n` slow.

With `--lossy-unification` in the pragma, the flag that
`Lattices.Examples.Central` is checked with, the copies of `Probes.Tables` and
`Probes.Cases` took what the modules take: their rows of 100 ms or more were
within 20 percent of the modules' (7 percent at the median).

### A cost of another kind: `Lattices.Examples.Central`

`Lattices.Examples.Central` is checked with `--lossy-unification`, and its
prose says why: its two applications of `central-decomposition` are slow
without the flag.  A copy of the module without the flag ran out of a 4 GB
heap after 61 s.  The first application alone, at `M 2`, with its type written
out (`proj₁ (M 2) ≅ proj₁ (M 2 [ 0F , 1F ] ×ˡ M 2 [ 1F , 3F ])`), took
26,634 ms in a module without the flag; with the theorem's elements given as
well, 26,369 ms; and under 10 ms with the elements given and the type left to
Agda (`iso : _`).  So what costs there is the comparison of the written type
with the theorem's, through `_[_,_]` and `_×ˡ_`.  That is not the cost of the
probes, the flag that cures it does nothing for them, and the sealed view does
not cure it (below).

### The sealed view, at agda-algebras `v3.1.0`

agda-algebras' release `v3.1.0` carries `Setoid.Algebras.Sealed`, and its
probes' README says that `Sealed` with `sealed-⊧` gives a view of a structure
for which none is packaged.  The view measured here is `Sealed` of the
lattice's algebra with the lattice's equations carried across, as its
`Classical.Sealed.Group` builds the group's, in a scratch module and not yet
in this library:

    Sealedˡᵃ : Lattice α ρ → Lattice α ρ
    Sealedˡᵃ 𝑳 = Sealed (proj₁ 𝑳) ,
      λ i → sealed-⊧ (proj₁ 𝑳) (proj₁ (Th-Lattice i)) (proj₂ (Th-Lattice i)) (proj₂ 𝑳 i)

The sitting's tree pinned `v3.0.0`, so the figures of this section come from a
scratch copy of it entered with `AGDA_ALGEBRAS_DIR`, the dev shell's variable
that overrides the pin, naming a copy of `v3.1.0`'s sources; `make check` and
`make probes` pass there.  At that view, through two openings of `Lattice-Op`,
the same sitting measured the following (milliseconds):

| | `M 3` | L₇ |
| --- | --- | --- |
| a meet of 16 elements | under 10 | under 10 |
| a meet of 32 elements | 12 | 11 |
| `≤-trans`, its elements implicit, at meets of 8 | 11 | 10 |
| moving a meet of 6 and of 8 back to the lattice, the lattice's side in `Lattice-Op`'s own names, every element given | 17 and 31 | 15 and 29 |
| moving a meet of 6 back, the lattice's side through an opening | 314 | 20 |

A meet of eight elements at the view of `𝟐 ×ˡ 𝟑`, and at the view of an
interval of a lattice parameter, took under 10 ms.  At the views of M₃, of
`M 3` and of L₇, `∧-lowerˡ` with its elements implicit and `≤-trans` at closed
elements both check, where neither checks at the lattice.  A meet is moved
back by a lemma stated in `Lattice-Op`'s own names, the seal's own equation
followed by the lattice's `∧-cong`, as `Classical.Sealed.Group` moves a
product.  The first application of `central-decomposition` of the section
above, there with the theorem's hypotheses as module parameters, took
32,242 ms at the view of `M 2`, against 25,921 ms at `M 2` itself in the same
tree.

## What the measurements say

+  **Nothing computes at the control**, and every probe there was under 10 ms.
   The product of two lattice parameters is a second control: a meet of
   eight elements took 13 ms.
+  **At the literal tables**, no meet or join of eight elements in
   `Probes.Tables` reached the 100 ms that the decision calls slow (the
   rows are 18 to 88 ms, with the caveat above on rows under 100 ms).  From
   ten elements to twelve the time multiplied by four to five in seven of
   the eight rows (3.9 to 5.1) and by 7.8 in the eighth (M₃'s join), and a
   meet of sixteen at L₇ exhausted the heap.  A time that multiplies with
   each element is what agda-algebras found of a product nested on the
   left, "when the second factor's place holds the first factor, and only
   then"; `Lattice-Op` shares the curried encoding that puts it there.
+  **At `M n`, defined by cases**, six elements took 209 to 284 ms, the time
   multiplied by about seven from six elements to seven, and a meet or a
   join of eight exhausted the heap.  `M 3` and `M 30` grow alike (their
   rows at seven elements are within 1 percent), so what decides the cost
   is the shape of the operation, not the size of the carrier: at six
   elements M₃ by its tables took under 10 ms and `M 3`, the same lattice
   by cases, 240 and 284 ms.
+  **At a product or an interval** the cost is higher still: `𝟐 ×ˡ 𝟑` took 510
   and 595 ms at six elements, an interval of a lattice parameter 516 and
   687 ms at three, and an interval of 2 × 3 exhausted the heap at three.
   So a lattice need not be given by a table, or be built from closed
   elements at all, for a comparison at it to be slow: its meet and join
   have only to reduce.
+  **`≤-trans` with implicit elements** checks at every lattice of the first
   three modules and at the products, and its cost grows with the meets in
   its hypotheses: 19 to 35 ms at meets of four elements at the tables, and
   158 and 160 ms at `M n`.  At a lattice whose meet computes, a lemma
   whose type names no element outright (`∧-lowerˡ`) does not check with
   its elements implicit, and by the decision's fourth count that makes the
   tables slow too.
+  **The spelling decides the cost where a lemma is applied**: with the order
   by `_≤_`, the elements given and the meets by a private definition,
   `≤-trans` at meets of eight elements (twelve at L₇) took under 10 ms at
   the four lattices of `Probes.Spelling`, and 39 to 67 ms with
   `Lattice-Op`'s own name.  Each of the three spellings that break a rule
   took 154 to 1,431 ms at meets of four (eight at L₇) at the first three
   lattices, and at the interval those with implicit elements do not check.
+  **The sealed view removes the cost of a comparison**, at `M 3`, at L₇, at
   `𝟐 ×ˡ 𝟑` and at an interval of a lattice parameter, lets Agda find the
   elements that it cannot find at the lattice, and leaves the move of a
   meet between the lattice and its view to be written by the guide's
   rules.  It does not touch the cost at `Lattices.Examples.Central`.

[#30]: https://github.com/ualib/agda-lattices/issues/30
[#34]: https://github.com/ualib/agda-lattices/issues/34
[algebras-probes]: https://github.com/ualib/agda-algebras/blob/master/probes/README.md
[agda-4060]: https://github.com/agda/agda/issues/4060
[groups-66]: https://github.com/ualib/agda-groups/issues/66
[decision]: ../CONTRIBUTING.md#comparisons-at-a-concrete-lattice
