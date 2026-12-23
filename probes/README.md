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
through the same curried encoding, in `Lattice-Op`, so the same probes are
run here.  The decision they led to is recorded in `CONTRIBUTING.md`, in
[Comparisons at a concrete lattice][decision]; this file is the record of the
measurements.

## Running them

`make probes` runs the safety check over `probes/`, then
`scripts/check-probes.sh`, which checks each module of `probes/Probes/` on
its own, from a removed interface, under a 4 GB heap and a 600 s timeout,
with `--profile=definitions`, and prints each definition that the profile
lists with its time.  A definition the profile does not list took under
about 10 ms.  The target fails when a module does not check, exhausts the
heap or times out, and when Agda's output has no `Checking` line for it: a
module loaded from an interface is not checked, its profile is empty, and
every probe would read as under 10 ms.  It needs the interfaces of the
library's modules, so run it after `make check`.  It is not part of `make
check`, the aggregator or the site.

CI runs `make probes` after `make check`, so that a change to the library
that breaks a probe fails there.  CI judges only whether each probe checks;
the times of a shared runner mean nothing.

The times depend on the machine, on the core that ran the check, and on the
power state: on a laptop of the model of the sitting below (an Intel
i9-12900H), agda-algebras' probes took nearly twice as long on battery as on
mains power.  So pin the run to one
performance core, read the power state first (1 is mains power), and compare
only figures from one sitting, by their ratios, as follows:

    cat /sys/class/power_supply/AC*/online
    taskset -c 2 make probes

## The modules

The modules are the following:

+  `Probes.Control`: an arbitrary lattice, a module parameter, where nothing
   computes.
+  `Probes.Tables`: M₃, N₅, 2 × 3 and L₇ (`Lattices.Examples.M3`, `N5`,
   `Central` and `Day`), whose meet and join look an entry up in a literal
   table (`⟦ t ⟧` of `Overture.Cayley`).
+  `Probes.Cases`: `M 3` and `M 30` (`Lattices.Examples.Mn`), whose meet and
   join are defined by cases on decisions of `_≟_` about their arguments
   (`x ≟ y`, and each argument against the top or the bottom).  So n changes
   the carrier and not the term, and `M 3` is M₃ in another encoding.

Each lattice has a section of its own, whose one parameter is a predicate
`K` on the carrier, and which names the lattice in two openings of
`Lattice-Op` (`module O₁ = Lattice-Op M₃` and `module O₂ = Lattice-Op M₃`).
Its probes are the following:

+  `meetₖ` and `joinₖ`: a meet or a join of k elements written through
   `O₁` in the type of a hypothesis, `((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄ ∈ K`,
   and given where the same meet or join through `O₂` is expected;
+  `transₖ`: `Lattice-Order`'s `≤-trans` with its elements left implicit,
   its hypotheses written through `O₁` and its conclusion through `O₂`,
   where x, y and z are single elements (`trans₁`) or meets of k elements.

The probes are written out at each lattice, never once in a module over a
lattice parameter that is then applied at each lattice: Agda checks such a
module once, at the parameter, where nothing computes, and an application
of it checks nothing again.  A probe that exhausts the heap is left out of
its module, as a comment that says what it did in a module of its own.

## The sitting

Every figure below comes from one sitting, on 2026-12-22 from 21:56 to
22:00, with Agda 2.9.0, the standard library 2.4.1, agda-algebras `v3.0.0`,
and this library's modules as at `d44e816` (the probes change none of
them).  It ran on an Intel i9-12900H laptop on mains power, pinned to core
2, a performance core, while other sessions' work on other cores held the
load average between 1.2 and 3.4.  `make probes` ran twice, and the two runs
agreed within 6 percent on every row of 100 ms or more (the median
difference was 1 percent); the first is given.  Then each module ran once
more, for its peak memory, and each probe left out of a module ran once, in
a module of its own, as did a copy of `Probes.Tables` and of `Probes.Cases`
with `--call-by-name` in its pragma.  "Under 10 ms" means that the profile
did not list the definition.

## The measurements

A meet or a join of k elements, through two openings of `Lattice-Op`, took
the following (milliseconds):

| Lattice | | 2 | 4 | 6 | 8 | 10 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| an arbitrary lattice | meet and join | under 10 | under 10 | under 10 | under 10 | under 10 | under 10 |
| M₃, by its tables | meet | under 10 | under 10 | under 10 | 23 | 98 | 446 |
| | join | under 10 | under 10 | under 10 | 28 | 115 | 860 |
| N₅, by its tables | meet | under 10 | under 10 | under 10 | 19 | 80 | 319 |
| | join | under 10 | under 10 | under 10 | 28 | 113 | 479 |
| 2 × 3, by its tables | meet | under 10 | under 10 | under 10 | 67 | 113 | 451 |
| | join | under 10 | under 10 | under 10 | 40 | 241 | 1,015 |
| L₇, by its tables | meet | under 10 | under 10 | under 10 | 38 | 153 | 602 |
| | join | under 10 | under 10 | 13 | 94 | 245 | 1,257 |
| `M 3`, by cases | meet | under 10 | under 10 | 247 | heap exhausted | | |
| | join | under 10 | under 10 | 295 | heap exhausted | | |
| `M 30`, by cases | meet | under 10 | under 10 | 221 | heap exhausted | | |
| | join | under 10 | under 10 | 224 | heap exhausted | | |

At seven elements, `M 3` took 1,761 ms for the meet and 1,756 ms for the
join, and `M 30` 1,766 and 1,771 ms.  The four entries "heap exhausted" come
from modules of their own, one run each: each ran out of a 4 GB heap, after
31 s for the meet at `M 3` and after 28 s for the others.  At the tables,
the same way, a meet of fourteen elements took 2,084 ms at M₃ and 5,473 ms
at L₇, and a meet of sixteen at L₇ ran out of the heap after 18 s.

`≤-trans` with its elements implicit took the following (milliseconds):

| Lattice | single elements | meets of 2 | meets of 3 | meets of 4 |
| --- | --- | --- | --- | --- |
| an arbitrary lattice | under 10 | under 10 | under 10 | under 10 |
| M₃ | under 10 | under 10 | under 10 | 20 |
| N₅ | under 10 | under 10 | under 10 | 20 |
| 2 × 3 | under 10 | under 10 | 13 | 28 |
| L₇ | under 10 | under 10 | 17 | 38 |
| `M 3` | under 10 | under 10 | 26 | 168 |
| `M 30` | under 10 | under 10 | 25 | 166 |

Every one of them checks: Agda finds the three elements by unification at
every lattice here, where at agda-groups' groups given by their tables
`∼-sym` and `∼-trans` with implicit elements did not check (its issue
[66][groups-66]).

The peak memory of a whole module, read by `/usr/bin/time`, was 0.36 GB for
`Probes.Control`, 2.2 GB for `Probes.Tables` and 1.8 GB for `Probes.Cases`,
under the 4 GB heap.

With `--call-by-name` in the pragma, every probe of the copy of
`Probes.Tables` was under 10 ms.  In the copy of `Probes.Cases`, a meet or a
join of six elements took 16 to 18 ms, of seven 47 to 49 ms, and `≤-trans`
at meets of four 17 ms; a meet of eight at `M 3`, in a module of its own,
checked in 156 ms where it had exhausted the heap without the flag.  So most
of the cost is that of Agda's evaluation by need, which Agda issue
[4060][agda-4060] records, as agda-algebras found at its groups.  The
safety check over `probes/` accepts only the library's pragma, so these
stay copies.

## What the measurements say

+  **Nothing computes at the control**, and every probe there was under
   10 ms.
+  **At the literal tables**, a meet or a join of eight elements took 19 to
   94 ms, under the 100 ms that the decision calls slow, with L₇'s join the
   closest.  From ten elements to twelve the time multiplied by about four
   (3.9 to 7.5), and a meet of sixteen exhausted the heap.  A time that
   multiplies with each element is what agda-algebras found through the
   curried encoding that `Lattice-Op` shares, whenever the operation
   evaluates its first argument, as a table lookup does.
+  **At `M n`, defined by cases**, the time multiplied by about seven (6.0
   to 8.0) from six elements to seven, and a meet or a join of eight
   exhausted the heap.
   `M 3` and `M 30` agree, so what decides the cost is the shape of the
   operation, not the size of the carrier: at six elements M₃ by its tables
   took under 10 ms and `M 3`, the same lattice by cases, 247 and 295 ms.
+  **`≤-trans` with implicit elements** checks at every lattice, and costs
   what the meets in its hypotheses cost: 20 to 38 ms at meets of four
   elements at the tables, and 166 and 168 ms at `M n`.

[#30]: https://github.com/ualib/agda-lattices/issues/30
[algebras-probes]: https://github.com/ualib/agda-algebras/blob/master/probes/README.md
[agda-4060]: https://github.com/agda/agda/issues/4060
[groups-66]: https://github.com/ualib/agda-groups/issues/66
[decision]: ../CONTRIBUTING.md#comparisons-at-a-concrete-lattice
