---
layout: default
file: "src/Lattices/Nation.lagda.md"
title: "Lattices.Nation module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Nation's theorem

This is the [Lattices.Nation][] module of the [agda-lattices][] library.

*Nation's theorem* ([Freese, Ježek, and Nation (1995)][], Theorem 5.55) says
that a finite lattice is a sublattice of a free lattice if and only if it is
semidistributive and satisfies Whitman's condition (W).  The library states it
once, as the record `NationsTheorem`{.AgdaRecord}, proves its easy direction,
and proves its hard direction by Nation's argument of the book's Chapter V,
Section 3, on the table lattices of [Lattices.Table][].  This is a barrel
module: it declares nothing of its own and re-exports the statement and the
parts of the proof that are cheap to check.

### Guide to the submodules of <span class="AgdaModule">Lattices.Nation</span>

+  [Lattices.Nation.Basic][]: the record `NationsTheorem`{.AgdaRecord}, the
   easy direction (`embeds→S×W`{.AgdaFunction}), the decision of the record's
   hypothesis on a finite lattice, and Corollary 1.9;
+  [Lattices.Nation.Order][]: the order lemmas for a table lattice and its dual
   that the other modules use at every turn;
+  [Lattices.Nation.Kappa][]: the map `κ` and Jónsson's relations `A`, `B` and
   `C` in a finite semidistributive lattice (pp. 49 to 51);
+  [Lattices.Nation.Cycle][]: C-cycles, minimal C-cycles and their
   subsequences;
+  [Lattices.Nation.Bounded][]: a finite semidistributive lattice is lower
   bounded exactly when it has no C-cycle (Lemma 2.62), and is then bounded
   (Corollary 2.65);
+  [Lattices.Nation.Configurations][]: the three configurations that (W)
   excludes from a finite lattice (Lemmas 5.38 to 5.40);
+  [Lattices.Nation.BType][]: consecutive A's and B's in a minimal C-cycle, and
   B-type sequences (pp. 111 to 114);
+  [Lattices.Nation.Lemma542][]: Lemma 5.42, a B-type sequence followed by an
   A, in three cases;
+  [Lattices.Nation.Subsequences][]: Lemmas 5.43 to 5.46, the subsequences of a
   minimal C-cycle ending in an A.

The rest of the proof is left out, by the library's rule that no barrel
imports a module that is slow to check (3 s or more of its own), or one that
imports such a module.  Four modules are slow:
[Lattices.Nation.Lemma547][] (Lemma 5.47, 3.1 s), [Lattices.Nation.Lemma551][]
(Lemma 5.51, 4.9 s), [Lattices.Nation.NoCycle][] (Lemma 5.54, an S-lattice
contains no C-cycle, 32.0 s) and [Lattices.Nation.Lemma554][] (Lemma 5.54 for a
table lattice, and boundedness, 19.4 s), each measured on 2026-10-22.  Four
more import them: [Lattices.Nation.Lemma548][] (Lemma 5.48),
[Lattices.Nation.Extension][] (Lemmas 5.49 and 5.50),
[Lattices.Nation.Alternating][] (Lemmas 5.52 and 5.53) and
[Lattices.Nation.Theorem][], which inhabits `NationsTheorem`{.AgdaRecord} at
every universe level (`nations-theorem`{.AgdaFunction}) and states
Theorem 5.55 as one definition, `FJN-5·55`{.AgdaRecord}.  Import any of them
by name.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Nation where

open import Lattices.Nation.Basic           public
open import Lattices.Nation.Bounded         public
open import Lattices.Nation.BType           public
open import Lattices.Nation.Configurations  public
open import Lattices.Nation.Cycle           public
open import Lattices.Nation.Kappa           public
open import Lattices.Nation.Lemma542        public
open import Lattices.Nation.Order           public
open import Lattices.Nation.Subsequences    public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Nation]: Lattices.Nation.html
[Lattices.Nation.Alternating]: Lattices.Nation.Alternating.html
[Lattices.Nation.Basic]: Lattices.Nation.Basic.html
[Lattices.Nation.Bounded]: Lattices.Nation.Bounded.html
[Lattices.Nation.BType]: Lattices.Nation.BType.html
[Lattices.Nation.Configurations]: Lattices.Nation.Configurations.html
[Lattices.Nation.Cycle]: Lattices.Nation.Cycle.html
[Lattices.Nation.Extension]: Lattices.Nation.Extension.html
[Lattices.Nation.Kappa]: Lattices.Nation.Kappa.html
[Lattices.Nation.Lemma542]: Lattices.Nation.Lemma542.html
[Lattices.Nation.Lemma547]: Lattices.Nation.Lemma547.html
[Lattices.Nation.Lemma548]: Lattices.Nation.Lemma548.html
[Lattices.Nation.Lemma551]: Lattices.Nation.Lemma551.html
[Lattices.Nation.Lemma554]: Lattices.Nation.Lemma554.html
[Lattices.Nation.NoCycle]: Lattices.Nation.NoCycle.html
[Lattices.Nation.Order]: Lattices.Nation.Order.html
[Lattices.Nation.Subsequences]: Lattices.Nation.Subsequences.html
[Lattices.Nation.Theorem]: Lattices.Nation.Theorem.html
[Lattices.Table]: Lattices.Table.html
[Freese, Ježek, and Nation (1995)]: https://doi.org/10.1090/surv/042
