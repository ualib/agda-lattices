---
layout: default
file: "src/Lattices/Bounded/Day.lagda.md"
title: "Lattices.Bounded.Day module"
date: "2026-11-01"
author: "the agda-lattices development team"
---

### Day's theorem: a finite lower bounded lattice is bounded exactly when it is meet semidistributive

This is the [Lattices.Bounded.Day][] module of the [agda-lattices][] library.

Alan Day's theorem, [Freese, Ježek, and Nation (1995)][], Theorem 2.64
(p. 54): a finite, lower bounded lattice is bounded if and only if it is meet
semidistributive.  The book proves it from Theorem 2.20 and the lemmas of its
Section II.5, and so does this module, on the table lattices of
[Lattices.Table][], with "bounded" the `Bounded`{.AgdaFunction} of
[Lattices.Bounded.Finite][] (no D-cycle and no Dᵈ-cycle) and the laws the
library's own ([Lattices.Semidistributive][]).

+  **Only if** (`bounded→meetSemidistributive`{.AgdaFunction}): an upper
   bounded lattice satisfies (SD∧), by the dual of Theorem 2.20's finite form
   ([Lattices.Bounded.Semidistributive][]).
+  **If** (`lowerBounded×SD∧→bounded`{.AgdaFunction}): a lower bounded
   lattice satisfies (SD∨), by Theorem 2.20, so with (SD∧) it is
   semidistributive; a lower bounded semidistributive lattice has no C-cycle
   (Lemma 2.62, `lowerBounded→noCCycle`{.AgdaFunction} of
   [Lattices.Nation.Bounded][]), and a finite semidistributive lattice with no
   C-cycle is bounded (Corollary 2.65, `noCCycle→bounded`{.AgdaFunction}
   there, through Nation's duality Lemma 2.63).  This is the book's argument,
   which supposes a lower bounded semidistributive lattice that is not upper
   bounded, takes the Cᵈ-cycle that the dual of Lemma 2.62 gives, carries it
   to a C-cycle by the dual of Lemma 2.63, and contradicts Lemma 2.62; read
   on what [Lattices.Nation.Bounded][] proves, no contradiction is needed.

`FJN-2·64`{.AgdaFunction} is the theorem as one definition, and
`days-theorem`{.AgdaFunction} its proof.  Every hypothesis is decidable on a
table lattice (`lowerBounded?`{.AgdaFunction}, `bounded?`{.AgdaFunction},
`isMeetSemidistributive?`{.AgdaFunction}); [Lattices.Examples.Day][] runs the
theorem on the pentagon, which it proves bounded, and on the seven-element
lattice of FJN Figure 2.2, which it proves not upper bounded.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Bounded.Day where

open import Agda.Primitive  using () renaming ( Set to Type )

-- Imports from the Agda Standard Library ---------------------------------------
open import Data.Fin.Base   using ( Fin )
open import Data.Nat.Base   using ( ℕ ; suc )
open import Data.Product    using ( _,_ )
open import Function        using ( _⇔_ ; mk⇔ )
open import Level           using ( 0ℓ )

-- Imports from the Agda Universal Algebra Library ------------------------------
open import Classical.Structures.Lattice.Basic  using ( Lattice )

-- Imports from this library ----------------------------------------------------
open import Lattices.Bounded.Finite            using ( module JoinDependency ; Bounded )
open import Lattices.Bounded.Semidistributive  using ( table-lowerBounded→joinSemidistributive
                                                     ; table-upperBounded→meetSemidistributive )
open import Lattices.Nation.Bounded            using ( module Bounded ; module BoundedDuality )
open import Lattices.Semidistributive.Basic    using ( IsMeetSemidistributive ; IsSemidistributive )
open import Lattices.Table.Basic               using ( LatticeTableLaws ; tableLattice )
```
-->

#### The two directions

```agda
module _ {n : ℕ} {_∧_ _∨_ : Fin (suc n) → Fin (suc n) → Fin (suc n)}
         (laws : LatticeTableLaws _∧_ _∨_) where

  open JoinDependency laws using ( LowerBounded )

  private
    T : Lattice 0ℓ 0ℓ
    T = tableLattice _∧_ _∨_ laws

  -- Only if: a bounded table lattice is meet semidistributive (the dual of Theorem 2.20).
  bounded→meetSemidistributive : Bounded laws → IsMeetSemidistributive T
  bounded→meetSemidistributive (_ , ub) = table-upperBounded→meetSemidistributive laws ub

  -- If: a lower bounded, meet semidistributive table lattice is bounded (Theorem 2.20,
  -- Lemma 2.62 and Corollary 2.65).
  lowerBounded×SD∧→bounded : LowerBounded → IsMeetSemidistributive T → Bounded laws
  lowerBounded×SD∧→bounded lb sd∧ =
    BoundedDuality.noCCycle→bounded laws sd (Bounded.lowerBounded→noCCycle laws sd lb)
    where
    sd : IsSemidistributive T
    sd = table-lowerBounded→joinSemidistributive laws lb , sd∧

  -- Day's theorem: a lower bounded table lattice is bounded if and only if it is
  -- meet semidistributive.
  days-theorem : LowerBounded → Bounded laws ⇔ IsMeetSemidistributive T
  days-theorem lb = mk⇔ bounded→meetSemidistributive (lowerBounded×SD∧→bounded lb)
```

#### The statement of Theorem 2.64

Theorem 2.64 is one definition whose type is the statement, in the form of
[Lattices.Free.FJN][]: a finite lattice, read as a table lattice on
`Fin (suc n)`, that is lower bounded is bounded if and only if it is meet
semidistributive.  The statement quantifies over the size and the tables
alone, so it is a type at level zero.

```agda
-- FJN Theorem 2.64 (Day): a finite lower bounded lattice is bounded if and only
-- if it is meet semidistributive.
FJN-2·64 : Type
FJN-2·64 = ∀ {n : ℕ} {_∧_ _∨_ : Fin (suc n) → Fin (suc n) → Fin (suc n)}
           (laws : LatticeTableLaws _∧_ _∨_) → JoinDependency.LowerBounded laws
           → Bounded laws ⇔ IsMeetSemidistributive (tableLattice _∧_ _∨_ laws)

fjn-2·64 : FJN-2·64
fjn-2·64 laws = days-theorem laws
```

The module checks in under a second of its own.
