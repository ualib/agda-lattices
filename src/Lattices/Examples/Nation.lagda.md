---
layout: default
file: "src/Lattices/Examples/Nation.lagda.md"
title: "Lattices.Examples.Nation module"
date: "2026-11-01"
author: "the agda-algebras development team"
---

### Nation's theorem on the two five-element lattices

This is the [Lattices.Examples.Nation][] module of the [agda-lattices][] library.

Nation's theorem ([Freese, Ježek, and Nation (1995)][], Theorem 5.55, proved in
[Lattices.Nation.Theorem][]) says that a finite lattice embeds in a free
lattice if and only if it is semidistributive and satisfies (W).  This module
runs the vocabulary of its proof on the diamond `M₃`{.AgdaFunction}
([Lattices.Examples.M3][]) and the pentagon `N₅`{.AgdaFunction}
([Lattices.Examples.N5][]), the two five-element lattices that are not
distributive, as follows.

+  **`M₃`**.  The diamond fails the meet semidistributive law
   (`M₃-not-meetSemidistributive`{.AgdaFunction} of [Lattices.Examples.M3][]),
   so by Theorem 2.56 (p. 50) some join irreducible `a` has no `κ(a)`, the
   largest element above the lower cover of `a` and not above `a`.  The atom
   `a` is one (`M₃-no-κ`{.AgdaFunction}), and by symmetry so are `b` and `c`:
   the elements not above `a` are `⊥`, `b` and `c`, and an upper bound of `b`
   and `c` is `⊤`, which lies above `a`.  The converse of Theorem 2.56
   (`¬SD∧→no-κ`{.AgdaFunction} of [Lattices.Nation.Kappa][]) finds such an
   element from the failure of (SD∧) alone, and the element it names is the
   atom `a` (`M₃-κ-missing`{.AgdaFunction}).  So the vocabulary of
   [Lattices.Nation.Kappa][], whose `κ` assumes (SD∧), does not reach `M₃`;
   by the easy direction `M₃` is a sublattice of no free lattice
   ([Lattices.Examples.SublatticesOfFree][]).
+  **`N₅`**.  The pentagon is semidistributive and satisfies (W).  It has no
   C-cycle, decided: it is lower bounded (no D-cycle, by
   `lowerBounded?`{.AgdaFunction} of [Lattices.Bounded.Finite][]), and a
   C-cycle would be a D-cycle (Theorem 2.59 (3), `C ⊆ D`, in
   [Lattices.Nation.Bounded][]); so `N₅` is the case of Lemma 5.54 that Lemma
   2.62 settles by itself (`N₅-noCCycle`{.AgdaFunction}).  By the theorem it
   embeds in `FL(3)`, with no hypothesis (`N₅-embedsFL3`{.AgdaFunction}), where
   [Lattices.Examples.SublatticesOfFree][] takes the record as a parameter or
   writes an embedding by hand.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Examples.Nation where

-- Imports from agda-stdlib -------------------------------------------------------
open import Data.Fin.Base               using ( Fin )
open import Data.Fin.Patterns           using ( 0F ; 1F ; 2F ; 3F ; 4F )
open import Data.Product                using ( _×_ ; _,_ ; Σ-syntax ; proj₁ )
open import Function                    using ( case_of_ )
open import Relation.Binary.PropositionalEquality  using ( _≡_ ; refl )
open import Relation.Nullary            using ( ¬_ )
open import Relation.Nullary.Decidable  using ( from-yes )

-- Imports from agda-lattices -----------------------------------------------------
open import Lattices.Bounded.Finite    using ( module JoinDependency )
open import Lattices.Examples.M3       using ( M₃-laws ; a ; b ; c ; M₃-not-meetSemidistributive )
                                       renaming ( _∧_ to _∧³_ ; _∨_ to _∨³_ )
open import Lattices.Examples.N5       using ( N₅ ; N₅-laws ; N₅-joinSemidistributive
                                             ; N₅-meetSemidistributive ; N₅-satisfiesW )
open import Lattices.Free.Universal    using ( FL )
open import Lattices.Nation.Basic      using ( Embeds )
open import Lattices.Nation.Bounded    using ( module Bounded )
open import Lattices.Nation.Kappa      using ( KappaExists ; ¬SD∧→no-κ )
open import Lattices.Nation.Theorem    using ( table-S×W→embedsFL3 )
open import Lattices.Semidistributive.Basic  using ( IsSemidistributive )
```
-->

#### `M₃`: no `κ` at an atom

The lower cover of the atom `a` is `⊥`, below everything, so `κ(a)` would be
the largest element not above `a`.  The statement quantifies over the elements
of `M₃`, which are the five codes, and the proof is by cases on the candidate:
`b` and `c` are not above `a`, and one of them is not below any candidate but
`⊤`, which is above `a`.  The order is read off the meet table, so each case
is a closed equation.

```agda
-- The implicit tables are given at every module or theorem applied to a concrete lattice.
module ᴹ³ = JoinDependency {n = 4} {_∧³_} {_∨³_} M₃-laws

-- No element not above the atom a lies above every element not above a: κ(a) does not exist.
-- By cases on the candidate: b or c is not below ⊥, a, b or c, and ⊤ is above a.
M₃-no-κ : ¬ (Σ[ k ∈ Fin 5 ] (¬ a ᴹ³.≤ k) × (∀ u → ¬ a ᴹ³.≤ u → u ᴹ³.≤ k))
M₃-no-κ (0F , _    , bound)  = case bound b (λ ()) of λ ()
M₃-no-κ (1F , _    , bound)  = case bound b (λ ()) of λ ()
M₃-no-κ (2F , _    , bound)  = case bound c (λ ()) of λ ()
M₃-no-κ (3F , _    , bound)  = case bound b (λ ()) of λ ()
M₃-no-κ (4F , a≰⊤  , _)      = a≰⊤ refl
```

The converse of Theorem 2.56 says the same with no case analysis: from the
failure of (SD∧), decided, it names a join irreducible element without `κ`
in the general form, with the lower cover in the statement
(`KappaExists`{.AgdaFunction} of [Lattices.Nation.Kappa][]); the sweep finds
the failing instance `a ∧ b = a ∧ c = ⊥` with `a ∧ (b ∨ c) = a`, and the
element named is `a`, by evaluation.

```agda
-- The converse of Theorem 2.56 on M₃: a join irreducible element without κ.
M₃-κ-missing : Σ[ e ∈ Fin 5 ] ᴹ³.HasOneLowerCover e × ¬ KappaExists {n = 4} {_∧³_} {_∨³_} M₃-laws e
M₃-κ-missing = ¬SD∧→no-κ {n = 4} {_∧³_} {_∨³_} M₃-laws M₃-not-meetSemidistributive

-- The element it names is the atom a.
M₃-κ-missing-at-a : proj₁ M₃-κ-missing ≡ a
M₃-κ-missing-at-a = refl
```

#### `N₅`: no C-cycle, and the embedding

```agda
N₅-SD : IsSemidistributive N₅
N₅-SD = N₅-joinSemidistributive , N₅-meetSemidistributive

-- N₅ has no C-cycle: it is lower bounded, decided, and C ⊆ D.
N₅-noCCycle : ∀ {k} → ¬ Bounded.CCycle N₅-laws N₅-SD k
N₅-noCCycle =
  Bounded.lowerBounded→noCCycle  N₅-laws N₅-SD
                                 (from-yes (JoinDependency.lowerBounded? N₅-laws))

-- N₅ embeds in FL(3), by Nation's theorem.
N₅-embedsFL3 : Embeds N₅ (FL (Fin 3))
N₅-embedsFL3 = table-S×W→embedsFL3 N₅-laws N₅-SD N₅-satisfiesW
```

The module checks in under a second of its own.
