---
layout: default
file: "src/Lattices/Examples/Day.lagda.md"
title: "Lattices.Examples.Day module"
date: "2026-11-01"
author: "the agda-lattices development team"
---

### Day's theorem on the pentagon and on the seven-element lattice of FJN Figure 2.2

This is the [Lattices.Examples.Day][] module of the [agda-lattices][] library.

Day's theorem ([Freese, Ježek, and Nation (1995)][], Theorem 2.64, proved in
[Lattices.Bounded.Day][]) says that a finite lower bounded lattice is bounded
if and only if it is meet semidistributive.  This module runs it, with the
finite form of Theorem 2.20 ([Lattices.Bounded.Semidistributive][]) and the
converse of Theorem 2.56 ([Lattices.Nation.Kappa][]), on two lattices, every
hypothesis decided, as follows.

+  **`N₅`** ([Lattices.Examples.N5][]) is lower bounded (no D-cycle, by
   `lowerBounded?`{.AgdaFunction} of [Lattices.Bounded.Finite][]) and meet
   semidistributive, so by Day's theorem it is bounded
   (`N₅-bounded`{.AgdaFunction}), as `bounded?`{.AgdaFunction} also finds;
   and Theorem 2.20 gives its (SD∨) from its lower boundedness
   (`N₅-joinSemidistributive′`{.AgdaFunction}), as the sweep of
   [Lattices.Examples.N5][] does.
+  **`L₇`**, the seven-element lattice `2³` with the coatom `{1, 2}` removed,
   that is, the subsets of `{1, 2, 3}` other than `{1, 2}` under inclusion,
   with `{1} ∨ {2} = {1, 2, 3}`.  It is the second lattice of FJN Figure 2.2
   (p. 45), which p. 35 names as a finite lower bounded lattice that is not
   upper bounded.  Its join irreducible elements are the three atoms
   (`L₇-irreducibles`{.AgdaFunction}), and the D relation among them has the
   steps `{3} D {1}` and `{3} D {2}` and no other
   (`L₇-atoms-D`{.AgdaFunction}; the witness of each step is the other atom,
   `{3} ≤ {1} ∨ {2}` while `{3} ≰ {2}`), so it has no D-cycle: it is lower
   bounded (`L₇-lowerBounded`{.AgdaFunction}), and so join semidistributive
   by Theorem 2.20 (`L₇-joinSemidistributive′`{.AgdaFunction}, which the
   sweep confirms).  It fails (SD∧) at `a = {3}`, `b = {1}`, `c = {2}`:
   `a ∧ b = a ∧ c = ∅` while `a ∧ (b ∨ c) = {3}`
   (`L₇-SD∧-failure`{.AgdaFunction}).  So by Day's theorem it is not bounded,
   that is, not upper bounded (`L₇-not-upperBounded`{.AgdaFunction}), as the
   decision finds; and indeed `{1} Dᵈ {2} Dᵈ {1}` is a Dᵈ-cycle, each step
   with the witness `{3}` (`L₇-dual-cycle`{.AgdaFunction}: `{1}` lies above
   `{2} ∧ {3} = ∅` and not above `{2, 3} ∧ {3} = {3}`, where `{2, 3}` is the
   one upper cover of `{2}`).  The converse of Theorem 2.56 reads the failure
   of (SD∧) as a join irreducible element without `κ`, and names `{3}`
   (`L₇-κ-missing`{.AgdaFunction}), whose `K({3}) = {∅, {1}, {2}}` has no
   largest element, as the decision confirms (`L₇-no-κ`{.AgdaFunction}).

The carrier of `L₇` is `Fin 7`, with `∅`, `{1}`, `{2}`, `{3}`, `{1, 3}`,
`{2, 3}`, `{1, 2, 3}` numbered `0` to `6`; the meet is intersection, and the
join is union except that `{1} ∨ {2}`, `{1} ∨ {2, 3}`, `{2} ∨ {1, 3}` and
`{1, 3} ∨ {2, 3}` are the top.

| `∧` | 0 | 1 | 2 | 3 | 4 | 5 | 6 |   | `∨` | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|-----|---|---|---|---|---|---|---|---|-----|---|---|---|---|---|---|---|
| 0   | 0 | 0 | 0 | 0 | 0 | 0 | 0 |   | 0   | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| 1   | 0 | 1 | 0 | 0 | 1 | 0 | 1 |   | 1   | 1 | 1 | 6 | 4 | 4 | 6 | 6 |
| 2   | 0 | 0 | 2 | 0 | 0 | 2 | 2 |   | 2   | 2 | 6 | 2 | 5 | 6 | 5 | 6 |
| 3   | 0 | 0 | 0 | 3 | 3 | 3 | 3 |   | 3   | 3 | 4 | 5 | 3 | 4 | 5 | 6 |
| 4   | 0 | 1 | 0 | 3 | 4 | 3 | 4 |   | 4   | 4 | 4 | 6 | 4 | 4 | 6 | 6 |
| 5   | 0 | 0 | 2 | 3 | 3 | 5 | 5 |   | 5   | 5 | 6 | 5 | 5 | 6 | 5 | 6 |
| 6   | 0 | 1 | 2 | 3 | 4 | 5 | 6 |   | 6   | 6 | 6 | 6 | 6 | 6 | 6 | 6 |

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Examples.Day where

-- Imports from the Agda Standard Library ---------------------------------------
open import Data.Fin.Base                          using ( Fin )
open import Data.Fin.Patterns                      using ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F ; 6F )
open import Data.Product                           using ( Σ-syntax ; _×_ ; _,_ ; proj₁ )
open import Data.Vec.Base                          using ( _∷_ ; [] )
open import Level                                  using ( 0ℓ )
open import Relation.Binary.Construct.Closure.Transitive
                                                   using ( [_] ; _∷_ )
open import Relation.Binary.PropositionalEquality  using ( _≡_ ; refl )
open import Relation.Nullary                       using ( ¬_ )
open import Relation.Nullary.Decidable             using ( from-yes ; from-no )

-- Imports from the Agda Universal Algebra Library ------------------------------
open import Classical.Structures.Lattice.Basic  using ( Lattice )
open import Overture.Cayley                     using ( Table ; ⟦_⟧ )
open import Setoid.Algebras.Finite              using ( FiniteAlgebra )

-- Imports from this library ----------------------------------------------------
open import Lattices.Bounded.Day               using ( bounded→meetSemidistributive
                                                     ; lowerBounded×SD∧→bounded )
open import Lattices.Bounded.Finite            using ( module JoinDependency ; module MeetDependency
                                                     ; UpperBounded ; Bounded ; bounded? )
open import Lattices.Bounded.Semidistributive  using ( table-lowerBounded→joinSemidistributive )
open import Lattices.Examples.N5               using ( N₅-laws ; N₅-meetSemidistributive )
                                               renaming ( _∧_ to _∧⁵_ ; _∨_ to _∨⁵_ )
open import Lattices.Nation.Kappa              using ( KappaExists ; kappaExists? ; SD∧-failure→no-κ )
open import Lattices.Semidistributive.Basic    using ( IsJoinSemidistributive ; IsMeetSemidistributive
                                                     ; IsSemidistributive ; isJoinSemidistributive?
                                                     ; isMeetSemidistributive? ; isSemidistributive? )
open import Lattices.Table.Basic               using ( LatticeTableLaws ; latticeTableLaws?
                                                     ; tableLattice ; tableLattice-FiniteAlgebra )
```
-->

#### `N₅`: bounded, by Day's theorem

```agda
-- The implicit tables are given at every theorem applied to a concrete lattice.
module ᴺ = JoinDependency {n = 4} {_∧⁵_} {_∨⁵_} N₅-laws

N₅-lowerBounded : ᴺ.LowerBounded
N₅-lowerBounded = from-yes ᴺ.lowerBounded?

-- Day's theorem, "if": lower bounded and meet semidistributive, so bounded.
N₅-bounded : Bounded N₅-laws
N₅-bounded =
  lowerBounded×SD∧→bounded {n = 4} {_∧⁵_} {_∨⁵_} N₅-laws N₅-lowerBounded N₅-meetSemidistributive

-- The decision agrees.
N₅-bounded′ : Bounded N₅-laws
N₅-bounded′ = from-yes (bounded? N₅-laws)

-- Theorem 2.20, in finite form: lower bounded, so join semidistributive.
N₅-joinSemidistributive′ : IsJoinSemidistributive (tableLattice _∧⁵_ _∨⁵_ N₅-laws)
N₅-joinSemidistributive′ =
  table-lowerBounded→joinSemidistributive {n = 4} {_∧⁵_} {_∨⁵_} N₅-laws N₅-lowerBounded
```

#### `L₇`: the tables and the lattice

```agda
infixl 7 _∧_ _∨_

∧-table ∨-table : Table 7
∧-table = (0F ∷ 0F ∷ 0F ∷ 0F ∷ 0F ∷ 0F ∷ 0F ∷ [])
        ∷ (0F ∷ 1F ∷ 0F ∷ 0F ∷ 1F ∷ 0F ∷ 1F ∷ [])
        ∷ (0F ∷ 0F ∷ 2F ∷ 0F ∷ 0F ∷ 2F ∷ 2F ∷ [])
        ∷ (0F ∷ 0F ∷ 0F ∷ 3F ∷ 3F ∷ 3F ∷ 3F ∷ [])
        ∷ (0F ∷ 1F ∷ 0F ∷ 3F ∷ 4F ∷ 3F ∷ 4F ∷ [])
        ∷ (0F ∷ 0F ∷ 2F ∷ 3F ∷ 3F ∷ 5F ∷ 5F ∷ [])
        ∷ (0F ∷ 1F ∷ 2F ∷ 3F ∷ 4F ∷ 5F ∷ 6F ∷ [])
        ∷ []
∨-table = (0F ∷ 1F ∷ 2F ∷ 3F ∷ 4F ∷ 5F ∷ 6F ∷ [])
        ∷ (1F ∷ 1F ∷ 6F ∷ 4F ∷ 4F ∷ 6F ∷ 6F ∷ [])
        ∷ (2F ∷ 6F ∷ 2F ∷ 5F ∷ 6F ∷ 5F ∷ 6F ∷ [])
        ∷ (3F ∷ 4F ∷ 5F ∷ 3F ∷ 4F ∷ 5F ∷ 6F ∷ [])
        ∷ (4F ∷ 4F ∷ 6F ∷ 4F ∷ 4F ∷ 6F ∷ 6F ∷ [])
        ∷ (5F ∷ 6F ∷ 5F ∷ 5F ∷ 6F ∷ 5F ∷ 6F ∷ [])
        ∷ (6F ∷ 6F ∷ 6F ∷ 6F ∷ 6F ∷ 6F ∷ 6F ∷ [])
        ∷ []

_∧_ _∨_ : Fin 7 → Fin 7 → Fin 7
_∧_ = ⟦ ∧-table ⟧
_∨_ = ⟦ ∨-table ⟧

L₇-laws : LatticeTableLaws _∧_ _∨_
L₇-laws = from-yes (latticeTableLaws? _∧_ _∨_)

L₇ : Lattice 0ℓ 0ℓ
L₇ = tableLattice _∧_ _∨_ L₇-laws

L₇-finite : FiniteAlgebra (proj₁ L₇)
L₇-finite = tableLattice-FiniteAlgebra _∧_ _∨_ L₇-laws

module ᴸ   = JoinDependency {n = 6} {_∧_} {_∨_} L₇-laws
module ᴸᵈ  = MeetDependency {n = 6} {_∧_} {_∨_} L₇-laws
```

#### `L₇`: lower bounded, join semidistributive, not meet semidistributive

The join irreducible elements are the atoms, the D relation among them has
two steps, there is no D-cycle, and the sweeps decide the two laws.

```agda
-- The join irreducible elements are the three atoms.
L₇-irreducibles :
    (ᴸ.HasOneLowerCover 1F × ᴸ.HasOneLowerCover 2F × ᴸ.HasOneLowerCover 3F)
  × (¬ ᴸ.HasOneLowerCover 0F × ¬ ᴸ.HasOneLowerCover 4F × ¬ ᴸ.HasOneLowerCover 5F × ¬ ᴸ.HasOneLowerCover 6F)
L₇-irreducibles =
    (from-yes (ᴸ.hasOneLowerCover? 1F) , from-yes (ᴸ.hasOneLowerCover? 2F) , from-yes (ᴸ.hasOneLowerCover? 3F))
  , (from-no (ᴸ.hasOneLowerCover? 0F) , from-no (ᴸ.hasOneLowerCover? 4F)
    , from-no (ᴸ.hasOneLowerCover? 5F) , from-no (ᴸ.hasOneLowerCover? 6F))

-- The D relation among the atoms: {3} D {1} and {3} D {2}, and no other pair.
L₇-atoms-D : (3F ᴸ.D 1F × 3F ᴸ.D 2F)
           × (¬ 1F ᴸ.D 2F × ¬ 1F ᴸ.D 3F × ¬ 2F ᴸ.D 1F × ¬ 2F ᴸ.D 3F)
L₇-atoms-D = (from-yes (3F ᴸ.D? 1F) , from-yes (3F ᴸ.D? 2F))
           , (from-no (1F ᴸ.D? 2F) , from-no (1F ᴸ.D? 3F) , from-no (2F ᴸ.D? 1F) , from-no (2F ᴸ.D? 3F))

-- The step {3} D {1}, with its witness {2}: {3} ≤ {1} ∨ {2} and {3} ≰ ∅ ∨ {2}.
L₇-3D1 : 3F ᴸ.D 1F
L₇-3D1 = (λ ()) , from-yes (ᴸ.hasOneLowerCover? 1F) , 2F , refl , λ ()

L₇-lowerBounded : ᴸ.LowerBounded
L₇-lowerBounded = from-yes ᴸ.lowerBounded?

L₇-joinSemidistributive : IsJoinSemidistributive L₇
L₇-joinSemidistributive = from-yes (isJoinSemidistributive? L₇ L₇-finite)

-- Theorem 2.20 in finite form gives the same.
L₇-joinSemidistributive′ : IsJoinSemidistributive L₇
L₇-joinSemidistributive′ = table-lowerBounded→joinSemidistributive {n = 6} {_∧_} {_∨_} L₇-laws L₇-lowerBounded

L₇-not-meetSemidistributive : ¬ IsMeetSemidistributive L₇
L₇-not-meetSemidistributive = from-no (isMeetSemidistributive? L₇ L₇-finite)

L₇-not-semidistributive : ¬ IsSemidistributive L₇
L₇-not-semidistributive = from-no (isSemidistributive? L₇ L₇-finite)

-- The failing instance of (SD∧): a = {3}, b = {1}, c = {2}, by evaluation.
L₇-SD∧-failure : (3F ∧ 1F ≡ 0F) × (3F ∧ 2F ≡ 0F) × (3F ∧ (1F ∨ 2F) ≡ 3F)
L₇-SD∧-failure = refl , refl , refl
```

#### `L₇`: not upper bounded, by Day's theorem and by its Dᵈ-cycle

```agda
-- Day's theorem, "only if", read backwards: not meet semidistributive, so not bounded.
L₇-not-bounded : ¬ Bounded L₇-laws
L₇-not-bounded bd =
  L₇-not-meetSemidistributive (bounded→meetSemidistributive {n = 6} {_∧_} {_∨_} L₇-laws bd)

-- With lower boundedness: not upper bounded.
L₇-not-upperBounded : ¬ UpperBounded L₇-laws
L₇-not-upperBounded ub = L₇-not-bounded (L₇-lowerBounded , ub)

-- The decision agrees.
L₇-not-bounded′ : ¬ Bounded L₇-laws
L₇-not-bounded′ = from-no (bounded? L₇-laws)

-- The Dᵈ-cycle {1} Dᵈ {2} Dᵈ {1}, each step with the witness {3}: {1} lies above
-- {2} ∧ {3} = ∅ and not above {2, 3} ∧ {3} = {3}, where {2, 3} is the one upper cover
-- of {2}; and symmetrically.
L₇-1Dᵈ2 : 1F ᴸᵈ.D 2F
L₇-1Dᵈ2 = (λ ()) , from-yes (ᴸᵈ.hasOneLowerCover? 2F) , 3F , refl , λ ()

L₇-2Dᵈ1 : 2F ᴸᵈ.D 1F
L₇-2Dᵈ1 = (λ ()) , from-yes (ᴸᵈ.hasOneLowerCover? 1F) , 3F , refl , λ ()

L₇-dual-cycle : ᴸᵈ.DCycle
L₇-dual-cycle = 1F , L₇-1Dᵈ2 ∷ [ L₇-2Dᵈ1 ]

-- A second witness that L₇ is not upper bounded.
L₇-not-upperBounded′ : ¬ UpperBounded L₇-laws
L₇-not-upperBounded′ ub = ub L₇-dual-cycle
```

#### `L₇`: the converse of Theorem 2.56 names `{3}`

```agda
-- K({3}) = {∅, {1}, {2}} has no largest element, decided.
L₇-no-κ : ¬ KappaExists {n = 6} {_∧_} {_∨_} L₇-laws 3F
L₇-no-κ = from-no (kappaExists? {n = 6} {_∧_} {_∨_} L₇-laws 3F)

-- The converse of Theorem 2.56, from the failing instance of (SD∧), names an element
-- without κ, and it is {3}.
L₇-κ-missing : Σ[ e ∈ Fin 7 ] ᴸ.HasOneLowerCover e × ¬ KappaExists {n = 6} {_∧_} {_∨_} L₇-laws e
L₇-κ-missing = SD∧-failure→no-κ {n = 6} {_∧_} {_∨_} L₇-laws 3F 1F 2F refl λ ()

L₇-κ-missing-at-3 : proj₁ L₇-κ-missing ≡ 3F
L₇-κ-missing-at-3 = refl
```

The module checks in about a second of its own.
