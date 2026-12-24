{-# OPTIONS --without-K --exact-split --safe #-}

-- Two spellings of one meet or join compared at the library's lattices given by
-- literal tables: tableLattice of Lattices.Table.Basic, at operations that look
-- an entry up in a table (⟦ t ⟧ of Overture.Cayley).  Each section holds the
-- following probes: meetₖ and joinₖ, a meet or a join of k elements written
-- through one opening of Lattice-Op (O₁) in the type of a hypothesis and given
-- where the same meet or join through another opening (O₂) is expected; and
-- transₖ, Lattice-Order's ≤-trans with its elements left implicit, its
-- hypotheses written through O₁ and its conclusion through O₂, where x, y and z
-- are single elements (trans₁) or meets of k elements.  probes/README.md gives
-- the times.

module Probes.Tables where

open import Data.Fin.Base                          using  ( Fin )
open import Level                                  using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality  using  ( _≡_ )
open import Relation.Unary                         using  ( Pred ; _∈_ )

open import Classical.Properties.Lattice        using  ( module Lattice-Order )
open import Classical.Structures.Lattice.Basic  using  ( module Lattice-Op )

open import Lattices.Examples.Central  using  ( 𝟐×𝟑 )
open import Lattices.Examples.Day      using  ( L₇ )
open import Lattices.Examples.M3       using  ( M₃ )
open import Lattices.Examples.N5       using  ( N₅ )

-- M₃, by its tables (Lattices.Examples.M3).
module M₃ (K : Pred (Fin 5) 0ℓ) where
  private C = Fin 5
  module O₁ = Lattice-Op M₃
  module O₂ = Lattice-Op M₃
  open Lattice-Order M₃ using ( ≤-trans )

  -- A meet of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₂ : (x₁ x₂ : C) → x₁ O₁.∧ x₂ ∈ K
    → x₁ O₂.∧ x₂ ∈ K
  meet₂ x₁ x₂ p = p

  -- A meet of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄ ∈ K
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄ ∈ K
  meet₄ x₁ x₂ x₃ x₄ p = p

  -- A meet of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆ ∈ K
    → ((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆ ∈ K
  meet₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A meet of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈ ∈ K
    → ((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈ ∈ K
  meet₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A meet of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀ ∈ K
    → ((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀ ∈ K
  meet₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A meet of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀) O₁.∧ x₁₁) O₁.∧ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀) O₂.∧ x₁₁) O₂.∧ x₁₂ ∈ K
  meet₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- A join of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₂ : (x₁ x₂ : C) → x₁ O₁.∨ x₂ ∈ K
    → x₁ O₂.∨ x₂ ∈ K
  join₂ x₁ x₂ p = p

  -- A join of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄ ∈ K
    → ((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄ ∈ K
  join₄ x₁ x₂ x₃ x₄ p = p

  -- A join of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆ ∈ K
    → ((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆ ∈ K
  join₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A join of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈ ∈ K
    → ((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈ ∈ K
  join₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A join of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀ ∈ K
    → ((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀ ∈ K
  join₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A join of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀) O₁.∨ x₁₁) O₁.∨ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀) O₂.∨ x₁₁) O₂.∨ x₁₂ ∈ K
  join₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- ≤-trans with its elements implicit, x, y and z single elements.
  trans₁ : (x y z : C)
    → x O₁.∧ y ≡ x
    → y O₁.∧ z ≡ y
    → x O₂.∧ z ≡ x
  trans₁ x y z p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 2 elements.
  trans₂ : (x₁ x₂ y₁ y₂ z₁ z₂ : C)
    → (x₁ O₁.∧ x₂) O₁.∧ (y₁ O₁.∧ y₂) ≡ x₁ O₁.∧ x₂
    → (y₁ O₁.∧ y₂) O₁.∧ (z₁ O₁.∧ z₂) ≡ y₁ O₁.∧ y₂
    → (x₁ O₂.∧ x₂) O₂.∧ (z₁ O₂.∧ z₂) ≡ x₁ O₂.∧ x₂
  trans₂ x₁ x₂ y₁ y₂ z₁ z₂ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 3 elements.
  trans₃ : (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : C)
    → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ ((y₁ O₁.∧ y₂) O₁.∧ y₃) ≡ (x₁ O₁.∧ x₂) O₁.∧ x₃
    → ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ ((z₁ O₁.∧ z₂) O₁.∧ z₃) ≡ (y₁ O₁.∧ y₂) O₁.∧ y₃
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ ((z₁ O₂.∧ z₂) O₂.∧ z₃) ≡ (x₁ O₂.∧ x₂) O₂.∧ x₃
  trans₃ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 4 elements.
  trans₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) ≡ ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄
    → (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) O₁.∧ (((z₁ O₁.∧ z₂) O₁.∧ z₃) O₁.∧ z₄) ≡ ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄
    → (((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ (((z₁ O₂.∧ z₂) O₂.∧ z₃) O₂.∧ z₄) ≡ ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄
  trans₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

  -- Left out: meet₁₄, a meet of 14 elements written as above, which takes
  -- seconds in a module of its own (probes/README.md).

-- N₅, by its tables (Lattices.Examples.N5).
module N₅ (K : Pred (Fin 5) 0ℓ) where
  private C = Fin 5
  module O₁ = Lattice-Op N₅
  module O₂ = Lattice-Op N₅
  open Lattice-Order N₅ using ( ≤-trans )

  -- A meet of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₂ : (x₁ x₂ : C) → x₁ O₁.∧ x₂ ∈ K
    → x₁ O₂.∧ x₂ ∈ K
  meet₂ x₁ x₂ p = p

  -- A meet of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄ ∈ K
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄ ∈ K
  meet₄ x₁ x₂ x₃ x₄ p = p

  -- A meet of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆ ∈ K
    → ((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆ ∈ K
  meet₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A meet of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈ ∈ K
    → ((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈ ∈ K
  meet₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A meet of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀ ∈ K
    → ((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀ ∈ K
  meet₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A meet of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀) O₁.∧ x₁₁) O₁.∧ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀) O₂.∧ x₁₁) O₂.∧ x₁₂ ∈ K
  meet₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- A join of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₂ : (x₁ x₂ : C) → x₁ O₁.∨ x₂ ∈ K
    → x₁ O₂.∨ x₂ ∈ K
  join₂ x₁ x₂ p = p

  -- A join of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄ ∈ K
    → ((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄ ∈ K
  join₄ x₁ x₂ x₃ x₄ p = p

  -- A join of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆ ∈ K
    → ((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆ ∈ K
  join₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A join of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈ ∈ K
    → ((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈ ∈ K
  join₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A join of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀ ∈ K
    → ((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀ ∈ K
  join₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A join of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀) O₁.∨ x₁₁) O₁.∨ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀) O₂.∨ x₁₁) O₂.∨ x₁₂ ∈ K
  join₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- ≤-trans with its elements implicit, x, y and z single elements.
  trans₁ : (x y z : C)
    → x O₁.∧ y ≡ x
    → y O₁.∧ z ≡ y
    → x O₂.∧ z ≡ x
  trans₁ x y z p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 2 elements.
  trans₂ : (x₁ x₂ y₁ y₂ z₁ z₂ : C)
    → (x₁ O₁.∧ x₂) O₁.∧ (y₁ O₁.∧ y₂) ≡ x₁ O₁.∧ x₂
    → (y₁ O₁.∧ y₂) O₁.∧ (z₁ O₁.∧ z₂) ≡ y₁ O₁.∧ y₂
    → (x₁ O₂.∧ x₂) O₂.∧ (z₁ O₂.∧ z₂) ≡ x₁ O₂.∧ x₂
  trans₂ x₁ x₂ y₁ y₂ z₁ z₂ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 3 elements.
  trans₃ : (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : C)
    → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ ((y₁ O₁.∧ y₂) O₁.∧ y₃) ≡ (x₁ O₁.∧ x₂) O₁.∧ x₃
    → ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ ((z₁ O₁.∧ z₂) O₁.∧ z₃) ≡ (y₁ O₁.∧ y₂) O₁.∧ y₃
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ ((z₁ O₂.∧ z₂) O₂.∧ z₃) ≡ (x₁ O₂.∧ x₂) O₂.∧ x₃
  trans₃ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 4 elements.
  trans₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) ≡ ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄
    → (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) O₁.∧ (((z₁ O₁.∧ z₂) O₁.∧ z₃) O₁.∧ z₄) ≡ ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄
    → (((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ (((z₁ O₂.∧ z₂) O₂.∧ z₃) O₂.∧ z₄) ≡ ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄
  trans₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

-- 2 × 3, by its tables (Lattices.Examples.Central).
module 𝟐×𝟑 (K : Pred (Fin 6) 0ℓ) where
  private C = Fin 6
  module O₁ = Lattice-Op 𝟐×𝟑
  module O₂ = Lattice-Op 𝟐×𝟑
  open Lattice-Order 𝟐×𝟑 using ( ≤-trans )

  -- A meet of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₂ : (x₁ x₂ : C) → x₁ O₁.∧ x₂ ∈ K
    → x₁ O₂.∧ x₂ ∈ K
  meet₂ x₁ x₂ p = p

  -- A meet of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄ ∈ K
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄ ∈ K
  meet₄ x₁ x₂ x₃ x₄ p = p

  -- A meet of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆ ∈ K
    → ((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆ ∈ K
  meet₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A meet of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈ ∈ K
    → ((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈ ∈ K
  meet₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A meet of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀ ∈ K
    → ((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀ ∈ K
  meet₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A meet of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀) O₁.∧ x₁₁) O₁.∧ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀) O₂.∧ x₁₁) O₂.∧ x₁₂ ∈ K
  meet₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- A join of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₂ : (x₁ x₂ : C) → x₁ O₁.∨ x₂ ∈ K
    → x₁ O₂.∨ x₂ ∈ K
  join₂ x₁ x₂ p = p

  -- A join of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄ ∈ K
    → ((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄ ∈ K
  join₄ x₁ x₂ x₃ x₄ p = p

  -- A join of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆ ∈ K
    → ((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆ ∈ K
  join₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A join of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈ ∈ K
    → ((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈ ∈ K
  join₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A join of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀ ∈ K
    → ((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀ ∈ K
  join₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A join of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀) O₁.∨ x₁₁) O₁.∨ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀) O₂.∨ x₁₁) O₂.∨ x₁₂ ∈ K
  join₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- ≤-trans with its elements implicit, x, y and z single elements.
  trans₁ : (x y z : C)
    → x O₁.∧ y ≡ x
    → y O₁.∧ z ≡ y
    → x O₂.∧ z ≡ x
  trans₁ x y z p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 2 elements.
  trans₂ : (x₁ x₂ y₁ y₂ z₁ z₂ : C)
    → (x₁ O₁.∧ x₂) O₁.∧ (y₁ O₁.∧ y₂) ≡ x₁ O₁.∧ x₂
    → (y₁ O₁.∧ y₂) O₁.∧ (z₁ O₁.∧ z₂) ≡ y₁ O₁.∧ y₂
    → (x₁ O₂.∧ x₂) O₂.∧ (z₁ O₂.∧ z₂) ≡ x₁ O₂.∧ x₂
  trans₂ x₁ x₂ y₁ y₂ z₁ z₂ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 3 elements.
  trans₃ : (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : C)
    → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ ((y₁ O₁.∧ y₂) O₁.∧ y₃) ≡ (x₁ O₁.∧ x₂) O₁.∧ x₃
    → ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ ((z₁ O₁.∧ z₂) O₁.∧ z₃) ≡ (y₁ O₁.∧ y₂) O₁.∧ y₃
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ ((z₁ O₂.∧ z₂) O₂.∧ z₃) ≡ (x₁ O₂.∧ x₂) O₂.∧ x₃
  trans₃ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 4 elements.
  trans₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) ≡ ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄
    → (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) O₁.∧ (((z₁ O₁.∧ z₂) O₁.∧ z₃) O₁.∧ z₄) ≡ ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄
    → (((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ (((z₁ O₂.∧ z₂) O₂.∧ z₃) O₂.∧ z₄) ≡ ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄
  trans₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

-- L₇, by its tables (Lattices.Examples.Day).
module L₇ (K : Pred (Fin 7) 0ℓ) where
  private C = Fin 7
  module O₁ = Lattice-Op L₇
  module O₂ = Lattice-Op L₇
  open Lattice-Order L₇ using ( ≤-trans )

  -- A meet of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₂ : (x₁ x₂ : C) → x₁ O₁.∧ x₂ ∈ K
    → x₁ O₂.∧ x₂ ∈ K
  meet₂ x₁ x₂ p = p

  -- A meet of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄ ∈ K
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄ ∈ K
  meet₄ x₁ x₂ x₃ x₄ p = p

  -- A meet of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆ ∈ K
    → ((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆ ∈ K
  meet₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A meet of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈ ∈ K
    → ((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈ ∈ K
  meet₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A meet of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀ ∈ K
    → ((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀ ∈ K
  meet₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A meet of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈) O₁.∧ x₉) O₁.∧ x₁₀) O₁.∧ x₁₁) O₁.∧ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈) O₂.∧ x₉) O₂.∧ x₁₀) O₂.∧ x₁₁) O₂.∧ x₁₂ ∈ K
  meet₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- A join of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₂ : (x₁ x₂ : C) → x₁ O₁.∨ x₂ ∈ K
    → x₁ O₂.∨ x₂ ∈ K
  join₂ x₁ x₂ p = p

  -- A join of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄ ∈ K
    → ((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄ ∈ K
  join₄ x₁ x₂ x₃ x₄ p = p

  -- A join of 6 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆ ∈ K
    → ((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆ ∈ K
  join₆ x₁ x₂ x₃ x₄ x₅ x₆ p = p

  -- A join of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈ ∈ K
    → ((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈ ∈ K
  join₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A join of 10 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀ ∈ K
    → ((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀ ∈ K
  join₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = p

  -- A join of 12 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈) O₁.∨ x₉) O₁.∨ x₁₀) O₁.∨ x₁₁) O₁.∨ x₁₂ ∈ K
    → ((((((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈) O₂.∨ x₉) O₂.∨ x₁₀) O₂.∨ x₁₁) O₂.∨ x₁₂ ∈ K
  join₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = p

  -- ≤-trans with its elements implicit, x, y and z single elements.
  trans₁ : (x y z : C)
    → x O₁.∧ y ≡ x
    → y O₁.∧ z ≡ y
    → x O₂.∧ z ≡ x
  trans₁ x y z p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 2 elements.
  trans₂ : (x₁ x₂ y₁ y₂ z₁ z₂ : C)
    → (x₁ O₁.∧ x₂) O₁.∧ (y₁ O₁.∧ y₂) ≡ x₁ O₁.∧ x₂
    → (y₁ O₁.∧ y₂) O₁.∧ (z₁ O₁.∧ z₂) ≡ y₁ O₁.∧ y₂
    → (x₁ O₂.∧ x₂) O₂.∧ (z₁ O₂.∧ z₂) ≡ x₁ O₂.∧ x₂
  trans₂ x₁ x₂ y₁ y₂ z₁ z₂ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 3 elements.
  trans₃ : (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : C)
    → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ ((y₁ O₁.∧ y₂) O₁.∧ y₃) ≡ (x₁ O₁.∧ x₂) O₁.∧ x₃
    → ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ ((z₁ O₁.∧ z₂) O₁.∧ z₃) ≡ (y₁ O₁.∧ y₂) O₁.∧ y₃
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ ((z₁ O₂.∧ z₂) O₂.∧ z₃) ≡ (x₁ O₂.∧ x₂) O₂.∧ x₃
  trans₃ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 4 elements.
  trans₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) ≡ ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄
    → (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) O₁.∧ (((z₁ O₁.∧ z₂) O₁.∧ z₃) O₁.∧ z₄) ≡ ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄
    → (((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ (((z₁ O₂.∧ z₂) O₂.∧ z₃) O₂.∧ z₄) ≡ ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄
  trans₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

  -- Left out: meet₁₄ and meet₁₆, a meet of 14 and of 16 elements written as
  -- above.  In a module of its own, meet₁₄ takes seconds, and meet₁₆
  -- exhausts a 4 GB heap (probes/README.md).
