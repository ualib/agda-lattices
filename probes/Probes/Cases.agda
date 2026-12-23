{-# OPTIONS --without-K --exact-split --safe #-}

-- Two spellings of one meet or join compared at the lattices M n of
-- Lattices.Examples.Mn, built by tableLattice of Lattices.Table.Basic from a
-- meet and a join defined by cases on decisions of _≟_ about their arguments,
-- not by a literal table: n changes the carrier and not the term, and M 3 is M₃
-- of Probes.Tables in another encoding.  Each section holds the following
-- probes: meetₖ and joinₖ, a meet or a join of k elements written through one
-- opening of Lattice-Op (O₁) in the type of a hypothesis and given where the
-- same meet or join through another opening (O₂) is expected; and transₖ,
-- Lattice-Order's ≤-trans with its elements left implicit, its hypotheses
-- written through O₁ and its conclusion through O₂, where x, y and z are single
-- elements (trans₁) or meets of k elements.  probes/README.md gives the times.

module Probes.Cases where

open import Data.Fin.Base                          using  ( Fin )
open import Level                                  using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality  using  ( _≡_ )
open import Relation.Unary                         using  ( Pred ; _∈_ )

open import Classical.Properties.Lattice        using  ( module Lattice-Order )
open import Classical.Structures.Lattice.Basic  using  ( module Lattice-Op )

open import Lattices.Examples.Mn  using  ( M )

-- M 3, on Fin 5, the lattice M₃ by cases (Lattices.Examples.Mn).
module M-3 (K : Pred (Fin 5) 0ℓ) where
  private C = Fin 5
  module O₁ = Lattice-Op (M 3)
  module O₂ = Lattice-Op (M 3)
  open Lattice-Order (M 3) using ( ≤-trans )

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

  -- A meet of 7 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₇ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C) → (((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇ ∈ K
    → (((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇ ∈ K
  meet₇ x₁ x₂ x₃ x₄ x₅ x₆ x₇ p = p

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

  -- A join of 7 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₇ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C) → (((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇ ∈ K
    → (((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇ ∈ K
  join₇ x₁ x₂ x₃ x₄ x₅ x₆ x₇ p = p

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

  -- Left out: meet₈ and join₈, a meet and a join of 8 elements written as
  -- above.  Each in a module of its own, one run each, meet₈ exhausted a
  -- 4 GB heap after 31 s and join₈ after 28 s (probes/README.md).

-- M 30, on Fin 32 (Lattices.Examples.Mn).
module M-30 (K : Pred (Fin 32) 0ℓ) where
  private C = Fin 32
  module O₁ = Lattice-Op (M 30)
  module O₂ = Lattice-Op (M 30)
  open Lattice-Order (M 30) using ( ≤-trans )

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

  -- A meet of 7 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₇ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C) → (((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇ ∈ K
    → (((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇ ∈ K
  meet₇ x₁ x₂ x₃ x₄ x₅ x₆ x₇ p = p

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

  -- A join of 7 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₇ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C) → (((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇ ∈ K
    → (((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇ ∈ K
  join₇ x₁ x₂ x₃ x₄ x₅ x₆ x₇ p = p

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

  -- Left out: meet₈ and join₈, a meet and a join of 8 elements written as
  -- above.  Each in a module of its own, one run each, each exhausted a 4 GB
  -- heap after 28 s (probes/README.md).
