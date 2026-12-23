{-# OPTIONS --without-K --exact-split --safe #-}

-- Two spellings of one meet or join compared at an arbitrary lattice, the
-- control for Probes.Tables and Probes.Cases.  Each section holds the following
-- probes: meetₖ and joinₖ, a meet or a join of k elements written through one
-- opening of Lattice-Op (O₁) in the type of a hypothesis and given where the
-- same meet or join through another opening (O₂) is expected; and transₖ,
-- Lattice-Order's ≤-trans with its elements left implicit, its hypotheses
-- written through O₁ and its conclusion through O₂, where x, y and z are single
-- elements (trans₁) or meets of k elements.  probes/README.md gives the times.

module Probes.Control where

open import Data.Product                    using  ( proj₁ )
open import Level                           using  ( 0ℓ )
open import Relation.Binary                 using  ( Setoid )
open import Relation.Unary                  using  ( Pred ; _∈_ )

open import Classical.Properties.Lattice        using  ( module Lattice-Order )
open import Classical.Structures.Lattice.Basic  using  ( Lattice
                                                       ; module Lattice-Op )
open import Setoid.Algebras.Basic               using  ( 𝔻[_] ; 𝕌[_] )

-- The control: an arbitrary lattice, a module parameter, where nothing
-- computes.
module Arbitrary (𝑳 : Lattice 0ℓ 0ℓ) (K : Pred 𝕌[ proj₁ 𝑳 ] 0ℓ) where
  private C = 𝕌[ proj₁ 𝑳 ]
  open Setoid 𝔻[ proj₁ 𝑳 ] using ( _≈_ )
  module O₁ = Lattice-Op 𝑳
  module O₂ = Lattice-Op 𝑳
  open Lattice-Order 𝑳 using ( ≤-trans )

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
    → x O₁.∧ y ≈ x
    → y O₁.∧ z ≈ y
    → x O₂.∧ z ≈ x
  trans₁ x y z p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 2 elements.
  trans₂ : (x₁ x₂ y₁ y₂ z₁ z₂ : C)
    → (x₁ O₁.∧ x₂) O₁.∧ (y₁ O₁.∧ y₂) ≈ x₁ O₁.∧ x₂
    → (y₁ O₁.∧ y₂) O₁.∧ (z₁ O₁.∧ z₂) ≈ y₁ O₁.∧ y₂
    → (x₁ O₂.∧ x₂) O₂.∧ (z₁ O₂.∧ z₂) ≈ x₁ O₂.∧ x₂
  trans₂ x₁ x₂ y₁ y₂ z₁ z₂ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 3 elements.
  trans₃ : (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : C)
    → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ ((y₁ O₁.∧ y₂) O₁.∧ y₃) ≈ (x₁ O₁.∧ x₂) O₁.∧ x₃
    → ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ ((z₁ O₁.∧ z₂) O₁.∧ z₃) ≈ (y₁ O₁.∧ y₂) O₁.∧ y₃
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ ((z₁ O₂.∧ z₂) O₂.∧ z₃) ≈ (x₁ O₂.∧ x₂) O₂.∧ x₃
  trans₃ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ p q = ≤-trans p q

  -- ≤-trans with its elements implicit, x, y and z meets of 4 elements.
  trans₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) ≈ ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄
    → (((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄) O₁.∧ (((z₁ O₁.∧ z₂) O₁.∧ z₃) O₁.∧ z₄) ≈ ((y₁ O₁.∧ y₂) O₁.∧ y₃) O₁.∧ y₄
    → (((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ (((z₁ O₂.∧ z₂) O₂.∧ z₃) O₂.∧ z₄) ≈ ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄
  trans₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q
