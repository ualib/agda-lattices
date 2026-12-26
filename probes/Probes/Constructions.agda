{-# OPTIONS --without-K --exact-split --safe #-}

-- Two spellings of one meet or join compared at the library's constructions
-- over a lattice, the product of Lattices.Product and the interval of
-- Lattices.Interval: each at lattices that are module parameters, where the
-- operations of those lattices do not compute, and each at a lattice of
-- Lattices.Examples.Central.  The probes are those of Probes.Control: meetₖ
-- and joinₖ, a meet or a join of k elements written through one opening of
-- Lattice-Op (O₁) in the type of a hypothesis and given where the same meet
-- or join through another opening (O₂) is expected; and, at the products,
-- transₖ, Lattice-Order's ≤-trans with its elements left implicit, its
-- hypotheses written through O₁ and its conclusion through O₂, where x, y and
-- z are single elements (trans₁) or meets of k elements.  At the interval of
-- a parameter, one₈ is a meet of 8 elements through O₁ on both sides.
-- probes/README.md gives the times.

module Probes.Constructions where

open import Data.Fin.Patterns               using  ( 0F ; 3F )
open import Data.Product                    using  ( proj₁ )
open import Level                           using  ( 0ℓ )
open import Relation.Binary                 using  ( Setoid )
open import Relation.Unary                  using  ( Pred ; _∈_ )

open import Classical.Properties.Lattice        using  ( module Lattice-Order )
open import Classical.Structures.Lattice.Basic  using  ( Lattice
                                                       ; module Lattice-Op )
open import Setoid.Algebras.Basic               using  ( 𝔻[_] ; 𝕌[_] )

open import Lattices.Examples.Central  using  ( 𝟐 ; 𝟑 ; 𝟐×𝟑 )
open import Lattices.Interval          using  ( _[_,_] )
open import Lattices.Product           using  ( _×ˡ_ )

-- The product of two lattices that are module parameters: its meet and its
-- join reduce to pairs, of meets and joins that do not compute.
module Product (𝑳₁ 𝑳₂ : Lattice 0ℓ 0ℓ) (K : Pred 𝕌[ proj₁ (𝑳₁ ×ˡ 𝑳₂) ] 0ℓ) where
  private
    𝑨 = 𝑳₁ ×ˡ 𝑳₂
    C = 𝕌[ proj₁ 𝑨 ]
  open Setoid 𝔻[ proj₁ 𝑨 ] using ( _≈_ )
  module O₁ = Lattice-Op 𝑨
  module O₂ = Lattice-Op 𝑨
  open Lattice-Order 𝑨 using ( ≤-trans )

  -- A meet of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈ ∈ K
    → ((((((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄) O₂.∧ x₅) O₂.∧ x₆) O₂.∧ x₇) O₂.∧ x₈ ∈ K
  meet₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- A join of 8 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄) O₁.∨ x₅) O₁.∨ x₆) O₁.∨ x₇) O₁.∨ x₈ ∈ K
    → ((((((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄) O₂.∨ x₅) O₂.∨ x₆) O₂.∨ x₇) O₂.∨ x₈ ∈ K
  join₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- ≤-trans with its elements implicit, x, y and z single elements.
  trans₁ : (x y z : C)
    → x O₁.∧ y ≈ x
    → y O₁.∧ z ≈ y
    → x O₂.∧ z ≈ x
  trans₁ x y z p q = ≤-trans p q

-- 𝟐 ×ˡ 𝟑, the product of the chains 𝟐 and 𝟑, each given by its tables
-- (Lattices.Examples.Central).
module 𝟐×ˡ𝟑 (K : Pred 𝕌[ proj₁ (𝟐 ×ˡ 𝟑) ] 0ℓ) where
  private
    𝑨 = 𝟐 ×ˡ 𝟑
    C = 𝕌[ proj₁ 𝑨 ]
  open Setoid 𝔻[ proj₁ 𝑨 ] using ( _≈_ )
  module O₁ = Lattice-Op 𝑨
  module O₂ = Lattice-Op 𝑨
  open Lattice-Order 𝑨 using ( ≤-trans )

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

  -- Left out: meet₈ and join₈, written as above; in a module of its own a
  -- meet of 8 elements takes seconds and nearly all of a 4 GB heap
  -- (probes/README.md).

-- The interval from lo to hi of a lattice that is a module parameter.  A
-- member is an element with the two proofs that it lies between lo and hi,
-- so a meet or a join of members carries proofs built from those of its
-- arguments.
module Interval (𝑳 : Lattice 0ℓ 0ℓ) (lo hi : 𝕌[ proj₁ 𝑳 ])
  (K : Pred 𝕌[ proj₁ (𝑳 [ lo , hi ]) ] 0ℓ) where
  private
    𝑨 = 𝑳 [ lo , hi ]
    C = 𝕌[ proj₁ 𝑨 ]
  open Setoid 𝔻[ proj₁ 𝑨 ] using ( _≈_ )
  module O₁ = Lattice-Op 𝑨
  module O₂ = Lattice-Op 𝑨

  -- A meet of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₂ : (x₁ x₂ : C) → x₁ O₁.∧ x₂ ∈ K
    → x₁ O₂.∧ x₂ ∈ K
  meet₂ x₁ x₂ p = p

  -- A meet of 3 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₃ : (x₁ x₂ x₃ : C) → (x₁ O₁.∧ x₂) O₁.∧ x₃ ∈ K
    → (x₁ O₂.∧ x₂) O₂.∧ x₃ ∈ K
  meet₃ x₁ x₂ x₃ p = p

  -- A meet of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄ ∈ K
    → ((x₁ O₂.∧ x₂) O₂.∧ x₃) O₂.∧ x₄ ∈ K
  meet₄ x₁ x₂ x₃ x₄ p = p

  -- A join of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₂ : (x₁ x₂ : C) → x₁ O₁.∨ x₂ ∈ K
    → x₁ O₂.∨ x₂ ∈ K
  join₂ x₁ x₂ p = p

  -- A join of 3 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₃ : (x₁ x₂ x₃ : C) → (x₁ O₁.∨ x₂) O₁.∨ x₃ ∈ K
    → (x₁ O₂.∨ x₂) O₂.∨ x₃ ∈ K
  join₃ x₁ x₂ x₃ p = p

  -- A join of 4 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O₁.∨ x₂) O₁.∨ x₃) O₁.∨ x₄ ∈ K
    → ((x₁ O₂.∨ x₂) O₂.∨ x₃) O₂.∨ x₄ ∈ K
  join₄ x₁ x₂ x₃ x₄ p = p

  -- A meet of 8 elements through O₁ in the hypothesis and in the conclusion.
  one₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈ ∈ K
    → ((((((x₁ O₁.∧ x₂) O₁.∧ x₃) O₁.∧ x₄) O₁.∧ x₅) O₁.∧ x₆) O₁.∧ x₇) O₁.∧ x₈ ∈ K
  one₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = p

  -- Left out: meet₆ and meet₈, written as above, each of which takes seconds
  -- in a module of its own; and ≤-trans with its elements implicit, which
  -- does not check here at single elements, since the interval's equality is
  -- that of 𝑳 on the first components and so names no element outright
  -- (probes/README.md).

-- 𝟐×𝟑 [ 0F , 3F ], an interval of the lattice 2 × 3 given by its tables
-- (Lattices.Examples.Central).
module 𝟐×𝟑-interval (K : Pred 𝕌[ proj₁ (𝟐×𝟑 [ 0F , 3F ]) ] 0ℓ) where
  private
    𝑨 = 𝟐×𝟑 [ 0F , 3F ]
    C = 𝕌[ proj₁ 𝑨 ]
  open Setoid 𝔻[ proj₁ 𝑨 ] using ( _≈_ )
  module O₁ = Lattice-Op 𝑨
  module O₂ = Lattice-Op 𝑨

  -- A meet of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  meet₂ : (x₁ x₂ : C) → x₁ O₁.∧ x₂ ∈ K
    → x₁ O₂.∧ x₂ ∈ K
  meet₂ x₁ x₂ p = p

  -- A join of 2 elements: O₁ in the hypothesis, O₂ in the conclusion.
  join₂ : (x₁ x₂ : C) → x₁ O₁.∨ x₂ ∈ K
    → x₁ O₂.∨ x₂ ∈ K
  join₂ x₁ x₂ p = p

  -- Left out: meet₃, a meet of 3 elements written as above, which exhausts a
  -- 4 GB heap in a module of its own (probes/README.md).
