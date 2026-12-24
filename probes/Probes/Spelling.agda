{-# OPTIONS --without-K --exact-split --safe #-}

-- How a statement at a concrete lattice is spelled, and what each spelling
-- costs where the statement meets a lemma: the measurements behind the rules of
-- CONTRIBUTING.md, "Comparisons at a concrete lattice".  A name opened at a
-- lattice (O.∧, of module O = Lattice-Op 𝑳) is a copy of Lattice-Op's own,
-- which Agda keeps in a type and replaces by its original in a term, so the two
-- never match syntactically.  Lattice-Op's own name (meet 𝑳, below) and a
-- definition of the module (_⊓_) are not copies.  The sections are at M 3, at
-- L₇, at the product 𝟐 ×ˡ 𝟑 and at an interval of a lattice that is a module
-- parameter.  Each holds a lemma about one element, applied at a meet of k
-- elements written through O (copyₖ, and inferₖ with the element left to Agda),
-- with _⊓_ (ownₖ) and with meet 𝑳 (fullₖ); and Lattice-Order's ≤-trans at meets
-- of k elements, with the order written out as an equation and the meets
-- through O (trans-copyₖ), with _≤_ and _⊓_ and its elements implicit
-- (trans-implicitₖ) or given (trans-givenₖ), with the order written out as an
-- equation of _⊓_ and its elements given (trans-handₖ), and with _≤_ and meet 𝑳
-- and its elements given (trans-fullₖ); and, at M 3 and at L₇, two lemmas that
-- check only with an element given (lower, closed).  probes/README.md gives the
-- times.

module Probes.Spelling where

open import Data.Fin.Base                          using  ( Fin )
open import Data.Fin.Patterns                      using  ( 1F ; 4F )
open import Data.Product                           using  ( proj₁ )
open import Level                                  using  ( 0ℓ )
open import Relation.Binary                        using  ( Setoid )
open import Relation.Binary.PropositionalEquality  using  ( _≡_ )
open import Relation.Unary                         using  ( Pred ; _∈_ )

open import Classical.Properties.Lattice        using  ( module Lattice-Order )
open import Classical.Structures.Lattice.Basic  using  ( Lattice
                                                       ; module Lattice-Op )
open import Setoid.Algebras.Basic               using  ( 𝔻[_] ; 𝕌[_] )

open import Lattices.Examples.Central  using  ( 𝟐 ; 𝟑 )
open import Lattices.Examples.Day      using  ( L₇ )
open import Lattices.Examples.Mn       using  ( M )
open import Lattices.Interval          using  ( _[_,_] )
open import Lattices.Product           using  ( _×ˡ_ )

-- Lattice-Op's own meet, opened without an argument: meet 𝑳 x y.
open Lattice-Op using () renaming ( _∧_ to meet )

-- M 3, on Fin 5, whose meet is defined by cases (Lattices.Examples.Mn).
module M-3 (K : Pred (Fin 5) 0ℓ) where
  private C = Fin 5
  module O = Lattice-Op (M 3)
  open Lattice-Order (M 3) using ( _≤_ ; ≤-trans ; ∧-lowerˡ )
  private
    -- The meet of the lattice as one definition, which is not a copy.
    infixl 7 _⊓_
    _⊓_ : C → C → C
    _⊓_ = meet (M 3)

  -- A lemma about one element.
  lemma : (x : C) → x ∈ K → x ∈ K
  lemma x p = p

  -- The lemma at a meet of 4 elements, written out through O in the
  -- statement and in the term.
  copy₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄ ∈ K
    → ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄ ∈ K
  copy₄ x₁ x₂ x₃ x₄ p = lemma (((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) p

  -- The lemma at a meet of 6 elements, written out through O in the
  -- statement and in the term.
  copy₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆ ∈ K
    → ((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆ ∈ K
  copy₆ x₁ x₂ x₃ x₄ x₅ x₆ p = lemma (((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) p

  -- The lemma at a meet of 8 elements through O, the element left to Agda.
  infer₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
    → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
  infer₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma _ p

  -- The lemma at a meet of 8 elements, written out with _⊓_ in the statement
  -- and in the term.
  own₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈ ∈ K
    → ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈ ∈ K
  own₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) p

  -- The lemma at a meet of 8 elements, written out with Lattice-Op's own
  -- name in the statement and in the term.
  full₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈ ∈ K
    → meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈ ∈ K
  full₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) p

  -- ≤-trans at meets of 4 elements, its elements implicit, the order written
  -- out as an equation and the meets through O.
  trans-copy₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ (((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄) ≡ ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄
    → (((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄) O.∧ (((z₁ O.∧ z₂) O.∧ z₃) O.∧ z₄) ≡ ((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄
    → (((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ (((z₁ O.∧ z₂) O.∧ z₃) O.∧ z₄) ≡ ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄
  trans-copy₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

  -- ≤-trans at meets of 4 elements, its elements implicit, the order by _≤_
  -- and the meets by _⊓_.
  trans-implicit₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ≤ (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄)
    → (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ≤ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄)
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ≤ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄)
  trans-implicit₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

  -- ≤-trans at meets of 4 elements, its elements given, the order written out
  -- as an equation of _⊓_.
  trans-hand₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ≡ ((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄
    → (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ≡ ((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ≡ ((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄
  trans-hand₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q =
    ≤-trans {(((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄)} {(((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄)} {(((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄)} p q

  -- ≤-trans at meets of 8 elements, its elements given, the order by _≤_
  -- and the meets by _⊓_.
  trans-given₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)
    → (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
  trans-given₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q =
    ≤-trans {(((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈)} {(((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)} {(((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)} p q

  -- ≤-trans at meets of 8 elements, its elements given, the order by _≤_
  -- and the meets by Lattice-Op's own name.
  trans-full₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) ≤ (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈)
    → (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈) ≤ (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)
    → (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) ≤ (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)
  trans-full₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q =
    ≤-trans {(meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈)} {(meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈)} {(meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) (meet (M 3) z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)} p q

  -- ∧-lowerˡ, whose two elements occur in its type only under a meet, with
  -- them given.  With them implicit it does not check (UnsolvedConstraints):
  -- Agda cannot read an element off a meet that computes.
  lower : (x y : C) → (x ⊓ y) ≤ x
  lower x y = ∧-lowerˡ {x} {y}

  -- ≤-trans at closed elements, with its third element given.  Without it,
  -- this does not check either (UnsolvedConstraints): x and y stand outright
  -- in the hypotheses' types, and z only under a meet, which at closed
  -- elements computes.
  closed : 1F ≤ 4F → 4F ≤ 4F → 1F ≤ 4F
  closed p q = ≤-trans {z = 4F} p q

-- L₇, by its tables (Lattices.Examples.Day).
module L₇ (K : Pred (Fin 7) 0ℓ) where
  private C = Fin 7
  module O = Lattice-Op L₇
  open Lattice-Order L₇ using ( _≤_ ; ≤-trans ; ∧-lowerˡ )
  private
    -- The meet of the lattice as one definition, which is not a copy.
    infixl 7 _⊓_
    _⊓_ : C → C → C
    _⊓_ = meet L₇

  -- A lemma about one element.
  lemma : (x : C) → x ∈ K → x ∈ K
  lemma x p = p

  -- The lemma at a meet of 8 elements, written out through O in the
  -- statement and in the term.
  copy₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
    → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
  copy₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma (((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) p

  -- The lemma at a meet of 10 elements, written out through O in the
  -- statement and in the term.
  copy₁₀ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C) → ((((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) O.∧ x₉) O.∧ x₁₀ ∈ K
    → ((((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) O.∧ x₉) O.∧ x₁₀ ∈ K
  copy₁₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p = lemma (((((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) O.∧ x₉) O.∧ x₁₀) p

  -- The lemma at a meet of 12 elements through O, the element left to Agda.
  infer₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) O.∧ x₉) O.∧ x₁₀) O.∧ x₁₁) O.∧ x₁₂ ∈ K
    → ((((((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) O.∧ x₉) O.∧ x₁₀) O.∧ x₁₁) O.∧ x₁₂ ∈ K
  infer₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = lemma _ p

  -- The lemma at a meet of 12 elements, written out with _⊓_ in the statement
  -- and in the term.
  own₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → ((((((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ x₉) ⊓ x₁₀) ⊓ x₁₁) ⊓ x₁₂ ∈ K
    → ((((((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ x₉) ⊓ x₁₀) ⊓ x₁₁) ⊓ x₁₂ ∈ K
  own₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = lemma (((((((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ x₉) ⊓ x₁₀) ⊓ x₁₁) ⊓ x₁₂) p

  -- The lemma at a meet of 12 elements, written out with Lattice-Op's own
  -- name in the statement and in the term.
  full₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : C) → meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) x₉) x₁₀) x₁₁) x₁₂ ∈ K
    → meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) x₉) x₁₀) x₁₁) x₁₂ ∈ K
  full₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ p = lemma (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) x₉) x₁₀) x₁₁) x₁₂) p

  -- ≤-trans at meets of 8 elements, its elements implicit, the order written
  -- out as an equation and the meets through O.
  trans-copy₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) O.∧ (((((((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄) O.∧ y₅) O.∧ y₆) O.∧ y₇) O.∧ y₈) ≡ ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈
    → (((((((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄) O.∧ y₅) O.∧ y₆) O.∧ y₇) O.∧ y₈) O.∧ (((((((z₁ O.∧ z₂) O.∧ z₃) O.∧ z₄) O.∧ z₅) O.∧ z₆) O.∧ z₇) O.∧ z₈) ≡ ((((((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄) O.∧ y₅) O.∧ y₆) O.∧ y₇) O.∧ y₈
    → (((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈) O.∧ (((((((z₁ O.∧ z₂) O.∧ z₃) O.∧ z₄) O.∧ z₅) O.∧ z₆) O.∧ z₇) O.∧ z₈) ≡ ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈
  trans-copy₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q = ≤-trans p q

  -- ≤-trans at meets of 8 elements, its elements implicit, the order by _≤_
  -- and the meets by _⊓_.
  trans-implicit₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)
    → (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
  trans-implicit₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q = ≤-trans p q

  -- ≤-trans at meets of 8 elements, its elements given, the order written out
  -- as an equation of _⊓_.
  trans-hand₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ≡ ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈
    → (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ⊓ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈) ≡ ((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈) ≡ ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈
  trans-hand₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q =
    ≤-trans {(((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈)} {(((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)} {(((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)} p q

  -- ≤-trans at meets of 12 elements, its elements given, the order by _≤_
  -- and the meets by _⊓_.
  trans-given₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₁₀ y₁₁ y₁₂ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ : C)
    → (((((((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ x₉) ⊓ x₁₀) ⊓ x₁₁) ⊓ x₁₂) ≤ (((((((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ⊓ y₉) ⊓ y₁₀) ⊓ y₁₁) ⊓ y₁₂)
    → (((((((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ⊓ y₉) ⊓ y₁₀) ⊓ y₁₁) ⊓ y₁₂) ≤ (((((((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈) ⊓ z₉) ⊓ z₁₀) ⊓ z₁₁) ⊓ z₁₂)
    → (((((((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ x₉) ⊓ x₁₀) ⊓ x₁₁) ⊓ x₁₂) ≤ (((((((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈) ⊓ z₉) ⊓ z₁₀) ⊓ z₁₁) ⊓ z₁₂)
  trans-given₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₁₀ y₁₁ y₁₂ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ p q =
    ≤-trans {(((((((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ⊓ x₉) ⊓ x₁₀) ⊓ x₁₁) ⊓ x₁₂)} {(((((((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ⊓ y₉) ⊓ y₁₀) ⊓ y₁₁) ⊓ y₁₂)} {(((((((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈) ⊓ z₉) ⊓ z₁₀) ⊓ z₁₁) ⊓ z₁₂)} p q

  -- ≤-trans at meets of 12 elements, its elements given, the order by _≤_
  -- and the meets by Lattice-Op's own name.
  trans-full₁₂ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₁₀ y₁₁ y₁₂ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ : C)
    → (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) x₉) x₁₀) x₁₁) x₁₂) ≤ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈) y₉) y₁₀) y₁₁) y₁₂)
    → (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈) y₉) y₁₀) y₁₁) y₁₂) ≤ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈) z₉) z₁₀) z₁₁) z₁₂)
    → (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) x₉) x₁₀) x₁₁) x₁₂) ≤ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈) z₉) z₁₀) z₁₁) z₁₂)
  trans-full₁₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₁₀ y₁₁ y₁₂ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ p q =
    ≤-trans {(meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) x₉) x₁₀) x₁₁) x₁₂)} {(meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈) y₉) y₁₀) y₁₁) y₁₂)} {(meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ (meet L₇ z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈) z₉) z₁₀) z₁₁) z₁₂)} p q

  -- ∧-lowerˡ, whose two elements occur in its type only under a meet, with
  -- them given.  With them implicit it does not check (UnsolvedConstraints):
  -- Agda cannot read an element off a meet that computes.
  lower : (x y : C) → (x ⊓ y) ≤ x
  lower x y = ∧-lowerˡ {x} {y}

  -- ≤-trans at closed elements, with its third element given.  Without it,
  -- this does not check either (UnsolvedConstraints): x and y stand outright
  -- in the hypotheses' types, and z only under a meet, which at closed
  -- elements computes.
  closed : 1F ≤ 4F → 4F ≤ 4F → 1F ≤ 4F
  closed p q = ≤-trans {z = 4F} p q

-- 𝟐 ×ˡ 𝟑, the product of the chains 𝟐 and 𝟑 (Lattices.Examples.Central).
module 𝟐×ˡ𝟑 (K : Pred 𝕌[ proj₁ (𝟐 ×ˡ 𝟑) ] 0ℓ) where
  private
    𝑨 = 𝟐 ×ˡ 𝟑
    C = 𝕌[ proj₁ 𝑨 ]
  open Setoid 𝔻[ proj₁ 𝑨 ] using ( _≈_ )
  module O = Lattice-Op 𝑨
  open Lattice-Order 𝑨 using ( _≤_ ; ≤-trans )
  private
    -- The meet of the lattice as one definition, which is not a copy.
    infixl 7 _⊓_
    _⊓_ : C → C → C
    _⊓_ = meet 𝑨

  -- A lemma about one element.
  lemma : (x : C) → x ∈ K → x ∈ K
  lemma x p = p

  -- The lemma at a meet of 4 elements, written out through O in the
  -- statement and in the term.
  copy₄ : (x₁ x₂ x₃ x₄ : C) → ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄ ∈ K
    → ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄ ∈ K
  copy₄ x₁ x₂ x₃ x₄ p = lemma (((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) p

  -- The lemma at a meet of 6 elements, written out through O in the
  -- statement and in the term.
  copy₆ : (x₁ x₂ x₃ x₄ x₅ x₆ : C) → ((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆ ∈ K
    → ((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆ ∈ K
  copy₆ x₁ x₂ x₃ x₄ x₅ x₆ p = lemma (((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) p

  -- The lemma at a meet of 8 elements through O, the element left to Agda.
  infer₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
    → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
  infer₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma _ p

  -- The lemma at a meet of 8 elements, written out with _⊓_ in the statement
  -- and in the term.
  own₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈ ∈ K
    → ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈ ∈ K
  own₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) p

  -- The lemma at a meet of 8 elements, written out with Lattice-Op's own
  -- name in the statement and in the term.
  full₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈ ∈ K
    → meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈ ∈ K
  full₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) p

  -- ≤-trans at meets of 4 elements, its elements implicit, the order written
  -- out as an equation and the meets through O.
  trans-copy₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ (((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄) ≈ ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄
    → (((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄) O.∧ (((z₁ O.∧ z₂) O.∧ z₃) O.∧ z₄) ≈ ((y₁ O.∧ y₂) O.∧ y₃) O.∧ y₄
    → (((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ (((z₁ O.∧ z₂) O.∧ z₃) O.∧ z₄) ≈ ((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄
  trans-copy₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

  -- ≤-trans at meets of 4 elements, its elements implicit, the order by _≤_
  -- and the meets by _⊓_.
  trans-implicit₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ≤ (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄)
    → (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ≤ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄)
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ≤ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄)
  trans-implicit₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q = ≤-trans p q

  -- ≤-trans at meets of 4 elements, its elements given, the order written out
  -- as an equation of _⊓_.
  trans-hand₄ : (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : C)
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ≈ ((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄
    → (((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ≈ ((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄
    → (((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ (((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ≈ ((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄
  trans-hand₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ p q =
    ≤-trans {(((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄)} {(((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄)} {(((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄)} p q

  -- ≤-trans at meets of 8 elements, its elements given, the order by _≤_
  -- and the meets by _⊓_.
  trans-given₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)
    → (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
  trans-given₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q =
    ≤-trans {(((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈)} {(((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)} {(((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)} p q

  -- ≤-trans at meets of 8 elements, its elements given, the order by _≤_
  -- and the meets by Lattice-Op's own name.
  trans-full₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) ≤ (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈)
    → (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈) ≤ (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)
    → (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) ≤ (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)
  trans-full₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q =
    ≤-trans {(meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈)} {(meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈)} {(meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)} p q

-- The interval from lo to hi of a lattice that is a module parameter.
module Interval (𝑳 : Lattice 0ℓ 0ℓ) (lo hi : 𝕌[ proj₁ 𝑳 ])
  (K : Pred 𝕌[ proj₁ (𝑳 [ lo , hi ]) ] 0ℓ) where
  private
    𝑨 = 𝑳 [ lo , hi ]
    C = 𝕌[ proj₁ 𝑨 ]
  open Setoid 𝔻[ proj₁ 𝑨 ] using ( _≈_ )
  module O = Lattice-Op 𝑨
  open Lattice-Order 𝑨 using ( _≤_ ; ≤-trans )
  private
    -- The meet of the lattice as one definition, which is not a copy.
    infixl 7 _⊓_
    _⊓_ : C → C → C
    _⊓_ = meet 𝑨

  -- A lemma about one element.
  lemma : (x : C) → x ∈ K → x ∈ K
  lemma x p = p

  -- The lemma at a meet of 3 elements, written out through O in the
  -- statement and in the term.
  copy₃ : (x₁ x₂ x₃ : C) → (x₁ O.∧ x₂) O.∧ x₃ ∈ K
    → (x₁ O.∧ x₂) O.∧ x₃ ∈ K
  copy₃ x₁ x₂ x₃ p = lemma ((x₁ O.∧ x₂) O.∧ x₃) p

  -- The lemma at a meet of 8 elements through O, the element left to Agda.
  infer₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
    → ((((((x₁ O.∧ x₂) O.∧ x₃) O.∧ x₄) O.∧ x₅) O.∧ x₆) O.∧ x₇) O.∧ x₈ ∈ K
  infer₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma _ p

  -- The lemma at a meet of 8 elements, written out with _⊓_ in the statement
  -- and in the term.
  own₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈ ∈ K
    → ((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈ ∈ K
  own₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) p

  -- The lemma at a meet of 8 elements, written out with Lattice-Op's own
  -- name in the statement and in the term.
  full₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C) → meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈ ∈ K
    → meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈ ∈ K
  full₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ p = lemma (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) p

  -- ≤-trans at meets of 3 elements, its elements given, the order written out
  -- as an equation of _⊓_.
  trans-hand₃ : (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : C)
    → ((x₁ ⊓ x₂) ⊓ x₃) ⊓ ((y₁ ⊓ y₂) ⊓ y₃) ≈ (x₁ ⊓ x₂) ⊓ x₃
    → ((y₁ ⊓ y₂) ⊓ y₃) ⊓ ((z₁ ⊓ z₂) ⊓ z₃) ≈ (y₁ ⊓ y₂) ⊓ y₃
    → ((x₁ ⊓ x₂) ⊓ x₃) ⊓ ((z₁ ⊓ z₂) ⊓ z₃) ≈ (x₁ ⊓ x₂) ⊓ x₃
  trans-hand₃ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ p q =
    ≤-trans {((x₁ ⊓ x₂) ⊓ x₃)} {((y₁ ⊓ y₂) ⊓ y₃)} {((z₁ ⊓ z₂) ⊓ z₃)} p q

  -- ≤-trans at meets of 8 elements, its elements given, the order by _≤_
  -- and the meets by _⊓_.
  trans-given₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)
    → (((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
    → (((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈) ≤ (((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)
  trans-given₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q =
    ≤-trans {(((((((x₁ ⊓ x₂) ⊓ x₃) ⊓ x₄) ⊓ x₅) ⊓ x₆) ⊓ x₇) ⊓ x₈)} {(((((((y₁ ⊓ y₂) ⊓ y₃) ⊓ y₄) ⊓ y₅) ⊓ y₆) ⊓ y₇) ⊓ y₈)} {(((((((z₁ ⊓ z₂) ⊓ z₃) ⊓ z₄) ⊓ z₅) ⊓ z₆) ⊓ z₇) ⊓ z₈)} p q

  -- ≤-trans at meets of 8 elements, its elements given, the order by _≤_
  -- and the meets by Lattice-Op's own name.
  trans-full₈ : (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ : C)
    → (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) ≤ (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈)
    → (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈) ≤ (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)
    → (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈) ≤ (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)
  trans-full₈ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ p q =
    ≤-trans {(meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 x₁ x₂) x₃) x₄) x₅) x₆) x₇) x₈)} {(meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 y₁ y₂) y₃) y₄) y₅) y₆) y₇) y₈)} {(meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 (meet 𝑨 z₁ z₂) z₃) z₄) z₅) z₆) z₇) z₈)} p q

  -- Left out: trans-copy₁ and trans-implicit₁, ≤-trans at single elements with
  -- its elements implicit, neither of which checks here
  -- (UnsolvedMetaVariables): the interval's equality is that of 𝑳 on the
  -- first components, so no hypothesis names a member outright.
