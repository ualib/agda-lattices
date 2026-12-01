---
layout: default
file: "src/Lattices/Semidistributive/Criteria.lagda.md"
title: "Lattices.Semidistributive.Criteria module"
date: "2026-11-01"
author: "the agda-algebras development team"
---

### Sufficient conditions for the semidistributive laws and Whitman's condition

This is the [Lattices.Semidistributive.Criteria][] module of the [agda-lattices][] library.

The semidistributive laws and Whitman's condition (W) of
[Lattices.Semidistributive][] quantify over three and four elements.  This
module derives each of them from statements about two elements at a time,
given suitable functions on the lattice, so that in a lattice whose
operations are explicit the hypotheses can be checked pair by pair.  The
three criteria are the following.

+  **The meet semidistributive law from maxima**
   (`meet-semidistributive-from`{.AgdaFunction}).  Suppose that for every
   `a` and every `u = a ∧ x` there is an element `M a u` above every `x`
   with `a ∧ x = u` whose own meet with `a` is `u`, so that it is the largest
   such element.  Then `a ∧ b = a ∧ c` implies `a ∧ (b ∨ c) = a ∧ b`: both
   `b` and `c` lie below `M a (a ∧ b)`, hence so does `b ∨ c`, and then
   `a ∧ (b ∨ c) ≤ a ∧ M a (a ∧ b) = a ∧ b`.
+  **The join semidistributive law from minima**
   (`join-semidistributive-from`{.AgdaFunction}), dually, from the least
   `m a v` with `a ∨ x = v`.
+  **Whitman's condition from frontiers** (`whitman-from`{.AgdaFunction}).
   Suppose each `u` has a finite list `N u` of elements such that every
   decomposition `x ∧ y = u` has, for each `n` in the list, a part below `n`;
   that each `v` has a list `Mx v` such that every decomposition `z ∨ w = v`
   has, for each `m` in it, a part above `m`; and that whenever `u ≤ v`, some
   member of `N u` lies below `v` or some member of `Mx v` lies above `u`.
   Then (W) holds: from `s₁ ∧ s₂ ≤ t₁ ∨ t₂`, the third hypothesis at
   `u = s₁ ∧ s₂` and `v = t₁ ∨ t₂` gives either an `n ≤ v` below which `s₁` or
   `s₂` lies, or an `m ≥ u` above which `t₁` or `t₂` lies.

The converses hold in a finite lattice, though they are not needed here.  In
a finite lattice the maxima exist exactly when the lattice is meet
semidistributive, since the law makes the elements `x` with `a ∧ x = u`
closed under joins, and the minima exactly when it is join semidistributive;
in an infinite one the law alone gives no largest such `x`.  If a finite
lattice satisfies (W), let `N u` list the elements `n` such that every decomposition
`x ∧ y = u` has a part below `n`, and `Mx v` dually.  The first two
hypotheses then hold by definition, and (W) gives the third: when `u ≤ v`,
either `v` is in `N u` or `u` is in `Mx v`, for otherwise some `x ∧ y = u`
with `x, y ≰ v` and some `z ∨ w = v` with `u ≰ z, w` violate (W) at
`x ∧ y ≤ z ∨ w`.  The functions are hypotheses, so the criteria apply to any
lattice, finite or not; the maxima and minima need only respect the
lattice's equality in their second argument.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Semidistributive.Criteria where

-- Imports from agda-stdlib ------------------------------------------------------
open import Data.List.Base                    using ( List )
open import Data.List.Relation.Unary.All      using ( All ; lookupAny )
open import Data.List.Relation.Unary.Any      using ( Any )
open import Data.Product                      using ( _,_ ; proj₁ )
open import Data.Sum.Base                     using ( _⊎_ ; inj₁ ; inj₂ )
open import Level                             using ( Level )
open import Relation.Binary                   using ( Setoid )

-- Imports from agda-algebras ----------------------------------------------------
open import Classical.Properties.Lattice        using ( module Lattice-Order )
open import Classical.Structures.Lattice.Basic  using ( Lattice ; module Lattice-Op )
open import Setoid.Algebras.Basic               using ( 𝔻[_] ; 𝕌[_] )

-- Imports from agda-lattices ----------------------------------------------------
open import Lattices.Semidistributive.Basic  using  ( IsJoinSemidistributive
                                                    ; IsMeetSemidistributive ; SatisfiesW )

private variable α ρ : Level
```
-->

#### Monotonicity of the operations

```agda
module _ (𝑳 : Lattice α ρ) where
  open Lattice-Op 𝑳          using ( _∧_ ; _∨_ )
  open Lattice-Order 𝑳       using ( _≤_ ; ≤-trans ; ≤-antisym ; ≤-respˡ-≈ ; ≤-respʳ-≈
                                   ; ∧-lowerˡ ; ∧-lowerʳ ; ∧-greatest ; ∨-upperˡ ; ∨-upperʳ ; ∨-least )
  open Setoid 𝔻[ proj₁ 𝑳 ]   using ( _≈_ ) renaming ( sym to ≈-sym )

  private
    -- Meeting with a fixed element is monotone.
    ∧-monoʳ : ∀ {a x y} → x ≤ y → a ∧ x ≤ a ∧ y
    ∧-monoʳ x≤y = ∧-greatest ∧-lowerˡ (≤-trans ∧-lowerʳ x≤y)

    -- Joining with a fixed element is monotone.
    ∨-monoʳ : ∀ {a x y} → x ≤ y → a ∨ x ≤ a ∨ y
    ∨-monoʳ x≤y = ∨-least ∨-upperˡ (≤-trans x≤y ∨-upperʳ)
```

#### The meet semidistributive law from maxima

```agda
  -- SD∧ from a function M with x ≤ M a (a ∧ x) and a ∧ M a (a ∧ x) ≈ a ∧ x.
  meet-semidistributive-from : (M : 𝕌[ proj₁ 𝑳 ] → 𝕌[ proj₁ 𝑳 ] → 𝕌[ proj₁ 𝑳 ])
    → (∀ {a u u'} → u ≈ u' → M a u ≈ M a u')
    → (∀ a x → x ≤ M a (a ∧ x))
    → (∀ a x → a ∧ M a (a ∧ x) ≈ a ∧ x)
    → IsMeetSemidistributive 𝑳
  meet-semidistributive-from M M-cong below meets a b c ab≈ac =
    ≤-antisym (∧-monoʳ ∨-upperˡ) (≤-respʳ-≈ (meets a b) (∧-monoʳ (∨-least (below a b) c≤M)))
    where
    -- c lies below the maximum of a ∧ c, which is the maximum of a ∧ b.
    c≤M : c ≤ M a (a ∧ b)
    c≤M = ≤-respʳ-≈ (M-cong (≈-sym ab≈ac)) (below a c)
```

#### The join semidistributive law from minima

```agda
  -- SD∨ from a function m with m a (a ∨ x) ≤ x and a ∨ m a (a ∨ x) ≈ a ∨ x.
  join-semidistributive-from : (m : 𝕌[ proj₁ 𝑳 ] → 𝕌[ proj₁ 𝑳 ] → 𝕌[ proj₁ 𝑳 ])
    → (∀ {a v v'} → v ≈ v' → m a v ≈ m a v')
    → (∀ a x → m a (a ∨ x) ≤ x)
    → (∀ a x → a ∨ m a (a ∨ x) ≈ a ∨ x)
    → IsJoinSemidistributive 𝑳
  join-semidistributive-from m m-cong above joins a b c ab≈ac =
    ≤-antisym (≤-respˡ-≈ (joins a b) (∨-monoʳ (∧-greatest (above a b) m≤c)))
              (∨-least ∨-upperˡ (≤-trans ∧-lowerˡ ∨-upperʳ))
    where
    -- the minimum of a ∨ b is the minimum of a ∨ c, which lies below c.
    m≤c : m a (a ∨ b) ≤ c
    m≤c = ≤-respˡ-≈ (m-cong (≈-sym ab≈ac)) (above a c)
```

#### Whitman's condition from frontiers

```agda
  -- (W) from meet frontiers N, join frontiers Mx, and their coverage of every u ≤ v.
  whitman-from : (N Mx : 𝕌[ proj₁ 𝑳 ] → List 𝕌[ proj₁ 𝑳 ])
    → (∀ x y → All (λ n → x ≤ n ⊎ y ≤ n) (N (x ∧ y)))
    → (∀ z w → All (λ m → m ≤ z ⊎ m ≤ w) (Mx (z ∨ w)))
    → (∀ u v → u ≤ v → Any (λ n → n ≤ v) (N u) ⊎ Any (λ m → u ≤ m) (Mx v))
    → SatisfiesW 𝑳
  whitman-from N Mx meets joins cover s₁ s₂ t₁ t₂ le with cover (s₁ ∧ s₂) (t₁ ∨ t₂) le
  ... | inj₁ n∈ with lookupAny (meets s₁ s₂) n∈
  ...   | inj₁ s₁≤n , n≤v = inj₁ (inj₁ (≤-trans s₁≤n n≤v))
  ...   | inj₂ s₂≤n , n≤v = inj₁ (inj₂ (≤-trans s₂≤n n≤v))
  whitman-from N Mx meets joins cover s₁ s₂ t₁ t₂ le | inj₂ m∈ with lookupAny (joins t₁ t₂) m∈
  ...   | inj₁ m≤t₁ , u≤m = inj₂ (inj₁ (≤-trans u≤m m≤t₁))
  ...   | inj₂ m≤t₂ , u≤m = inj₂ (inj₂ (≤-trans u≤m m≤t₂))
```

--------------------------------------

[Lattices.Semidistributive]: Lattices.Semidistributive.html
[Lattices.Semidistributive.Criteria]: Lattices.Semidistributive.Criteria.html
[agda-lattices]: https://github.com/ualib/agda-lattices
