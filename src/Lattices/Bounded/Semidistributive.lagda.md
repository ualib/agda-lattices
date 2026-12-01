---
layout: default
file: "src/Lattices/Bounded/Semidistributive.lagda.md"
title: "Lattices.Bounded.Semidistributive module"
date: "2026-11-01"
author: "the agda-lattices development team"
---

### Lower bounded lattices are join semidistributive: Theorem 2.20

This is the [Lattices.Bounded.Semidistributive][] module of the [agda-lattices][] library.

[Freese, Ježek, and Nation (1995)][], Theorem 2.20 (p. 35): every lower
bounded homomorphic image of a free lattice is join semidistributive.  The
book's proof is four lines.  Let `f` be a lower bounded epimorphism from a
free lattice onto `L`, with `β` its lower bound map, which preserves joins and
picks a preimage of each element ([Lattices.Bounded.Homomorphism][]).  If
`u = a ∨ b = a ∨ c` in `L`, then `β u = β a ∨ β b = β a ∨ β c` in the free
lattice, which is join semidistributive (Theorem 1.21,
[Lattices.Free.Semidistributive][]), so `β u = β a ∨ (β b ∧ β c)`; applying `f`
gives `u = a ∨ (b ∧ c)`.  This module proves the theorem in that generality,
as one definition (`FJN-2·20`{.AgdaFunction}), and in the forms a finite
lattice uses, as follows.

+  **In general** (`lowerBounded→joinSemidistributive`{.AgdaFunction}): a
   lattice of the Setoid tree with an epimorphism from `FL X` that is lower
   bounded in the sense of [Lattices.Bounded.Homomorphism][] satisfies (SD∨).
   The free lattice's (SD∨) assumes decidable equality on the generators, and
   so does this.  A lower bounded lattice in the book's sense
   (`LowerBoundedLattice`{.AgdaFunction}, one with such an epimorphism from
   some `FL(n)`) is therefore join semidistributive
   (`lowerBoundedLattice→joinSemidistributive`{.AgdaFunction}).
+  **For a table lattice** ([Lattices.Table][]), with lower boundedness in the
   form of [Lattices.Bounded.Finite][], the absence of a D-cycle
   (`table-lowerBounded→joinSemidistributive`{.AgdaFunction}), by a
   well-founded descent along the D relation, which that module supplies
   (`D-acc`{.AgdaFunction}, `minimal-cover`{.AgdaFunction}).  Fix
   `u = a ∨ b = a ∨ c`.  Every `p ≤ u` lies below `a ∨ (b ∧ c)`: either
   `p ≤ a`, or `p ≤ b` and `p ≤ c`, or else `{a, b}` or `{a, c}` is a
   nontrivial join cover of `p`, whose minimal refinement consists of
   dependencies of `p`, each below `a`, `b` or `c`, hence below `u`, and each
   below `a ∨ (b ∧ c)` by the induction hypothesis; so `p` is below their join.
   Then `p = u`.  The book's route to the same statement, Theorem 2.20 at the
   lower bounded epimorphism `FL(n) → L` that Theorem 2.6
   ([Lattices.Bounded.Preimage][]) builds from `D(L) = L`
   ([Lattices.Kostinsky.Finite][]), was written and measured beside this one
   at the pentagon: each costs under 10 ms of its own there, and the descent
   is kept because it needs nothing beyond [Lattices.Bounded.Finite][], where
   the other needs Kostinsky's finite case and the least preimages, 17 more
   interfaces (0.2 s) for every importer of this module (measured
   2026-11-01).
+  **The dual** (`table-upperBounded→meetSemidistributive`{.AgdaFunction}): no
   Dᵈ-cycle gives (SD∧), the same theorem at the dual tables; so a bounded
   table lattice is semidistributive
   (`table-bounded→semidistributive`{.AgdaFunction}).

The hypotheses of the finite forms are decidable on a table lattice
(`lowerBounded?`{.AgdaFunction}, `bounded?`{.AgdaFunction}), and
[Lattices.Examples.Day][] runs them on the pentagon and on the seven-element
lattice of FJN Figure 2.2.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Bounded.Semidistributive where

open import Agda.Primitive  using ( Setω ) renaming ( Set to Type )

-- Imports from the Agda Standard Library ---------------------------------------
open import Data.Fin.Base                          using ( Fin )
open import Data.Fin.Properties                    using ( _≟_ )
open import Data.List.Base                         using ( [] ; _∷_ )
open import Data.List.Membership.Propositional     using ( _∈_ )
open import Data.List.Relation.Unary.All           using ( All ; [] ; _∷_ )
open import Data.List.Relation.Unary.Any           using ( Any ; here ; there )
open import Data.Nat.Base                          using ( ℕ ; suc )
open import Data.Product                           using ( _,_ ; proj₁ )
open import Function                               using ( Func ; flip )
open import Induction.WellFounded                  using ( Acc ; acc )
open import Level                                  using ( Level ; 0ℓ )
open import Relation.Binary                        using ( Setoid )
open import Relation.Binary.Definitions            using ( DecidableEquality )
open import Relation.Binary.PropositionalEquality  using ( _≡_ ; sym ; subst )
open import Relation.Nullary                       using ( ¬_ )
open import Relation.Nullary.Decidable.Core        using ( Dec ; yes ; no )

import Data.List.Relation.Unary.All as All
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

-- Imports from the Agda Universal Algebra Library ------------------------------
open import Classical.Structures.Lattice.Basic  using ( Lattice ; module Lattice-Op )
open import Setoid.Algebras.Basic               using ( 𝔻[_] ; 𝕌[_] )
open import Setoid.Functions                    using ( IsSurjective )
open import Setoid.Homomorphisms.Basic          using ( hom )

-- Imports from this library ----------------------------------------------------
open import Lattices.Bounded.Finite         using ( module JoinDependency ; dual-laws ; UpperBounded ; Bounded )
open import Lattices.Bounded.Homomorphism   using ( LowerBounded ; module LowerBoundedProperties
                                                  ; LowerBoundedLattice )
open import Lattices.Free.Semidistributive  using ( FL-isJoinSemidistributive )
open import Lattices.Free.Universal         using ( FL ; FL-extend-hom )
open import Lattices.Semidistributive.Basic  using ( IsJoinSemidistributive ; IsMeetSemidistributive
                                                   ; IsSemidistributive ; hom-preserves-∧ ; hom-preserves-∨ )
open import Lattices.Table.Basic            using ( LatticeTableLaws ; tableLattice )

open Func using ( cong ) renaming ( to to _⟨$⟩_ )

private variable α ρ χ : Level
```
-->

#### Theorem 2.20

Fix a type `X` of generators with decidable equality, a lattice
`𝓛`{.AgdaBound} of the Setoid tree, an epimorphism `h` from `FL X` onto it, and
a lower bound map `β` for `h`.  The proof is the book's chain of equations,
with `β-∨`{.AgdaFunction} (`β` preserves joins), `β-cong`{.AgdaFunction} (`β`
respects equality) and `β-section`{.AgdaFunction} (`h (β a) = a`, since `h`
is onto) of [Lattices.Bounded.Homomorphism][], and the free lattice's (SD∨).

```agda
module _ {X : Type χ} (_≟ˣ_ : DecidableEquality X) (𝓛@(𝑳 , _) : Lattice α ρ)
         (h : hom (FL X .proj₁) 𝑳) (onto : IsSurjective (h .proj₁))
         (lb : LowerBounded (FL X) 𝓛 h) where

  open Lattice-Op 𝓛             using ( _∧_ ; _∨_ ; ∧-cong ; ∨-cong )
  open Lattice-Op (FL X)        using () renaming ( _∧_ to _∧ᶠ_ ; _∨_ to _∨ᶠ_ )
  open Setoid 𝔻[ 𝑳 ]            using () renaming ( refl to ≈refl )
  open Setoid 𝔻[ FL X .proj₁ ]  using () renaming ( _≈_ to _≈ᶠ_ ; sym to symᶠ ; trans to transᶠ )
  open SetoidReasoning 𝔻[ 𝑳 ]
  open LowerBoundedProperties (FL X) 𝓛 h lb  using ( β ; β-cong ; β-∨ ; β-section )

  private
    f : 𝕌[ FL X .proj₁ ] → 𝕌[ 𝑳 ]
    f = h .proj₁ ⟨$⟩_

  -- Theorem 2.20: the image of a lower bounded epimorphism from a free lattice
  -- satisfies (SD∨).
  lowerBounded→joinSemidistributive : IsJoinSemidistributive 𝓛
  lowerBounded→joinSemidistributive a b c a∨b≈a∨c = begin
    a ∨ b                     ≈˘⟨ β-section onto (a ∨ b) ⟩
    f (β (a ∨ b))             ≈⟨ cong (h .proj₁) (β-∨ a b) ⟩
    f (β a ∨ᶠ β b)            ≈⟨ cong (h .proj₁) (FL-isJoinSemidistributive _≟ˣ_ (β a) (β b) (β c) e) ⟩
    f (β a ∨ᶠ (β b ∧ᶠ β c))   ≈⟨ hom-preserves-∨ (FL X) 𝓛 h (β a) (β b ∧ᶠ β c) ⟩
    f (β a) ∨ f (β b ∧ᶠ β c)  ≈⟨ ∨-cong (β-section onto a) (hom-preserves-∧ (FL X) 𝓛 h (β b) (β c)) ⟩
    a ∨ (f (β b) ∧ f (β c))   ≈⟨ ∨-cong ≈refl (∧-cong (β-section onto b) (β-section onto c)) ⟩
    a ∨ (b ∧ c)               ∎
    where
    -- β a ∨ β b = β a ∨ β c in the free lattice: β respects equality and joins.
    e : β a ∨ᶠ β b ≈ᶠ β a ∨ᶠ β c
    e = transᶠ (symᶠ (β-∨ a b)) (transᶠ (β-cong a∨b≈a∨c) (β-∨ a c))
```

A lower bounded lattice in the sense of the book's Theorem 2.13 (1),
`LowerBoundedLattice`{.AgdaFunction} of [Lattices.Bounded.Homomorphism][], is
one with a lower bounded epimorphism from some `FL(n)` onto it, and `Fin n`
has decidable equality.

```agda
module _ (𝓛 : Lattice α ρ) where

  -- A lower bounded lattice is join semidistributive.
  lowerBoundedLattice→joinSemidistributive : LowerBoundedLattice 𝓛 → IsJoinSemidistributive 𝓛
  lowerBoundedLattice→joinSemidistributive (n , η , onto , lb) =
    lowerBounded→joinSemidistributive _≟_ 𝓛 (FL-extend-hom 𝓛 η) onto lb
```

#### The statement of Theorem 2.20

Theorem 2.20 is one definition whose type is the statement, in the form of
[Lattices.Free.FJN][]: for every type of generators with decidable equality
and every lattice of the Setoid tree, a lower bounded epimorphism from the
free lattice onto the lattice makes it join semidistributive.  The book's
"lower bounded homomorphic image of a free lattice" is read with the lower
bound as data, the records of [Lattices.Bounded.Homomorphism][], and with the
decidable equality that the free lattice's (SD∨) needs.

```agda
-- FJN Theorem 2.20: every lower bounded homomorphic image of a free lattice is
-- join semidistributive.
FJN-2·20 : Setω
FJN-2·20 = ∀ {α ρ χ} {X : Type χ} → DecidableEquality X → (𝑳 : Lattice α ρ)
           (h : hom (FL X .proj₁) (𝑳 .proj₁)) → IsSurjective (h .proj₁)
           → LowerBounded (FL X) 𝑳 h → IsJoinSemidistributive 𝑳

fjn-2·20 : FJN-2·20
fjn-2·20 _≟ˣ_ 𝑳 h onto lb = lowerBounded→joinSemidistributive _≟ˣ_ 𝑳 h onto lb
```

#### Table lattices: no D-cycle gives (SD∨)

Fix a table lattice on `Fin (suc n)` with no D-cycle, with the D relation,
its well-foundedness and the minimal join covers of [Lattices.Bounded.Finite][].
The proof is the descent along `D` described above: for `u = a ∨ b = a ∨ c`,
every `p ≤ u` lies below `a ∨ (b ∧ c)`, by well-founded induction on `p` along
the converse of `D` (`D-acc`{.AgdaFunction}), with `{a, b}` or `{a, c}` as the
nontrivial join cover when `p` lies below neither `a` nor one of `b`, `c`;
`minimal-cover`{.AgdaFunction} refines it to a cover of dependencies of `p`,
each below a member of the cover.  The book's route, through Theorem 2.20 at
the epimorphism `FL(suc n) → L` that `D(L) = L` makes lower bounded
(`lowerBounded→D-total`{.AgdaFunction} of [Lattices.Kostinsky.Finite][] and
Theorem 2.6, `LowerBoundedFromD.lowerBounded`{.AgdaFunction} of
[Lattices.Bounded.Preimage][], at the identity enumeration), gives the same
statement in three lines and is not kept, for the interfaces it loads.

```agda
module LowerBoundedTable {n : ℕ} {_∧_ _∨_ : Fin (suc n) → Fin (suc n) → Fin (suc n)}
                         (laws : LatticeTableLaws _∧_ _∨_)
                         (lb : JoinDependency.LowerBounded laws) where

  open JoinDependency laws

  private
    T : Lattice 0ℓ 0ℓ
    T = tableLattice _∧_ _∨_ laws

  module _ (a b c : Fin (suc n)) (a∨b≡a∨c : a ∨ b ≡ a ∨ c) where
    private
      u : Fin (suc n)
      u = a ∨ b

      a≤u : a ≤ u
      a≤u = ∨-upperˡ

      b≤u : b ≤ u
      b≤u = ∨-upperʳ

      c≤u : c ≤ u
      c≤u = subst (c ≤_) (sym a∨b≡a∨c) ∨-upperʳ

    -- Every p ≤ u lies below a ∨ (b ∧ c), by well-founded descent along D.
    descent : ∀ p → Acc (flip _D_) p → p ≤ u → p ≤ a ∨ (b ∧ c)
    descent p (acc rs) p≤u = decide-a (p ≤? a)
      where
      -- A nontrivial join cover {a, x} of p with x ≤ u refines to a minimal cover of
      -- dependencies of p, each below a or below x, hence below u, and so below
      -- a ∨ (b ∧ c) by the induction hypothesis.
      from-cover : ∀ x → x ≤ u → p ≤ a ∨ x → ¬ p ≤ a → ¬ p ≤ x → p ≤ a ∨ (b ∧ c)
      from-cover x x≤u p≤a∨x p≰a p≰x =
        ≤-trans (joins Q) (∨*-least {cover Q} {⊥ᴸ} (All.tabulate each) (⊥ᴸ-least _))
        where
        Q : MinimalJoinCover p (a ∷ x ∷ [])
        Q = minimal-cover p (a ∷ x ∷ [])
              (≤-trans p≤a∨x (∨-least ∨-upperˡ (≤-trans ∨-upperˡ ∨-upperʳ)))
              (p≰a ∷ p≰x ∷ [])

        open MinimalJoinCover

        member≤u : ∀ {q} → Any (q ≤_) (a ∷ x ∷ []) → q ≤ u
        member≤u (here q≤a)          = ≤-trans q≤a a≤u
        member≤u (there (here q≤x))  = ≤-trans q≤x x≤u

        each : ∀ {q} → q ∈ cover Q → q ≤ a ∨ (b ∧ c)
        each q∈ = descent _ (rs (All.lookup (dependencies Q) q∈)) (member≤u (All.lookup (refines Q) q∈))

      decide-c : ¬ p ≤ a → p ≤ b → Dec (p ≤ c) → p ≤ a ∨ (b ∧ c)
      decide-c p≰a p≤b (yes p≤c)  = ≤-trans (∧-greatest p≤b p≤c) ∨-upperʳ
      decide-c p≰a p≤b (no p≰c)   = from-cover c c≤u (subst (p ≤_) a∨b≡a∨c p≤u) p≰a p≰c

      decide-b : ¬ p ≤ a → Dec (p ≤ b) → p ≤ a ∨ (b ∧ c)
      decide-b p≰a (yes p≤b)  = decide-c p≰a p≤b (p ≤? c)
      decide-b p≰a (no p≰b)   = from-cover b b≤u p≤u p≰a p≰b

      decide-a : Dec (p ≤ a) → p ≤ a ∨ (b ∧ c)
      decide-a (yes p≤a)  = ≤-trans p≤a ∨-upperˡ
      decide-a (no p≰a)   = decide-b p≰a (p ≤? b)

  -- Theorem 2.20 for a table lattice: take p = u.
  joinSemidistributive : IsJoinSemidistributive T
  joinSemidistributive a b c a∨b≡a∨c =
    ≤-antisym (descent a b c a∨b≡a∨c (a ∨ b) (D-acc lb (a ∨ b)) ≤-refl)
              (∨-least ∨-upperˡ (≤-trans ∧-lowerˡ ∨-upperʳ))
```

The finite form, its dual at the dual tables (whose join dependency relation is
the meet dependency relation of the original, [Lattices.Bounded.Finite][]), and
both together.

```agda
module _ {n : ℕ} {_∧_ _∨_ : Fin (suc n) → Fin (suc n) → Fin (suc n)}
         (laws : LatticeTableLaws _∧_ _∨_) where

  private
    T : Lattice 0ℓ 0ℓ
    T = tableLattice _∧_ _∨_ laws

  -- Theorem 2.20 in finite form: a table lattice with no D-cycle satisfies (SD∨).
  table-lowerBounded→joinSemidistributive : JoinDependency.LowerBounded laws → IsJoinSemidistributive T
  table-lowerBounded→joinSemidistributive lb = LowerBoundedTable.joinSemidistributive laws lb

  -- Dually, a table lattice with no Dᵈ-cycle satisfies (SD∧).
  table-upperBounded→meetSemidistributive : UpperBounded laws → IsMeetSemidistributive T
  table-upperBounded→meetSemidistributive ub =
    LowerBoundedTable.joinSemidistributive (dual-laws laws) ub

  -- A bounded table lattice is semidistributive.
  table-bounded→semidistributive : Bounded laws → IsSemidistributive T
  table-bounded→semidistributive (lb , ub) =
    table-lowerBounded→joinSemidistributive lb , table-upperBounded→meetSemidistributive ub
```

The module checks in under a second of its own.
