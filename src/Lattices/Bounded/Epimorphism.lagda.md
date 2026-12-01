---
layout: default
file: "src/Lattices/Bounded/Epimorphism.lagda.md"
title: "Lattices.Bounded.Epimorphism module"
date: "2026-11-01"
author: "the agda-lattices development team"
---

### Epimorphisms from finite lattices are bounded

This is the [Lattices.Bounded.Epimorphism][] module of the [agda-lattices][] library.

Every epimorphism between finite lattices is both lower and upper bounded
([Freese, Ježek, and Nation (1995)][], p. 35, before Corollary 2.17): the least
element mapped above `a` is the meet of the finitely many elements mapped above
it, a nonempty set since the map is onto, and dually the greatest element mapped
below `a` is the join of those mapped below it.  This module proves the fact for
an epimorphism `h : K → L` from a finite lattice `K` onto any lattice `L` whose
order is decidable, in the shape of the records `LowerBounded`{.AgdaRecord} and
`UpperBounded`{.AgdaRecord} of [Lattices.Bounded.Homomorphism][]
(`finite-lowerBounded`{.AgdaFunction}, `finite-upperBounded`{.AgdaFunction},
`finite-bounded`{.AgdaFunction}).  `K` is finite in the sense of
`FiniteAlgebra`{.AgdaRecord}: an enumeration of its elements, onto up to its
equality.

The decision procedure for the order of `L` is an argument, as in
[Lattices.Bounded.Preimage][], and it cannot be dropped: the elements mapped
above `a` are selected by it, and without it the least one would decide
arbitrary propositions (take the identity of the two-element lattice onto its
quotient that identifies the two elements exactly when a given proposition
holds).  The codomain need not be finite.  A lattice given by its tables
([Lattices.Table][]) supplies the decision (`_≤?_`{.AgdaFunction} of
`JoinDependency`{.AgdaModule} in [Lattices.Bounded.Finite][]).

The second part of the module needs no finiteness.  If `h = g ∘ π` with `π`
onto, and `g` and `h` have least preimages, then `π` carries the least preimage
under `h` to the least preimage under `g` (`β-image`{.AgdaFunction}), and dually
for the greatest (`α-image`{.AgdaFunction}): an element `u` is mapped above `a`
by `h` exactly when `π u` lies above the least preimage under `g`, and some `u`
is mapped onto that preimage by `π`.

The module checks in 0.2 s of its own under `--profile=modules` (measured
2026-11-01).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Bounded.Epimorphism where

-- Imports from the Agda Standard Library ---------------------------------------
open import Data.Fin.Base                          using ( Fin )
open import Data.List.Base                         using ( List ; [] ; _∷_ ; foldr ; filter ; allFin )
open import Data.List.Membership.Propositional     using ( _∈_ )
open import Data.List.Membership.Propositional.Properties
                                                   using ( ∈-filter⁺ ; ∈-filter⁻ ; ∈-allFin )
open import Data.List.Relation.Unary.All           using ( All ; [] ; _∷_ )
open import Data.List.Relation.Unary.Any           using ( here ; there )
open import Data.Product                           using ( _,_ ; proj₂ )
open import Function                               using ( Func )
open import Level                                  using ( Level )
open import Relation.Binary                        using ( Setoid )
open import Relation.Binary.PropositionalEquality  using ( refl )
open import Relation.Nullary                       using ( Dec )

import Data.List.Relation.Unary.All as All

-- Imports from the Agda Universal Algebra Library ------------------------------
open import Classical.Properties.Lattice        using ( module Lattice-Order )
open import Classical.Structures.Lattice.Basic  using ( Lattice ; module Lattice-Op )
open import Setoid.Algebras.Basic               using ( 𝔻[_] ; 𝕌[_] )
open import Setoid.Algebras.Finite              using ( FiniteAlgebra )
open import Setoid.Functions                    using ( IsSurjective ; Image_∋_ )
open import Setoid.Homomorphisms.Basic          using ( hom )

-- Imports from this library ----------------------------------------------------
open import Lattices.Bounded.Homomorphism    using ( LowerBounded ; UpperBounded ; Bounded )
open import Lattices.Semidistributive.Basic  using ( hom-preserves-∧ ; hom-preserves-∨ ; hom-preserves-≤ )

open Func using ( cong ) renaming ( to to _⟨$⟩_ )

private variable αᴷ ρᴷ αᴸ ρᴸ αᴹ ρᴹ : Level
```
-->

#### A preimage of each element

An epimorphism gives each element of its codomain a preimage
(`preimage`{.AgdaFunction}), read off the proof of ontoness.  The least preimage
below is the meet of the elements mapped above `a` together with this one, so
that the meet is never empty.

```agda
module _ {A : Setoid αᴷ ρᴷ} {B : Setoid αᴸ ρᴸ} {g : Func A B} where
  open Setoid B using ( _≈_ )

  -- The element an image proof names.
  preimage : ∀ {b} → Image g ∋ b → Setoid.Carrier A
  preimage (Image_∋_.eq a _) = a

  -- It is mapped to b.
  preimage-≈ : ∀ {b} (img : Image g ∋ b) → b ≈ g ⟨$⟩ preimage img
  preimage-≈ (Image_∋_.eq _ b≈ga) = b≈ga
```

#### Least and greatest preimages, by finite meets and joins

Fix a finite lattice `𝑲`{.AgdaBound}, a lattice `𝑳`{.AgdaBound} with a decision
procedure for its order, and an epimorphism `h`{.AgdaBound} from `𝑲` onto `𝑳`,
with `g` its underlying map.  The enumeration indices of the elements mapped
above `a` are `above a` (`above`{.AgdaFunction}), and `β a` (`β`{.AgdaFunction})
is the meet of those elements with the chosen preimage of `a`;
`below`{.AgdaFunction} and `α`{.AgdaFunction} are dual.

```agda
module _ (𝑲@(K , _) : Lattice αᴷ ρᴷ) (𝑳@(L , _) : Lattice αᴸ ρᴸ) (fin : FiniteAlgebra K)
         (_≤?_ : ∀ a b → Dec (Lattice-Order._≤_ 𝑳 a b))
         (h@(g , _) : hom K L) (onto : IsSurjective g) where
  open FiniteAlgebra fin  using ( card ; enum ; enum-sur )
  open Lattice-Op 𝑲       using () renaming ( _∧_ to _∧ᴷ_ ; _∨_ to _∨ᴷ_ )
  open Lattice-Order 𝑲    using () renaming ( _≤_ to _≤ᴷ_ ; ≤-trans to ≤ᴷ-trans
                                            ; ≤-respʳ-≈ to ≤ᴷ-respʳ-≈ ; ≤-respˡ-≈ to ≤ᴷ-respˡ-≈
                                            ; ∧-lowerˡ to ∧ᴷ-lowerˡ ; ∧-lowerʳ to ∧ᴷ-lowerʳ
                                            ; ∨-upperˡ to ∨ᴷ-upperˡ ; ∨-upperʳ to ∨ᴷ-upperʳ )
  open Lattice-Order 𝑳    using ( _≤_ ; ≤-reflexive ; ≤-respˡ-≈ ; ≤-respʳ-≈
                                ; ∧-greatest ; ∨-least )
  open Setoid 𝔻[ K ]      using () renaming ( sym to symᴷ )
  open Setoid 𝔻[ L ]      using ( sym )

  -- The enumeration indices of the elements mapped above a, and of those mapped below a.
  above below : 𝕌[ L ] → List (Fin card)
  above a = filter (λ i → a ≤? (g ⟨$⟩ enum i)) (allFin card)
  below a = filter (λ i → (g ⟨$⟩ enum i) ≤? a) (allFin card)

  -- The meet, and the join, of the enumerated elements at a list of indices, with a base element.
  ⋀ᵉ ⋁ᵉ : 𝕌[ K ] → List (Fin card) → 𝕌[ K ]
  ⋀ᵉ u is = foldr (λ i v → enum i ∧ᴷ v) u is
  ⋁ᵉ u is = foldr (λ i v → enum i ∨ᴷ v) u is

  -- The meet lies below each enumerated member, and the join above.
  ⋀ᵉ-lower : ∀ u {i} is → i ∈ is → ⋀ᵉ u is ≤ᴷ enum i
  ⋀ᵉ-lower u (_ ∷ is) (here refl)  = ∧ᴷ-lowerˡ
  ⋀ᵉ-lower u (_ ∷ is) (there i∈)   = ≤ᴷ-trans ∧ᴷ-lowerʳ (⋀ᵉ-lower u is i∈)

  ⋁ᵉ-upper : ∀ u {i} is → i ∈ is → enum i ≤ᴷ ⋁ᵉ u is
  ⋁ᵉ-upper u (_ ∷ is) (here refl)  = ∨ᴷ-upperˡ
  ⋁ᵉ-upper u (_ ∷ is) (there i∈)   = ≤ᴷ-trans (⋁ᵉ-upper u is i∈) ∨ᴷ-upperʳ

  -- If a lies below the images of the base and of every member, it lies below the image of the meet.
  ≤-⋀ᵉ : ∀ {a} u is → a ≤ g ⟨$⟩ u → All (λ i → a ≤ g ⟨$⟩ enum i) is → a ≤ g ⟨$⟩ ⋀ᵉ u is
  ≤-⋀ᵉ u []        a≤u  []           = a≤u
  ≤-⋀ᵉ u (i ∷ is)  a≤u  (a≤i ∷ a≤is) =
    ≤-respʳ-≈ (sym (hom-preserves-∧ 𝑲 𝑳 h (enum i) (⋀ᵉ u is))) (∧-greatest a≤i (≤-⋀ᵉ u is a≤u a≤is))

  -- Dually, the image of the join lies below a.
  ⋁ᵉ-≤ : ∀ {a} u is → g ⟨$⟩ u ≤ a → All (λ i → g ⟨$⟩ enum i ≤ a) is → g ⟨$⟩ ⋁ᵉ u is ≤ a
  ⋁ᵉ-≤ u []        u≤a  []           = u≤a
  ⋁ᵉ-≤ u (i ∷ is)  u≤a  (i≤a ∷ is≤a) =
    ≤-respˡ-≈ (sym (hom-preserves-∨ 𝑲 𝑳 h (enum i) (⋁ᵉ u is))) (∨-least i≤a (⋁ᵉ-≤ u is u≤a is≤a))

  -- The least element mapped above a, and the greatest mapped below a.
  β α : 𝕌[ L ] → 𝕌[ K ]
  β a = ⋀ᵉ (preimage (onto {a})) (above a)
  α a = ⋁ᵉ (preimage (onto {a})) (below a)

  β-above : ∀ a → a ≤ g ⟨$⟩ β a
  β-above a = ≤-⋀ᵉ (preimage (onto {a})) (above a) (≤-reflexive (preimage-≈ (onto {a})))
                (All.tabulate λ i∈ → proj₂ (∈-filter⁻ (λ i → a ≤? (g ⟨$⟩ enum i)) {xs = allFin card} i∈))

  β-least : ∀ a w → a ≤ g ⟨$⟩ w → β a ≤ᴷ w
  β-least a w a≤w with enum-sur w
  ... | i , i≈w = ≤ᴷ-respʳ-≈ i≈w (⋀ᵉ-lower (preimage (onto {a})) (above a)
                    (∈-filter⁺ (λ i → a ≤? (g ⟨$⟩ enum i)) (∈-allFin i)
                               (≤-respʳ-≈ (cong g (symᴷ i≈w)) a≤w)))

  α-below : ∀ a → g ⟨$⟩ α a ≤ a
  α-below a = ⋁ᵉ-≤ (preimage (onto {a})) (below a) (≤-reflexive (sym (preimage-≈ (onto {a}))))
                (All.tabulate λ i∈ → proj₂ (∈-filter⁻ (λ i → (g ⟨$⟩ enum i) ≤? a) {xs = allFin card} i∈))

  α-greatest : ∀ a w → g ⟨$⟩ w ≤ a → w ≤ᴷ α a
  α-greatest a w w≤a with enum-sur w
  ... | i , i≈w = ≤ᴷ-respˡ-≈ i≈w (⋁ᵉ-upper (preimage (onto {a})) (below a)
                    (∈-filter⁺ (λ i → (g ⟨$⟩ enum i) ≤? a) (∈-allFin i)
                               (≤-respˡ-≈ (cong g (symᴷ i≈w)) w≤a)))
```

The records follow, and with them the fact.

```agda
  -- An epimorphism from a finite lattice onto a lattice with a decidable order is lower bounded.
  finite-lowerBounded : LowerBounded 𝑲 𝑳 h
  finite-lowerBounded = record { β = β ; β-above = β-above ; β-least = β-least }

  -- Dually, it is upper bounded.
  finite-upperBounded : UpperBounded 𝑲 𝑳 h
  finite-upperBounded = record { α = α ; α-below = α-below ; α-greatest = α-greatest }

  -- So it is bounded (FJN p. 35, for an epimorphism between finite lattices).
  finite-bounded : Bounded 𝑲 𝑳 h
  finite-bounded = finite-lowerBounded , finite-upperBounded
```

#### Least preimages through a factor

Let `π`{.AgdaBound} be an epimorphism from `𝑲`{.AgdaBound} onto `𝑳`{.AgdaBound},
and let `g`{.AgdaBound} from `𝑳` and `h`{.AgdaBound} from `𝑲` be homomorphisms
into `𝑴`{.AgdaBound} with `h u ≈ g (π u)` for every `u`.  If `g` and `h` are
lower bounded, then `π` maps the least preimage of `a` under `h` to the least
preimage of `a` under `g` (`β-image`{.AgdaFunction}).  It lies above it, since
its image under `g` is that of the least preimage under `h`, which lies above
`a`; and below it, since `π` maps some `u` to the least preimage under `g`, so
that `h u` lies above `a`, the least preimage under `h` lies below `u`, and its
image below that of `u`.  The greatest preimages are dual
(`α-image`{.AgdaFunction}).

```agda
module _ (𝑲@(K , _) : Lattice αᴷ ρᴷ) (𝑳@(L , _) : Lattice αᴸ ρᴸ) (𝑴@(M , _) : Lattice αᴹ ρᴹ)
         (π@(p , _) : hom K L) (onto : IsSurjective p) (g@(gᶠ , _) : hom L M) (h@(hᶠ , _) : hom K M)
         (factors : ∀ u → Setoid._≈_ 𝔻[ M ] (hᶠ ⟨$⟩ u) (gᶠ ⟨$⟩ (p ⟨$⟩ u))) where
  open Lattice-Order 𝑳  using () renaming ( _≤_ to _≤ᴸ_ ; ≤-antisym to ≤ᴸ-antisym ; ≤-respʳ-≈ to ≤ᴸ-respʳ-≈
                                          ; ≤-respˡ-≈ to ≤ᴸ-respˡ-≈ )
  open Lattice-Order 𝑴  using ( _≤_ ; ≤-reflexive ; ≤-respʳ-≈ ; ≤-respˡ-≈ )
  open Setoid 𝔻[ L ]    using () renaming ( _≈_ to _≈ᴸ_ ; sym to symᴸ )
  open Setoid 𝔻[ M ]    using ( sym ; trans )

  -- π carries the least preimage under h to the least preimage under g.
  β-image : (lg : LowerBounded 𝑳 𝑴 g) (lh : LowerBounded 𝑲 𝑴 h)
          → ∀ a → p ⟨$⟩ LowerBounded.β lh a ≈ᴸ LowerBounded.β lg a
  β-image lg lh a = from-image (onto {G.β a})
    where
    module G = LowerBounded lg
    module H = LowerBounded lh

    lower : G.β a ≤ᴸ p ⟨$⟩ H.β a
    lower = G.β-least a (p ⟨$⟩ H.β a) (≤-respʳ-≈ (factors (H.β a)) (H.β-above a))

    from-image : Image p ∋ G.β a → p ⟨$⟩ H.β a ≈ᴸ G.β a
    from-image (Image_∋_.eq u βa≈pu) = ≤ᴸ-antisym upper lower
      where
      upper : p ⟨$⟩ H.β a ≤ᴸ G.β a
      upper = ≤ᴸ-respʳ-≈ (symᴸ βa≈pu) (hom-preserves-≤ 𝑲 𝑳 π (H.β-least a u
                (≤-respʳ-≈ (sym (trans (factors u) (cong gᶠ (symᴸ βa≈pu)))) (G.β-above a))))

  -- Dually, π carries the greatest preimage under h to the greatest preimage under g.
  α-image : (ug : UpperBounded 𝑳 𝑴 g) (uh : UpperBounded 𝑲 𝑴 h)
          → ∀ a → p ⟨$⟩ UpperBounded.α uh a ≈ᴸ UpperBounded.α ug a
  α-image ug uh a = from-image (onto {G.α a})
    where
    module G = UpperBounded ug
    module H = UpperBounded uh

    upper : p ⟨$⟩ H.α a ≤ᴸ G.α a
    upper = G.α-greatest a (p ⟨$⟩ H.α a) (≤-respˡ-≈ (factors (H.α a)) (H.α-below a))

    from-image : Image p ∋ G.α a → p ⟨$⟩ H.α a ≈ᴸ G.α a
    from-image (Image_∋_.eq u αa≈pu) = ≤ᴸ-antisym upper lower
      where
      lower : G.α a ≤ᴸ p ⟨$⟩ H.α a
      lower = ≤ᴸ-respˡ-≈ (symᴸ αa≈pu) (hom-preserves-≤ 𝑲 𝑳 π (H.α-greatest a u
                (≤-respˡ-≈ (sym (trans (factors u) (cong gᶠ (symᴸ αa≈pu)))) (G.α-below a))))
```
