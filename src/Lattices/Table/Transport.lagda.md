---
layout: default
file: "src/Lattices/Table/Transport.lagda.md"
title: "Lattices.Table.Transport module"
date: "2026-11-01"
author: "the agda-algebras development team"
---

### A finite lattice as a table lattice

This is the [Lattices.Table.Transport][] module of the [agda-lattices][] library.

The finite theory of this library is proved on the table lattices of
[Lattices.Table][]: a carrier `Fin n`, two operation tables and the eight
lattice laws, with propositional equality as the lattice's equality.  A theorem
about every finite lattice, stated for a `Lattice`{.AgdaFunction} with a
`FiniteAlgebra`{.AgdaRecord} of its algebra ([Setoid.Algebras.Finite][]: a
decidable equality and an enumeration that hits every element, possibly more
than once), reaches the theory of table lattices through this module, which
supplies the following.

+  **A transport** (`Transport`{.AgdaModule}): a lattice `𝑳` with codes, a map
   `enc` from `Fin k` to the carrier and a map `dec` back that respects the
   equality, with `enc (dec u) ≈ u` and `dec (enc a) ≡ a`, gives lattice tables
   on `Fin k` (`laws`{.AgdaFunction}) whose table lattice embeds in `𝑳`
   (`embedding`{.AgdaFunction}), so that semidistributivity and (W) pass to it
   (`transport-SD`{.AgdaFunction}, `transport-W`{.AgdaFunction}); and `𝑳`
   embeds in its table lattice in turn (`coembedding`{.AgdaFunction}), so that
   the two are isomorphic and a property that passes to sublattices passes
   either way.
+  **The codes of a list without repetition** (`Codes`{.AgdaModule}): a list of
   the elements of `𝑳` with no two entries equal and with every element in it
   codes `𝑳` by positions, with the three laws the transport needs.
+  **The table form of a finite lattice** (`TableForm`{.AgdaRecord},
   `tableForm`{.AgdaFunction}): the enumeration of a
   `FiniteAlgebra`{.AgdaRecord}, deduplicated by the standard library's
   `deduplicate`{.AgdaFunction}, is such a list (`elements`{.AgdaFunction}); so
   a finite lattice is empty, or it has a table lattice on `Fin (suc n)` that
   embeds in it and that it embeds in.  The empty lattice is the one finite
   lattice the table lattices of [Lattices.Bounded.Finite][] do not cover,
   since their theory wants an element.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Table.Transport where

open import Agda.Primitive  using () renaming ( Set to Type )

-- Imports from agda-stdlib -------------------------------------------------------
open import Data.Empty                                 using  ( ⊥ ; ⊥-elim )
open import Data.Fin.Base                              using  ( Fin ; zero ; suc )
open import Data.Fin.Patterns                          using  ( 0F ; 1F )
open import Data.List.Base                             using  ( List ; [] ; _∷_ ; length
                                                              ; lookup ; tabulate
                                                              ; deduplicate )
open import Data.List.Membership.Setoid.Properties     using  ( ∈-resp-≈ ; ∈-tabulate⁺
                                                              ; ∈-deduplicate⁺ ; ∈-lookup )
open import Data.List.Relation.Unary.AllPairs          using  ( _∷_ )
open import Data.List.Relation.Unary.Any               using  ( here ; there ; index )
open import Data.List.Relation.Unary.Any.Properties    using  ( lookup-index ; ¬Any[] )
open import Data.List.Relation.Unary.Unique.Setoid     using  ( Unique )
open import Data.List.Relation.Unary.Unique.Setoid.Properties
                                                       using  ( Unique[x∷xs]⇒x∉xs )
open import Data.List.Relation.Unary.Unique.DecSetoid.Properties
                                                       using  ( deduplicate-! )
open import Data.Nat.Base                              using  ( ℕ ; suc )
open import Data.Product                               using  ( _,_ ; proj₁ ; proj₂ )
open import Data.Sum.Base                              using  ( _⊎_ ; inj₁ ; inj₂ )
open import Function                                   using  ( Func )
open import Level                                      using  ( Level ; _⊔_ ; 0ℓ )
open import Relation.Binary                            using  ( Setoid ; DecSetoid )
open import Relation.Binary.PropositionalEquality      using  ( _≡_ ; refl ; sym ; trans ; cong )

import Data.List.Membership.Setoid as Membership
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

-- Imports from agda-algebras ---------------------------------------------------
open import Classical.Signatures.Lattice        using ( ∧-Op ; ∨-Op )
open import Classical.Structures.Interpret      using ( interp-cong )
open import Classical.Structures.Lattice.Basic  using ( Lattice ; module Lattice-Op )
open import Setoid.Algebras.Basic               using ( 𝔻[_] ; 𝕌[_] )
open import Setoid.Algebras.Finite              using ( FiniteAlgebra )
open import Setoid.Homomorphisms.Basic          using ( mkhom ; compatible-map )
open import Setoid.Subalgebras.Basic            using ( _IsSubalgebraOf_ )

-- Imports from agda-lattices -----------------------------------------------------
open import Lattices.Semidistributive.Basic  using ( IsSemidistributive ; IsSemidistributive-S-invar
                                             ; SatisfiesW ; SatisfiesW-S-invar )
open import Lattices.Table.Basic       using ( LatticeTableLaws ; tableLattice ; tableHom )

private variable α ρ : Level
```
-->

#### Lattice tables from a lattice with codes

Each table entry decodes the operation of `𝑳` applied to the encoded arguments,
and each law of the tables is the law of `𝑳` under `dec`, with `enc (dec u) ≈ u`
to pass through the inner decoding and `dec (enc a) ≡ a` for the laws whose right
side is a variable.  The laws are `opaque`: nothing computes with them.

The encoding is a homomorphism out of the table lattice
(`tableHom`{.AgdaFunction} of [Lattices.Table][]), injective since `dec`
retracts it (`embedding`{.AgdaFunction}).  The decoding is a homomorphism into
the table lattice, since the decoding of an operation of `𝑳` is the table entry
at the decodings, the arguments being equal to their decodings encoded; and it
is injective, since `enc` retracts it up to the equality of `𝑳`
(`coembedding`{.AgdaFunction}).

```agda
module Transport
  {k : ℕ}
  (𝓛@(𝑳 , _) : Lattice α ρ)
  (enc : Fin k → 𝕌[ 𝑳 ])
  (dec : 𝕌[ 𝑳 ] → Fin k)
  (dec-cong : ∀ {u v} → Setoid._≈_ 𝔻[ 𝑳 ] u v → dec u ≡ dec v)
  (enc-dec : ∀ u → Setoid._≈_ 𝔻[ 𝑳 ] (enc (dec u)) u)
  (dec-enc : ∀ a → dec (enc a) ≡ a) where

  open Lattice-Op 𝓛 using  ( _∧_ ; _∨_ ; ∧-cong ; ∨-cong ; ∧-assoc-law ; ∧-comm-law
                           ; ∧-idem-law ; ∨-assoc-law ; ∨-comm-law ; ∨-idem-law
                           ; absorbˡ-law ; absorbʳ-law )

  open Setoid 𝔻[ 𝑳 ]  using ( _≈_ )
                             renaming  ( refl to ≈-refl ; sym to ≈-sym
                                       ; trans to ≈-trans
                                       ; reflexive to ≈-reflexive )
  open SetoidReasoning 𝔻[ 𝑳 ]

  -- The tables: decode the operation applied to the encoded arguments.
  _∧ᵗ_ _∨ᵗ_ : Fin k → Fin k → Fin k
  a ∧ᵗ b = dec (enc a ∧ enc b)
  a ∨ᵗ b = dec (enc a ∨ enc b)

  -- The laws are opaque: nothing computes with them.
  opaque
    laws : LatticeTableLaws _∧ᵗ_ _∨ᵗ_
    laws =  (λ a b c → dec-cong (begin
               enc (a ∧ᵗ b) ∧ enc c        ≈⟨ ∧-cong (enc-dec _) ≈-refl ⟩
               enc a ∧ enc b ∧ enc c       ≈⟨ ∧-assoc-law ⟩
               enc a ∧ (enc b ∧ enc c)     ≈⟨ ∧-cong ≈-refl (≈-sym (enc-dec _)) ⟩
               enc a ∧ enc (b ∧ᵗ c)        ∎)) ,
            (λ a b → dec-cong ∧-comm-law) ,
            (λ a → trans (dec-cong ∧-idem-law) (dec-enc a)) ,
            (λ a b c → dec-cong (begin
               enc (a ∨ᵗ b) ∨ enc c        ≈⟨ ∨-cong (enc-dec _) ≈-refl ⟩
               enc a ∨ enc b ∨ enc c       ≈⟨ ∨-assoc-law ⟩
               enc a ∨ (enc b ∨ enc c)     ≈⟨ ∨-cong ≈-refl (≈-sym (enc-dec _)) ⟩
               enc a ∨ enc (b ∨ᵗ c)        ∎)) ,
            (λ a b → dec-cong ∨-comm-law) ,
            (λ a → trans (dec-cong ∨-idem-law) (dec-enc a)) ,
            (λ a b → trans  (dec-cong (≈-trans (∧-cong ≈-refl (enc-dec _)) absorbˡ-law))
                            (dec-enc a)) ,
            (λ a b → trans  (dec-cong (≈-trans (∨-cong (enc-dec _) ≈-refl) absorbʳ-law))
                            (dec-enc a))

  -- The encoding embeds the table lattice in 𝑳.
  embedding : proj₁ (tableLattice _∧ᵗ_ _∨ᵗ_ laws) IsSubalgebraOf 𝑳
  embedding =  tableHom laws 𝓛 enc (λ a b → enc-dec _) (λ a b → enc-dec _) ,
               λ {a} {b} e → trans (sym (dec-enc a)) (trans (dec-cong e) (dec-enc b))

  -- Semidistributivity and (W) pass from 𝑳 to the table lattice.
  transport-SD : IsSemidistributive 𝓛 → IsSemidistributive (tableLattice _∧ᵗ_ _∨ᵗ_ laws)
  transport-SD = IsSemidistributive-S-invar (tableLattice _∧ᵗ_ _∨ᵗ_ laws) 𝓛 embedding

  transport-W : SatisfiesW 𝓛 → SatisfiesW (tableLattice _∧ᵗ_ _∨ᵗ_ laws)
  transport-W = SatisfiesW-S-invar (tableLattice _∧ᵗ_ _∨ᵗ_ laws) 𝓛 embedding

  -- The decoding embeds 𝑳 in the table lattice.
  coembedding : 𝑳 IsSubalgebraOf proj₁ (tableLattice _∧ᵗ_ _∨ᵗ_ laws)
  coembedding = mkhom 𝑳 (tableLattice _∧ᵗ_ _∨ᵗ_ laws .proj₁) decode compatible , injective
    where
    decode : Func 𝔻[ 𝑳 ] 𝔻[ proj₁ (tableLattice _∧ᵗ_ _∨ᵗ_ laws) ]
    decode = record { to = dec ; cong = dec-cong }

    -- Decoding an operation of 𝑳 is the table entry at the decodings.
    compatible : compatible-map 𝑳 (tableLattice _∧ᵗ_ _∨ᵗ_ laws .proj₁) decode
    compatible {∧-Op} {a} =
      dec-cong ( interp-cong 𝑳 ∧-Op λ  { 0F → ≈-sym (enc-dec (a 0F))
                                       ; 1F → ≈-sym (enc-dec (a 1F)) } )
    compatible {∨-Op} {a} =
      dec-cong ( interp-cong 𝑳 ∨-Op λ  { 0F → ≈-sym (enc-dec (a 0F))
                                       ; 1F → ≈-sym (enc-dec (a 1F)) })

    -- Elements with one code are equal: each is its code encoded.
    injective : ∀ {a b} → dec a ≡ dec b → a ≈ b
    injective {a} {b} e = ≈-trans  (≈-sym (enc-dec a))
                                   (≈-trans (≈-reflexive (cong enc e)) (enc-dec b))
```

#### The codes of a list without repetition

A list `xs` of elements of `𝑳` with no two entries equal (`Unique`, the
standard library's `AllPairs` of inequality) and with every element in it codes
`𝑳` by positions: the code of `a` is the index of its membership proof, and the
element of a code is the entry at that position (`lookup`).  The element of the
code of `a` is `a` (`lookup-index` of the standard library).  Since the list has
no repetition, the index of a membership proof depends only on the element, up
to the equality of `𝑳` (`unique-index`{.AgdaFunction}): two proofs with equal
elements are both at the head, or both past it, since an element at the head
and in the tail would repeat; so `code` respects the equality, and the code of
the element at a position is that position, the index of the membership proof
that `∈-lookup` builds being the position (`index-lookup`{.AgdaFunction}).

```agda
module Codes (𝓛@(𝑳 , _) : Lattice α ρ) where
  open Membership 𝔻[ 𝑳 ] using ( _∈_ )
  open Setoid 𝔻[ 𝑳 ]  using ( _≈_ )
                      renaming ( refl to ≈-refl ; sym to ≈-sym ; trans to ≈-trans )

  -- In a list without repetition, the index of a membership proof depends only on the element.
  unique-index : ∀ {xs} → Unique 𝔻[ 𝑳 ] xs → ∀ {a b} (a∈ : a ∈ xs) (b∈ : b ∈ xs) → a ≈ b
               → index a∈ ≡ index b∈
  unique-index (_ ∷ _)    (here _)    (here _)    _    = refl
  unique-index u@(_ ∷ _)  (here a≈x)  (there b∈)  a≈b  =
    ⊥-elim (Unique[x∷xs]⇒x∉xs 𝔻[ 𝑳 ] u (∈-resp-≈ 𝔻[ 𝑳 ] (≈-trans (≈-sym a≈b) a≈x) b∈))
  unique-index u@(_ ∷ _)  (there a∈)  (here b≈x)  a≈b  =
    ⊥-elim (Unique[x∷xs]⇒x∉xs 𝔻[ 𝑳 ] u (∈-resp-≈ 𝔻[ 𝑳 ] (≈-trans a≈b b≈x) a∈))
  unique-index (_ ∷ u)    (there a∈)  (there b∈)  a≈b  = cong suc (unique-index u a∈ b∈ a≈b)

  -- The membership proof of the entry at a position has that position as its index.
  index-lookup : ∀ xs (i : Fin (length xs)) → index (∈-lookup 𝔻[ 𝑳 ] xs i) ≡ i
  index-lookup (x ∷ xs) zero     = refl
  index-lookup (x ∷ xs) (suc i)  = cong suc (index-lookup xs i)

  module OfList (xs : List 𝕌[ 𝑳 ]) (unique : Unique 𝔻[ 𝑳 ] xs) (all∈ : ∀ a → a ∈ xs) where

    -- The code of an element is its position in the list; the element of a code
    -- is the entry there.
    code : 𝕌[ 𝑳 ] → Fin (length xs)
    code a = index (all∈ a)

    element : Fin (length xs) → 𝕌[ 𝑳 ]
    element = lookup xs

    -- The three laws of a coding.
    code-cong : ∀ {a b} → a ≈ b → code a ≡ code b
    code-cong {a} {b} a≈b = unique-index unique (all∈ a) (all∈ b) a≈b

    element-code : ∀ a → element (code a) ≈ a
    element-code a = ≈-sym (lookup-index (all∈ a))

    code-element : ∀ c → code (element c) ≡ c
    code-element c =
      trans  (unique-index unique (all∈ (element c)) (∈-lookup 𝔻[ 𝑳 ] xs c) ≈-refl)
             (index-lookup xs c)

    open Transport 𝓛 element code code-cong element-code code-element public
```

#### The table form of a finite lattice

A finite lattice is empty, or it is isomorphic to a table lattice on
`Fin (suc n)`: the record `TableForm`{.AgdaRecord} carries the tables, their
laws, and the two embeddings.  The list is the enumeration of the
`FiniteAlgebra`{.AgdaRecord}, deduplicated: the standard library proves the
result without repetition (`deduplicate-!`) and membership in it from
membership in the enumeration (`∈-deduplicate⁺`), which every element has
(`∈-tabulate⁺`).  An empty list makes the lattice empty, since every element
is in it; a list with a head has length `suc n` for `n` the length of its tail.

```agda
-- A table lattice on Fin (suc n) isomorphic to 𝑳: it embeds in 𝑳, and 𝑳 embeds in it.
record TableForm (𝑳 : Lattice α ρ) : Type (α ⊔ ρ) where
  field
    n            : ℕ
    _∧ᵗ_ _∨ᵗ_    : Fin (suc n) → Fin (suc n) → Fin (suc n)
    laws         : LatticeTableLaws _∧ᵗ_ _∨ᵗ_
    embedding    : proj₁ (tableLattice _∧ᵗ_ _∨ᵗ_ laws) IsSubalgebraOf proj₁ 𝑳
    coembedding  : proj₁ 𝑳 IsSubalgebraOf proj₁ (tableLattice _∧ᵗ_ _∨ᵗ_ laws)

  table : Lattice 0ℓ 0ℓ
  table = tableLattice _∧ᵗ_ _∨ᵗ_ laws

module _ (𝓛@(𝑳 , _) : Lattice α ρ) (𝑭 : FiniteAlgebra 𝑳) where
  open FiniteAlgebra 𝑭     using ( _≟_ ; enum ; enum-sur )
  open Setoid 𝔻[ 𝑳 ]       using ( _≈_ ; isEquivalence )
                           renaming ( sym to ≈-sym ; trans to ≈-trans )
  open Membership 𝔻[ 𝑳 ]   using ( _∈_ )

  private
    DS : DecSetoid α ρ
    DS = record { isDecEquivalence = record { isEquivalence = isEquivalence ; _≟_ = _≟_ } }

  -- The elements of 𝑳, each once: the enumeration, deduplicated.
  elements : List 𝕌[ 𝑳 ]
  elements = deduplicate _≟_ (tabulate enum)

  elements-unique : Unique 𝔻[ 𝑳 ] elements
  elements-unique = deduplicate-! DS (tabulate enum)

  ∈elements : ∀ a → a ∈ elements
  ∈elements a =
    ∈-deduplicate⁺  𝔻[ 𝑳 ] _≟_ (λ z≈y x≈y → ≈-trans x≈y (≈-sym z≈y))
                    (∈-resp-≈ 𝔻[ 𝑳 ]  (proj₂ (enum-sur a))
                                      (∈-tabulate⁺ 𝔻[ 𝑳 ] (proj₁ (enum-sur a))))

  -- A finite lattice is empty or has a table form.
  tableForm : (𝕌[ 𝑳 ] → ⊥) ⊎ TableForm 𝓛
  tableForm = from elements elements-unique ∈elements
    where
    from : (xs : List 𝕌[ 𝑳 ]) → Unique 𝔻[ 𝑳 ] xs
      → (∀ a → a ∈ xs) → (𝕌[ 𝑳 ] → ⊥) ⊎ TableForm 𝓛
    from []        _       all∈  = inj₁ λ a → ¬Any[] (all∈ a)
    from (x ∷ xs)  unique  all∈  = inj₂ (record
      { n = length xs ; _∧ᵗ_ = C._∧ᵗ_ ; _∨ᵗ_ = C._∨ᵗ_ ; laws = C.laws
      ; embedding = C.embedding ; coembedding = C.coembedding })
      where module C = Codes.OfList 𝓛 (x ∷ xs) unique all∈
```

The module checks in under a second of its own.
