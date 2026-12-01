---
layout: default
file: "src/Lattices/Nation/Theorem.lagda.md"
title: "Lattices.Nation.Theorem module"
date: "2026-11-01"
author: "the agda-algebras development team"
---

### Nation's theorem: a finite semidistributive lattice with (W) embeds in `FL(3)`

This is the [Lattices.Nation.Theorem][] module of the [agda-lattices][] library.

Nation's theorem ([Freese, Ježek, and Nation (1995)][], Theorem 5.55) says that
a finite lattice is a sublattice of a free lattice if and only if it is
semidistributive and satisfies Whitman's condition (W).  [Lattices.Nation][]
states its hard direction as the record `NationsTheorem`{.AgdaRecord}, which a
development that uses the theorem takes as a parameter, and proves the easy
direction.  This module proves the hard direction and inhabits the record
(`nations-theorem`{.AgdaFunction}), so that every theorem stated under the
record holds outright.

The proof is the book's, Lemma 5.35 combined with Lemma 5.54, read for a finite
lattice; an *S-lattice* is a finite semidistributive lattice satisfying (W).

+  **Lemma 5.54**: an S-lattice contains no C-cycle.  This is Nation's
   argument, Lemmas 5.36 to 5.53 (pp. 111 to 125), proved on table lattices in
   [Lattices.Nation.Lemma554][] and the modules it rests on.
+  **Lemma 5.35, (4) ⇒ (3)**: an S-lattice with no C-cycle is bounded, by
   Corollary 2.65 ([Lattices.Nation.Bounded][]); `bounded`{.AgdaFunction} of
   [Lattices.Nation.Lemma554][] has both steps.
+  **Lemma 5.35, (3) ⇒ (2)**: a finite bounded lattice satisfying (W) is a
   sublattice of a free lattice, the finite case of Kostinsky's theorem
   ([Lattices.Kostinsky.Finite][]), of `FL(n)` for `n` the number of elements,
   and so of `FL(3)` by Theorem 1.28 ([Lattices.Free.Countable][]).
   `table-S×W→embedsFL3`{.AgdaFunction} chains the three steps for a table
   lattice.
+  **The transport**: a finite lattice, given by a `FiniteAlgebra`{.AgdaRecord}
   of its algebra, is empty or isomorphic to a table lattice
   ([Lattices.Table.Transport][]).  Semidistributivity and (W) pass to the table
   lattice along one embedding, and the embedding of the table lattice into
   `FL(3)` composes with the other.  The empty lattice embeds in `FL(0)`, and
   so in `FL(3)`.  `S×W→embedsFL3`{.AgdaFunction} is the hard direction for a
   finite lattice at any universe levels, and the record is inhabited at every
   level.

With the easy direction, Theorem 5.55 is the characterization
`S×W⇔embedsFL3`{.AgdaFunction} of [Lattices.Nation][] with the record supplied:
a finite lattice embeds in `FL(3)` if and only if it is semidistributive and
satisfies (W).  `FJN-5·55`{.AgdaRecord} is one definition whose type is that
statement, in the form of [Lattices.Free.FJN][], and
`fjn-5·55`{.AgdaFunction} inhabits it.  The book says "a sublattice of a free
lattice" where the record says `FL(3)`; for a finite lattice the two readings
are equivalent, as [Lattices.Nation][] explains, and the one here is the
stronger.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Nation.Theorem where

open import Agda.Primitive  using ( Setω )

-- Imports from agda-stdlib -------------------------------------------------------
open import Data.Empty      using ( ⊥ )
open import Data.Fin.Base   using ( Fin )
open import Data.Nat.Base   using ( ℕ ; suc )
open import Data.Product    using ( _×_ ; proj₁ ; _,_ )
open import Data.Sum.Base   using ( _⊎_ ; inj₁ ; inj₂ )
open import Function        using ( _⇔_ )
open import Level           using ( Level ; 0ℓ )

-- Imports from agda-algebras -----------------------------------------------------
open import Classical.Structures.Lattice.Basic  using ( Lattice )
open import Setoid.Algebras.Basic               using ( 𝕌[_] )
open import Setoid.Algebras.Finite              using ( FiniteAlgebra )

-- Imports from agda-lattices -----------------------------------------------------
open import Lattices.Free.Countable    using  ( finite-embedding )
open import Lattices.Free.Universal    using  ( FL )
open import Lattices.Kostinsky.Finite  using  ( Embeds-trans ; empty-embeds
                                              ; table-embedsFL3 )
open import Lattices.Nation.Basic      using  ( Embeds ; NationsTheorem
                                              ; S×W⇔embedsFL3 )
open import Lattices.Nation.Lemma554   using  ( module Lemma554 )
open import Lattices.Semidistributive.Basic  using  ( IsSemidistributive ; SatisfiesW
                                              ; IsSemidistributive-S-invar
                                              ; SatisfiesW-S-invar )
open import Lattices.Table.Basic       using  ( LatticeTableLaws ; tableLattice )
open import Lattices.Table.Transport   using  ( TableForm ; tableForm )

private variable α ρ : Level
```
-->

#### Table lattices: Lemma 5.35, (4) ⇒ (3) ⇒ (2), with Lemma 5.54

A table lattice with both semidistributive laws and (W) has no C-cycle and is
bounded (`bounded`{.AgdaFunction} of [Lattices.Nation.Lemma554][]), and a
bounded table lattice with (W) embeds in `FL(3)`
(`table-embedsFL3`{.AgdaFunction} of [Lattices.Kostinsky.Finite][]).

```agda
module _
  {n : ℕ}
  {_∧_ _∨_ : Fin (suc n) → Fin (suc n) → Fin (suc n)}
  (laws : LatticeTableLaws _∧_ _∨_)
  where

  private
    T : Lattice 0ℓ 0ℓ
    T = tableLattice _∧_ _∨_ laws

  -- A table lattice with both semidistributive laws and (W) embeds in FL(3).
  table-S×W→embedsFL3 : IsSemidistributive T → SatisfiesW T → Embeds T (FL (Fin 3))
  table-S×W→embedsFL3 sd w = table-embedsFL3 laws (Lemma554.bounded laws sd w) w
```

#### Finite lattices: the hard direction, and the record

A finite lattice is empty or has a table form.  The empty lattice embeds in
`FL(0)`, and `FL(0)` in `FL(3)`.  Otherwise the lattice embeds in its table
lattice, which inherits semidistributivity and (W) along the other embedding,
and that table lattice embeds in `FL(3)`.

```agda
module _ (𝓚@(𝑲 , _) : Lattice α ρ) (𝑭 : FiniteAlgebra 𝑲) where

  -- The hard direction of Theorem 5.55: a finite semidistributive lattice
  -- with (W) embeds in FL(3).
  S×W→embedsFL3 : IsSemidistributive 𝓚 → SatisfiesW 𝓚 → Embeds 𝓚 (FL (Fin 3))
  S×W→embedsFL3 sd w = from (tableForm 𝓚 𝑭)
    where
    from : (𝕌[ 𝑲 ] → ⊥) ⊎ TableForm 𝓚 → Embeds 𝓚 (FL (Fin 3))
    from (inj₁ empty) = Embeds-trans  𝓚 {𝑴 = FL (Fin 0)} {𝑵 = FL (Fin 3)}
                                      (empty-embeds 𝓚 empty) (finite-embedding 0)
    from (inj₂ form)   =
      Embeds-trans 𝓚 {𝑴 = table} {𝑵 = FL (Fin 3)} coembedding
        (table-S×W→embedsFL3 laws  (IsSemidistributive-S-invar table 𝓚 embedding sd)
                                   (SatisfiesW-S-invar table 𝓚 embedding w))
      where open TableForm form

-- The record of Lattices.Nation, inhabited at every level.
nations-theorem : NationsTheorem α ρ
nations-theorem = record { embed = S×W→embedsFL3 }
```

#### The statement of Theorem 5.55

Theorem 5.55: a finite lattice is a sublattice of a free lattice if and only if
it is semidistributive and satisfies (W); here the free lattice is `FL(3)`, and
the finite lattice is any lattice with a `FiniteAlgebra`{.AgdaRecord} of its
algebra, at any universe levels.

```agda
-- FJN Theorem 5.55: a finite lattice embeds in FL(3) if and only if it is
-- semidistributive and satisfies (W).
record FJN-5·55 : Setω where
  field
    part-1 :  ∀ {α ρ} (𝑲 : Lattice α ρ) → FiniteAlgebra (𝑲 .proj₁)
              → (IsSemidistributive 𝑲 × SatisfiesW 𝑲) ⇔ Embeds 𝑲 (FL (Fin 3))

fjn-5·55 : FJN-5·55
fjn-5·55 = record { part-1 = S×W⇔embedsFL3 nations-theorem }
```

The module checks in under a second of its own, with the interfaces of its
imports built; its imports reach every module of the proof.
