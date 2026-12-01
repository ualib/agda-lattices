---
layout: default
file: "src/Lattices/Semidistributive.lagda.md"
title: "Lattices.Semidistributive module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Semidistributivity and Whitman's condition

This is the [Lattices.Semidistributive][] module of the [agda-lattices][] library.

A lattice is *join semidistributive* if `a ∨ b = a ∨ c` implies
`a ∨ b = a ∨ (b ∧ c)`, *meet semidistributive* if the dual holds, and it
satisfies *Whitman's condition* (W) if `s₁ ∧ s₂ ≤ t₁ ∨ t₂` implies one of
`s₁ ≤ t₁ ∨ t₂`, `s₂ ≤ t₁ ∨ t₂`, `s₁ ∧ s₂ ≤ t₁` and `s₁ ∧ s₂ ≤ t₂`.  Free
lattices satisfy all three ([Freese, Ježek, and Nation (1995)][], Theorems 1.8
and 1.21).  This is a barrel module: it declares nothing of its own and
re-exports the modules that state and prove the laws on any lattice.

### Guide to the submodules of <span class="AgdaModule">Lattices.Semidistributive</span>

+  [Lattices.Semidistributive.Basic][]: the predicates
   `IsJoinSemidistributive`{.AgdaFunction},
   `IsMeetSemidistributive`{.AgdaFunction}, `IsSemidistributive`{.AgdaFunction}
   and `SatisfiesW`{.AgdaFunction} on any lattice, the second half of
   Corollary 1.9, the passage of each condition to sublattices and along
   isomorphisms, and their decisions on a finite lattice;
+  [Lattices.Semidistributive.Criteria][]: each law, and (W), from
   statements about two elements at a time, given the functions that
   witness them, in any lattice;
+  [Lattices.Semidistributive.FiniteJoins][]: Theorem 1.21, the join
   semidistributive law for finite joins, in any lattice.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Semidistributive where

open import Lattices.Semidistributive.Basic        public
open import Lattices.Semidistributive.Criteria     public
open import Lattices.Semidistributive.FiniteJoins  public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Semidistributive]: Lattices.Semidistributive.html
[Lattices.Semidistributive.Basic]: Lattices.Semidistributive.Basic.html
[Lattices.Semidistributive.Criteria]: Lattices.Semidistributive.Criteria.html
[Lattices.Semidistributive.FiniteJoins]: Lattices.Semidistributive.FiniteJoins.html
[Freese, Ježek, and Nation (1995)]: https://doi.org/10.1090/surv/042
