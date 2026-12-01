---
layout: default
file: "src/Lattices/Modular.lagda.md"
title: "Lattices.Modular module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Modular and distributive lattices

This is the [Lattices.Modular][] module of the [agda-lattices][] library.

A lattice is *modular* if `x ≤ z` implies `x ∨ (y ∧ z) = (x ∨ y) ∧ z`, and
*distributive* if `x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z)`.  The two classical
criteria by forbidden sublattices, Dedekind's for the pentagon `N₅` and
Birkhoff's for the diamond `M₃`, together make the M₃-N₅ theorem ([Davey and
Priestley (2002)][], Theorem 4.10).  This is a barrel module: it declares
nothing of its own and re-exports the modules of that theory.

### Guide to the submodules of <span class="AgdaModule">Lattices.Modular</span>

+  [Lattices.Modular.Basic][]: the modular and distributive laws as predicates
   on any lattice (`IsModular`{.AgdaFunction}, `IsDistributive`{.AgdaFunction}),
   their failures as witnesses, their invariance under sublattices and
   isomorphisms, and their decisions on a finite lattice;
+  [Lattices.Modular.Dedekind][]: a lattice is modular if and only if it has no
   pentagon, constructively, with a pentagon built from any failure of the
   modular law;
+  [Lattices.Modular.Birkhoff][]: a modular lattice is distributive if and only
   if it has no diamond, with a diamond built from any failure of
   distributivity, and the M₃-N₅ theorem for a lattice with decidable
   equality;
+  [Lattices.Modular.Ladder][]: in a modular lattice the ladder over `a`, `b`
   and `w` (`Aₖ₊₁ = w ∧ (a ∨ Bₖ)`, `Bₖ₊₁ = w ∧ (b ∨ Aₖ)`) stops at its first
   rung, and in a distributive lattice at `w ∧ (a ∨ b)`.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Modular where

open import Lattices.Modular.Basic     public
open import Lattices.Modular.Birkhoff  public
open import Lattices.Modular.Dedekind  public
open import Lattices.Modular.Ladder    public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Modular]: Lattices.Modular.html
[Lattices.Modular.Basic]: Lattices.Modular.Basic.html
[Lattices.Modular.Birkhoff]: Lattices.Modular.Birkhoff.html
[Lattices.Modular.Dedekind]: Lattices.Modular.Dedekind.html
[Lattices.Modular.Ladder]: Lattices.Modular.Ladder.html
[Davey and Priestley (2002)]: https://doi.org/10.1017/CBO9780511809088
