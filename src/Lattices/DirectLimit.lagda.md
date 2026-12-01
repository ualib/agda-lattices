---
layout: default
file: "src/Lattices/DirectLimit.lagda.md"
title: "Lattices.DirectLimit module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Direct limits of sequences of lattices

This is the [Lattices.DirectLimit][] module of the [agda-lattices][] library.

A sequence of lattices and homomorphisms `L₀ → L₁ → L₂ → ⋯` has a direct
limit, built as for sets with the operations computed at a common stage
([Bergman (2015)][], Chapter 8), and the union of an ascending chain of
sublattices is the direct limit of its inclusions.  This is a barrel module: it
declares nothing of its own and re-exports the two modules that prove these
facts.

### Guide to the submodules of <span class="AgdaModule">Lattices.DirectLimit</span>

+  [Lattices.DirectLimit.Basic][]: the transition maps between stages, the
   limit lattice `DirectLimit`{.AgdaFunction}, its canonical homomorphisms and
   its universal property, and for a sequence of embeddings the canonical maps
   as embeddings and equality in the limit read at any common later stage;
+  [Lattices.DirectLimit.Union][]: the union of an ascending chain of
   sublattices as the direct limit of the inclusions, for a chain of
   subuniverses, for the ranges of a cocone of embeddings, and for a chain of
   embeddings whose ranges ascend.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.DirectLimit where

open import Lattices.DirectLimit.Basic  public
open import Lattices.DirectLimit.Union  public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.DirectLimit]: Lattices.DirectLimit.html
[Lattices.DirectLimit.Basic]: Lattices.DirectLimit.Basic.html
[Lattices.DirectLimit.Union]: Lattices.DirectLimit.Union.html
[Bergman (2015)]: https://doi.org/10.1007/978-3-319-11478-1
