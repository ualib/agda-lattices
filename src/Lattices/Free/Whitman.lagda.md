---
layout: default
file: "src/Lattices/Free/Whitman.lagda.md"
title: "Lattices.Free.Whitman module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Whitman's solution to the word problem

This is the [Lattices.Free.Whitman][] module of the [agda-lattices][] library.

In 1941 Whitman showed that the order of a free lattice is decided by a
recursion on pairs of terms ([Freese, Ježek, and Nation (1995)][],
Theorem 1.11).  This is a barrel module: it declares nothing of its own and
re-exports Whitman's rules with their decision procedure, and a second,
polynomial decision of the same relation.

### Guide to the submodules of <span class="AgdaModule">Lattices.Free.Whitman</span>

+  [Lattices.Free.Whitman.Basic][]: Whitman's rules as the inductive relation
   `_≤ʷ_`{.AgdaDatatype} on lattice terms, its decision procedure
   (`Decision`{.AgdaModule}), reflexivity and transitivity, and formal meet and
   join as infimum and supremum;
+  [Lattices.Free.Whitman.Polynomial][]: the same relation decided by a table
   of the pairs of subterms, in time proportional to the product of the two
   ranks (Chapter XI, Section 8).  The barrel re-exports its decision
   (`Decisionᵖ`{.AgdaModule}) and the type of the table's rows
   (`Row`{.AgdaFunction}) only; the table's own constructions (`join`, `meet`,
   `leaf`, `root`, `store`, ...) are names a client would want for its own
   things, and are reached by importing the module.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Free.Whitman where

open import Lattices.Free.Whitman.Basic       public
open import Lattices.Free.Whitman.Polynomial  public
  using ( Row ; module Decisionᵖ )
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Free.Whitman]: Lattices.Free.Whitman.html
[Lattices.Free.Whitman.Basic]: Lattices.Free.Whitman.Basic.html
[Lattices.Free.Whitman.Polynomial]: Lattices.Free.Whitman.Polynomial.html
[Freese, Ježek, and Nation (1995)]: https://doi.org/10.1090/surv/042
