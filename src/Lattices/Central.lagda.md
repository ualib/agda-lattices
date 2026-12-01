---
layout: default
file: "src/Lattices/Central.lagda.md"
title: "Lattices.Central module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Neutral and central elements, and direct decompositions

This is the [Lattices.Central][] module of the [agda-lattices][] library.

An element of a lattice is *central* when it is neutral and has a complement,
and the central elements of a bounded lattice are exactly the elements along
which it decomposes as a direct product of two lattices ([Grätzer (1998)][],
Chapter III, Theorem 4.1).  This is a barrel module: it declares nothing of its
own and re-exports the two modules of that theory.

### Guide to the submodules of <span class="AgdaModule">Lattices.Central</span>

+  [Lattices.Central.Basic][]: neutral, complemented and central elements and
   directly indecomposable lattices on any lattice, the consequences of the
   median identity (Grätzer's Theorem 2.4, (i) implies (ii)), their invariance
   under equality and isomorphism, and their decisions in a finite lattice;
+  [Lattices.Central.Decomposition][]: a bounded lattice is the product of the
   intervals `[0, c]` and `[c, 1]` for each central `c`, and conversely the
   element `(1, 0)` of a product of two bounded lattices is central
   ([Birkhoff (1948)][], Chapter II, Theorem 10 and its corollary), so that a
   bounded lattice is directly indecomposable exactly when it is nontrivial and
   has no decomposition into two nontrivial factors.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Central where

open import Lattices.Central.Basic          public
open import Lattices.Central.Decomposition  public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Central]: Lattices.Central.html
[Lattices.Central.Basic]: Lattices.Central.Basic.html
[Lattices.Central.Decomposition]: Lattices.Central.Decomposition.html
[Birkhoff (1948)]: https://bookstore.ams.org/coll-25
[Grätzer (1998)]: https://doi.org/10.1007/978-3-0348-7633-9
