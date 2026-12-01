---
layout: default
file: "src/Lattices/Kostinsky.lagda.md"
title: "Lattices.Kostinsky module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Kostinsky's theorem: the finitely generated sublattices of free lattices

This is the [Lattices.Kostinsky][] module of the [agda-lattices][] library.

For a finitely generated lattice `L`, the following are equivalent: `L` is
projective; `L` is a sublattice of a free lattice; and `L` is bounded and
satisfies Whitman's condition (W).  This is Kostinsky's theorem ("Projective
lattices and bounded homomorphisms", *Pacific J. Math.* 40 (1972), Theorems
3.3 and 3.4), which [Freese, Ježek, and Nation (1995)][] state as Corollaries
5.9 and 5.10.  This is a barrel module: it declares nothing of its own and
re-exports the theorem and its finite case.

### Guide to the submodules of <span class="AgdaModule">Lattices.Kostinsky</span>

+  [Lattices.Kostinsky.Basic][]: the theorem with Kostinsky's own proofs, for a
   lattice presented by an epimorphism from `FL(n)` with its least and
   greatest preimages: the hard direction for any set of generators, the easy
   direction, and the equivalences, for any epimorphism and for a quotient of
   `FL(n)` by any congruence;
+  [Lattices.Kostinsky.Finite][]: the finite case, Lemma 5.35, (3) implies (2):
   a finite bounded lattice satisfying (W) is a sublattice of a free lattice,
   for a lattice with a finite enumeration and for a table lattice.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Kostinsky where

open import Lattices.Kostinsky.Basic   public
open import Lattices.Kostinsky.Finite  public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Kostinsky]: Lattices.Kostinsky.html
[Lattices.Kostinsky.Basic]: Lattices.Kostinsky.Basic.html
[Lattices.Kostinsky.Finite]: Lattices.Kostinsky.Finite.html
[Freese, Ježek, and Nation (1995)]: https://doi.org/10.1090/surv/042
