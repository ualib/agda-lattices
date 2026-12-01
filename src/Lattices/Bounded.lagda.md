---
layout: default
file: "src/Lattices/Bounded.lagda.md"
title: "Lattices.Bounded module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Bounded lattices and bounded homomorphisms

This is the [Lattices.Bounded][] module of the [agda-lattices][] library.

A lattice homomorphism is *bounded* when the elements it sends above a given
element have a least member, and those it sends below one a greatest, and a
finitely generated lattice is bounded when some homomorphism onto it from a
free lattice is ([Freese, Ježek, and Nation (1995)][], Chapter II).  This is
a barrel module: it declares nothing of its own and re-exports the modules of
that theory.

### Guide to the submodules of <span class="AgdaModule">Lattices.Bounded</span>

+  [Lattices.Bounded.Homomorphism][]: lower bounded, upper bounded and bounded
   homomorphisms as data, the least and greatest preimages `β` and `α` with
   their laws, and the composition of bounded homomorphisms (Theorem 2.1);
+  [Lattices.Bounded.Covers][]: join covers, refinement, and the sets `D_k(L)`
   of Section II.1 in any lattice, their growth, the joins of elements of
   `D_k`, and in a lattice with (W) their closure under meets
   (Theorem 2.10 (1));
+  [Lattices.Bounded.Preimage][]: Theorem 2.6 and Lemma 2.7, the least
   preimages computed from the sets `D_k` for a homomorphism from `FL(n)` onto
   a lattice with a decided order;
+  [Lattices.Bounded.Sublattice][]: Corollaries 2.15 and 2.16, a finitely
   generated sublattice of a free lattice has `D(L) = L`, and the two readings
   of "bounded" compared;
+  [Lattices.Bounded.Finite][]: join dependency and D-cycles in a finite
   lattice, and lower boundedness as the absence of a D-cycle (the right-hand
   side of Corollary 2.39), decided on the table lattices of
   [Lattices.Table][];
+  [Lattices.Bounded.Epimorphism][]: an epimorphism from a finite lattice onto
   a lattice with a decided order is lower and upper bounded (p. 35, before
   Corollary 2.17), and when `h = g ∘ π` with `π` onto, `π` carries the
   least and greatest preimages under `h` to those under `g`;
+  [Lattices.Bounded.Semidistributive][]: Theorem 2.20, every lower bounded
   homomorphic image of a free lattice is join semidistributive, in general,
   in the forms a finite lattice uses, and dually;
+  [Lattices.Bounded.Day][]: Day's Theorem 2.64, a finite lower bounded
   lattice is bounded exactly when it is meet semidistributive.

One pair of names is hidden here: `Bounded`{.AgdaFunction} and
`UpperBounded`{.AgdaFunction} of [Lattices.Bounded.Finite][], the boundedness
of a table lattice, which share their names with the bounded and upper bounded
homomorphisms of [Lattices.Bounded.Homomorphism][].  The barrel exports the
latter; import [Lattices.Bounded.Finite][] by name for the former.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Bounded where

open import Lattices.Bounded.Covers        public
open import Lattices.Bounded.Day           public
open import Lattices.Bounded.Epimorphism   public
open import Lattices.Bounded.Finite        public
  hiding ( Bounded ; UpperBounded )
open import Lattices.Bounded.Homomorphism  public
open import Lattices.Bounded.Preimage      public
open import Lattices.Bounded.Semidistributive  public
open import Lattices.Bounded.Sublattice    public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Bounded]: Lattices.Bounded.html
[Lattices.Bounded.Covers]: Lattices.Bounded.Covers.html
[Lattices.Bounded.Day]: Lattices.Bounded.Day.html
[Lattices.Bounded.Epimorphism]: Lattices.Bounded.Epimorphism.html
[Lattices.Bounded.Finite]: Lattices.Bounded.Finite.html
[Lattices.Bounded.Homomorphism]: Lattices.Bounded.Homomorphism.html
[Lattices.Bounded.Preimage]: Lattices.Bounded.Preimage.html
[Lattices.Bounded.Semidistributive]: Lattices.Bounded.Semidistributive.html
[Lattices.Bounded.Sublattice]: Lattices.Bounded.Sublattice.html
[Lattices.Table]: Lattices.Table.html
[Freese, Ježek, and Nation (1995)]: https://doi.org/10.1090/surv/042
