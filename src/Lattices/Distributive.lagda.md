---
layout: default
file: "src/Lattices/Distributive.lagda.md"
title: "Lattices.Distributive module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Distributive lattices as a structure

This is the [Lattices.Distributive][] module of the [agda-lattices][] library.

A distributive lattice is an algebra over the lattice signature that satisfies
the eight lattice equations and the two distributive laws: an equation-only
extension of the lattices of agda-algebras.  (The distributive law as a
*predicate* on a given lattice is `IsDistributive`{.AgdaFunction} of
[Lattices.Modular][].)  This is a barrel module: it declares nothing of its own
and re-exports the modules of the structure.

### Guide to the submodules of <span class="AgdaModule">Lattices.Distributive</span>

+  [Lattices.Distributive.Basic][]: the structure
   `DistributiveLattice`{.AgdaFunction}, its forgetful map to lattices, the
   inherited operations and laws, the four distributive laws in curried form,
   and the passage between the structure and the predicate
   `IsDistributive`{.AgdaFunction};
+  [Lattices.Distributive.Bundle][]: the bridge to the standard library's
   `DistributiveLattice`{.AgdaRecord} bundle;
+  [Lattices.Distributive.Theory][]: the equational theory
   `Th-DistributiveLattice`{.AgdaFunction}, the lattice theory with the two
   distributive laws in left form.

One module is left out, since its two names would be ambiguous here:
[Lattices.Distributive.Small][], the structure at the level `0ℓ`, whose
`DistributiveLattice`{.AgdaFunction} and `eqsToDistributiveLattice`{.AgdaFunction}
specialize the general ones of the same names.  Import it by name.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Distributive where

open import Lattices.Distributive.Basic   public
open import Lattices.Distributive.Bundle  public
open import Lattices.Distributive.Theory  public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Distributive]: Lattices.Distributive.html
[Lattices.Distributive.Basic]: Lattices.Distributive.Basic.html
[Lattices.Distributive.Bundle]: Lattices.Distributive.Bundle.html
[Lattices.Distributive.Small]: Lattices.Distributive.Small.html
[Lattices.Distributive.Theory]: Lattices.Distributive.Theory.html
[Lattices.Modular]: Lattices.Modular.html
