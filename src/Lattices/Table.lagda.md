---
layout: default
file: "src/Lattices/Table.lagda.md"
title: "Lattices.Table module"
date: "2026-11-22"
author: "the agda-lattices development team"
---

### Finite lattices from tables

This is the [Lattices.Table][] module of the [agda-lattices][] library.

A small finite lattice is most easily given by its two operation tables on
`Fin n`, and the library proves its finite theory on such *table lattices*,
whose equality is propositional and whose predicates are decidable.  This is a
barrel module: it declares nothing of its own and re-exports the table
lattices and the transport that brings every finite lattice to one.

### Guide to the submodules of <span class="AgdaModule">Lattices.Table</span>

+  [Lattices.Table.Basic][]: the lattice `tableLattice`{.AgdaFunction} of a
   pair of tables on `Fin n` once the eight lattice equations have been
   checked by a sweep, its structure as a finite algebra, and homomorphisms out
   of it checked on the tables;
+  [Lattices.Table.Transport][]: lattice tables from a lattice with codes, and
   the table form of a finite lattice (`TableForm`{.AgdaRecord}), a table
   lattice isomorphic to it, obtained by deduplicating its enumeration.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Lattices.Table where

open import Lattices.Table.Basic      public
open import Lattices.Table.Transport  public
```

--------------------------------------

[agda-lattices]: https://github.com/ualib/agda-lattices
[Lattices.Table]: Lattices.Table.html
[Lattices.Table.Basic]: Lattices.Table.Basic.html
[Lattices.Table.Transport]: Lattices.Table.Transport.html
