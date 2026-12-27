# HiggslessLean

Which four-dimensional $\mathcal{N}=2$ Lagrangian SCFTs are Higgsless?

We prove in Lean that every theory in Table 2 of [Chen, Deb and Rastelli](https://arxiv.org/abs/2607.08813v2) is Higgsless, including the entire $D_n$ family for even $n \geq 4$. In each case the reduced Higgs branch is a point.

## Main results

- [Torus.PaperI.only_vacuum](Torus/All.lean) proves that the three moment maps vanish simultaneously only at the origin for all six rows.
- [Torus.Graph.Diagram.classification](Torus/Graph/Catalogue.lean) proves the converse within the following sector. We take a finite, nonempty, connected, balanced quiver with only defining bifundamental half-hypers linking $\mathrm{USp}(2r)$, $r\geq1$, to $\mathrm{SO}(2s)$, $s\geq2$. It is Higgsless exactly when its diagram, including the ranks, is one of the displayed $E_7$, $E_8$ or even $D_n$ quivers.

## Check the proof

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib to v4.35.0. [Torus.lean](Torus.lean) imports the full formalization. [Audit.lean](Audit.lean) prints the main statements and their axiom dependencies. To replay the project modules through Lean’s kernel, run `lake env leanchecker --verbose Torus`.
