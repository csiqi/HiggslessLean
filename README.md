# HiggslessLean

Which four-dimensional $\mathcal{N}=2$ Lagrangian SCFTs are Higgsless?

We call a theory **Higgsless** if its reduced Higgs branch is a single point. We prove two results in Lean about the theories in Table 2 of [Chen, Deb and Rastelli, *Higgsless Lagrangian SCFTs and Strongly Finite VOAs*](https://arxiv.org/abs/2607.08813v2).

## Main results

### 1. Every theory in the table is Higgsless

For all six entries, including the entire even $D_n$ family, we prove that the only solution of the F- and D-term equations is the origin. Writing $q$ for the collection of hypermultiplet scalars, [the vacuum theorem](Torus/All.lean) states that

$$
\mu_{\mathbb C}(q)=0 \quad\text{and}\quad \mu_{\mathbb R}(q)=0
\qquad\Longleftrightarrow\qquad q=0.
$$

Thus the vacuum is unique even before we take the gauge quotient.

| Row | Gauge theory | Half-hypermultiplet content |
| --- | --- | --- |
| (i) | $\mathrm{USp}(4)$ | One in the $\mathbf{16}$ |
| (ii) | $\mathrm{SU}(3)\times\mathrm{SU}(2)$ | One in $(\mathbf{8},\mathbf{2})$ |
| (iii) | $E_7$ quiver with central $\mathrm{USp}(16)$ | One bifundamental per edge |
| (iv) | $E_8$ quiver with central $\mathrm{USp}(28)$ | One bifundamental per edge |
| (v) | $D_n$ quiver with central $\mathrm{USp}(2n-4)$, even $n\geq 4$ | One bifundamental per edge |
| (vi) | $\mathrm{USp}(8)\times\mathrm{SO}(6)$ | One in each of $(\mathbf{48},\mathbf{1})$ and $(\mathbf{8},\mathbf{6})$ |

Why do we need both sets of equations? In (vi), for example, the [F-terms admit a nonzero bifundamental field](Torus/Example.lean) with the $\mathbf{48}$ set to zero. Once we also impose the D-terms, [both fields must vanish](Torus/Vacuum.lean), even when we allow them to vary together.

### 2. When is the list exhaustive?

We classify the Higgsless theories among finite, nonempty, connected quivers satisfying three conditions.

- Every edge joins a $\mathrm{USp}(2r)$ node to an $\mathrm{SO}(2s)$ node, with $r\geq 1$ and $s\geq 2$.
- Each edge carries one half-hypermultiplet in the tensor product of the two defining representations. There is no other matter.
- Each node is [balanced](Torus/Graph/Balance.lean). Counting once per edge, the neighboring ranks sum to $2r+2$ at a symplectic node and $2s-2$ at an orthogonal node.

For example, in $D_4$ a central $\mathrm{USp}(4)$ is joined to three $\mathrm{SO}(4)$ nodes. The neighboring ranks sum to six at the center and to two at each leaf.

**Within this class, the only Higgsless theories are the $E_7$, $E_8$ and even $D_n$ quivers in rows (iii)–(v).** The [classification theorem](Torus/Graph/Catalogue.lean) determines both the graph and the [gauge group at every node](Torus/Graph/Families.lean). Every other quiver in this class admits a nonzero vacuum.

The question of exhaustiveness for arbitrary matter representations lies outside this theorem.

## Check the proof

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib to v4.35.0. [Torus.lean](Torus.lean) imports the full formalization. [Audit.lean](Audit.lean) prints the main statements and their axiom dependencies. To replay the project modules through Lean’s kernel, run `lake env leanchecker --verbose Torus`.
