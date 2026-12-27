# HiggslessLean

When is a four-dimensional $\mathcal{N}=2$ Lagrangian theory **Higgsless**, meaning that its reduced Higgs branch is a single point?

We prove in Lean that a count of neutral fields gives a necessary and sufficient criterion for Higgslessness. This lets us decide whether the F- and D-term equations admit a nonzero solution without having to solve them.

## The torus criterion for Higgslessness

Let $V$ be the finite-dimensional quaternionic space of hypermultiplet scalars. The compact gauge algebra $\mathfrak{g}$ acts on $V$ by infinitesimal isometries preserving the quaternionic structure. For each abelian subalgebra $\mathfrak{t}\subseteq\mathfrak{g}$, including $\mathfrak{t}=0$, we define the excess

$$
e(\mathfrak{t}) = \dim_{\mathbb{H}} V^{\mathfrak{t}} + \dim_{\mathbb{R}} \mathfrak{t} - \dim_{\mathbb{R}} Z_{\mathfrak{g}}(\mathfrak{t}),
$$

where $V^{\mathfrak{t}}$ is the space of neutral scalars and $Z_{\mathfrak{g}}(\mathfrak{t})$ is the subalgebra of gauge generators commuting with $\mathfrak{t}$.

Let $\mu$ denote the triplet of moment maps. Since the gauge group fixes the origin, the [gauge quotient](Torus/Quotient.lean) of $\mu^{-1}(0)$ is a point precisely when the origin is the only solution. Our **torus criterion** gives the equivalence

$$
\boxed{\text{The theory is Higgsless}
\quad\Longleftrightarrow\quad
\max_{\mathfrak{t}} e(\mathfrak{t}) = 0}.
$$

Why do we need to vary $\mathfrak{t}$? Consider $\mathrm{SU}(2)$ with one adjoint hypermultiplet. The usual count gives $e(0)=n_h-n_v=3-3=0$. For a Cartan subalgebra, one quaternionic component of the adjoint is neutral and the centralizer is the Cartan itself. We find $e(\mathfrak{t})=1+1-1=1$. This single positive value guarantees a nonzero solution of all three moment-map equations.

We prove both directions in [`Torus.Action.higgsless_iff`](Torus/Criterion.lean). The equivalent theorem [`max_zero_iff`](Torus/Application.lean) uses real dimensions throughout, so Lean computes $4e(\mathfrak{t})$.

How many subalgebras must we test? Within each Cartan we can [enlarge](Torus/Flats.lean) $\mathfrak{t}$ until it contains every generator in the Cartan that acts trivially on $V^{\mathfrak{t}}$. This leaves the neutral fields unchanged and can only increase the excess. Given the matter weights, it therefore suffices to test the [finitely many intersections of their kernels](Torus/Spectrum.lean).

## Applications

### Every theory in Table 2 is Higgsless

We apply the criterion to the six entries in Table 2 of [Chen, Deb and Rastelli, *Higgsless Lagrangian SCFTs and Strongly Finite VOAs*](https://arxiv.org/abs/2607.08813v2), including the entire even $D_n$ family. Writing $q$ for the hypermultiplet scalars, we prove in [`Torus.PaperI.only_vacuum`](Torus/All.lean) that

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

In (i), we derive the [complex moment map](Torus/First/Moment.lean) from the gauge action on all three tensor indices. Keeping only the first contraction [changes the F-term locus](Torus/First/Check.lean).

In (vi), the [F-terms admit a nonzero bifundamental field](Torus/Example.lean) with the $\mathbf{48}$ set to zero. Once we also impose the D-terms, [both fields must vanish](Torus/Vacuum.lean), even when we allow them to vary together.

### Which balanced orthosymplectic quivers are Higgsless?

We consider finite, nonempty, connected quivers satisfying three conditions.

- Each node is of type $\mathrm{USp}(2r)$ with $r\geq 1$ or $\mathrm{SO}(2s)$ with $s\geq 2$. Every edge joins nodes of opposite types.
- Each edge carries one half-hypermultiplet in the tensor product of the two defining representations. There is no other matter.
- Each node is [balanced](Torus/Graph/Balance.lean). Counting once per edge, the neighboring ranks sum to $2r+2$ at a symplectic node and $2s-2$ at an orthogonal node.

For example, in $D_4$ a central $\mathrm{USp}(4)$ is joined to three $\mathrm{SO}(4)$ nodes. The neighboring ranks sum to six at the center and to two at each leaf.

**Within this class, the only Higgsless theories are the $E_7$, $E_8$ and even $D_n$ quivers in rows (iii)–(v).** The [classification theorem](Torus/Graph/Catalogue.lean) determines the graph and the [type and rank of every node](Torus/Graph/Families.lean) up to relabeling. Every other quiver in this class admits a nonzero vacuum.

The [finite test for Higgslessness](Torus/Graph/Finite.lean) also works without the balance condition. Whether Table 2 exhausts the Higgsless SCFTs with arbitrary matter representations lies outside this classification.

## Check the proof

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib to v4.35.0. [Torus.lean](Torus.lean) imports the full formalization. [Audit.lean](Audit.lean) prints the main statements and their axiom dependencies. To replay the project modules through Lean’s kernel, run `lake env leanchecker --verbose Torus`.
