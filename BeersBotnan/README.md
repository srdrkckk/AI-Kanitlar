# Beers–Botnan Conjecture 3

The Lean 4 proof refutes [Conjecture 3 of Beers and Botnan](https://arxiv.org/pdf/2502.21294#page=17). The five-cycle attains the maximum first Betti number among five-vertex, five-edge graphs over the two-element field. It has no spanning complete bipartite subgraph.

The ten bits of a graph encode the ten unordered vertex pairs. The same coordinates encode binary edge chains. The first boundary records degree parity at each vertex. The second boundary subspace is the span of the edge chains of the graph's triangles. The file defines first homology as the quotient of cycles by equality modulo this subspace.

The final theorem, `BeersBotnan.extremal_flag_homology_counterexample`, exhibits two distinct homology classes for the five-cycle and proves that every competitor has at most two classes. Thus the maximum first Betti number is one. The exhaustive checks use `decide +kernel`, and the axiom audit is included at the end of the file.

Run this standalone file with Lean 4.35.0.

```sh
lean -DwarningAsError=true BeersBotnan.lean
```

The formal statement treats the five-vertex instance over the two-element field. That instance suffices to refute the conjecture. The larger dense family is outside this formalization.
