# AI-kanıtlar

## Pereira–Plosker boundary counterexample

Conjecture 1 of [Pereira and Plosker](https://arxiv.org/pdf/1405.2845#page=7)
asks about a generalized Dirichlet series with a simple zero at the boundary
of its half-plane of convergence. This counterexample concerns the
interpretation that requires a nonzero complex difference quotient from
within the closed half-plane. Holomorphic extension across the boundary
is a stronger assumption.

Let $L_j=100^j$, $b_j=1/(jL_j)$, and write $z=s-1$. Use

$$F(z)=e^{-z}(1-e^{-z})+
\sum_{j\ge1}b_j e^{-10L_jz}(1-e^{-L_jz})^2.$$

Expansion gives absolute convergence on the closed right half-plane.
For real $z>0$, all blocks are nonnegative and the baseline is positive.
The norm of the $j$th block divided by $z$ is bounded in Lean by
$(4/j)\min(L_j|z|,1/(L_j|z|))$. Splitting at $L_j|z|=1$ and summing
geometric series bounds the tail after $J$ uniformly by $O(1/J)$.
Each fixed block divided by $z$ converges to zero, while the baseline
divided by $z$ converges to one. Thus the complex boundary derivative
is one.

The inverse Laplace transform of $F(z)/z$ is the step function $f$
with baseline $1$ on $[1,2)$, and with values $b_j$ on $[10L_j,11L_j)$
and $-b_j$ on $[11L_j,12L_j)$, and zero elsewhere. A hypothetical
positive Dirichlet multiplier defines a nonzero finite positive measure
$\nu$ supported on $[0,\infty)$. Set $\eta=(e^{-t}\mathbf 1_{t\ge0}\,dt)*\nu$.
Bernstein's theorem and uniqueness of the Laplace transform then imply
that complete monotonicity of the product divided by $z(z+1)$ forces
$f*\eta\ge0$ almost everywhere.

Fix $R$ with $c=\eta([0,R])>0$. On $I_j=[11.5L_j,11.75L_j]$, for
large $j$, lags in $[0,R]$ contribute $-cb_j$ throughout. All positive
contributions use lags in $W_j=[L_j/2,12L_j]$. Integrating over $I_j$
requires

$$\eta(W_j)(1+H_j)\ge c/(4j),\qquad H_j=\sum_{i=1}^j1/i.$$

The positive integral bound follows by Tonelli: for each lag in $W_j$,
the positive mass that can contribute is at most the baseline mass plus
the first $j$ positive block masses, namely $1+H_j$. The $W_j$ are
pairwise disjoint, but the lower bounds for their masses have divergent
sum by comparison with $1/(j\log j)$. This contradicts finiteness of
$\eta$.

## Lean verification

```sh
lake exe cache get Mathlib.Analysis.Complex.Trigonometric Mathlib.Analysis.PSeries Mathlib.Analysis.SpecialFunctions.Bernstein Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Analysis.SpecialFunctions.ImproperIntegrals Mathlib.MeasureTheory.Group.IntegralConvolution Mathlib.MeasureTheory.Integral.Bochner.SumMeasure Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Calculus.Deriv.Shift Mathlib.MeasureTheory.Integral.DominatedConvergence Mathlib.MeasureTheory.Integral.Bochner.Set Mathlib.MeasureTheory.Integral.Prod Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.MeasureTheory.Constructions.BorelSpace.Real Mathlib.MeasureTheory.Measure.Real Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build
```

The formalization is partial. `PereiraPloskerBoundary.lean` checks absolute
convergence, positivity, the complex boundary derivative, and the existence
of a negative integrated pulse test for every nonzero finite positive measure
supported on the nonnegative half-line. It also checks the Fubini step
identifying each pulse's integral with the overlap integral and proves that
the resulting signed pulse convolution cannot be nonnegative almost everywhere. `LaplacePositivity.lean` checks
positivity of closed interval tests when the sampled exponential moments
agree with a completely monotone function.

`LaplaceTransform.lean` checks the Laplace transform of the full damped pulse
series, the exponential smoothing factor, the atomic representation of positive
Dirichlet coefficients, and the product rule for the damped convolution.

The formalization still needs to identify the damped convolution with the
exponentially weighted signed convolution used by the obstruction theorem
and assemble the no-multiplier conclusion with the moment tests.
