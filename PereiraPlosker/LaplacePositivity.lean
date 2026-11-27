import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Finset
open scoped unitInterval Topology BigOperators ContDiff

namespace LaplacePositivity

/-- Nonnegativity on the Bernstein basis implies positivity of a continuous
linear functional on the unit interval. -/
theorem nonneg_of_bernstein
    (L : C(I, ℝ) →L[ℝ] ℝ)
    (hL : ∀ n k : ℕ, k ≤ n → 0 ≤ L (bernstein n k))
    (f : C(I, ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((L.continuous.tendsto f).comp (bernsteinApproximation_uniform f))
  apply Filter.Eventually.of_forall
  intro n
  change 0 ≤ L (bernsteinApproximation n f)
  have eq : bernsteinApproximation n f =
      ∑ k : Fin (n+1), f (bernstein.z k) • bernstein n k := by
    ext x
    simp [bernsteinApproximation.apply, smul_eq_mul, mul_comm]
  rw [eq, map_sum]
  apply sum_nonneg
  intro k _
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (hf _) (hL n k (Nat.le_of_lt_succ k.isLt))

#print axioms nonneg_of_bernstein

/-- Alternating unit-step differences, in the sign convention of complete monotonicity. -/
def signedDifference : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n+1, f, x => signedDifference n f x - signedDifference n f (x+1)

private theorem signedDifference_hasDerivAt
    (d : ℕ → ℝ → ℝ)
    (hd : ∀ k x, 0 < x → HasDerivAt (d k) (-d (k+1) x) x)
    (n k : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (signedDifference n (d k)) (-signedDifference n (d (k+1)) x) x := by
  induction n generalizing x with
  | zero => exact hd k x hx
  | succ n ih =>
    have h₁ := ih x hx
    have h₂ := (ih (x+1) (by linarith)).comp_add_const x 1
    have hs := h₁.sub h₂
    simpa only [signedDifference, Pi.sub_def, neg_sub, neg_sub_neg] using hs

theorem signedDifference_nonneg
    (d : ℕ → ℝ → ℝ)
    (hd : ∀ k x, 0 < x → HasDerivAt (d k) (-d (k+1) x) x)
    (hnn : ∀ k x, 0 < x → 0 ≤ d k x)
    (n k : ℕ) (x : ℝ) (hx : 0 < x) :
    0 ≤ signedDifference n (d k) x := by
  induction n generalizing k x with
  | zero => exact hnn k x hx
  | succ n ih =>
    have hs (y : ℝ) (hy : 0 < y) := signedDifference_hasDerivAt d hd n k y hy
    have hm : AntitoneOn (signedDifference n (d k)) (Set.Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      · exact fun y hy => (hs y hy).continuousAt.continuousWithinAt
      · rw [isOpen_Ioi.interior_eq]
        exact fun y hy => (hs y hy).differentiableAt.differentiableWithinAt
      · rw [isOpen_Ioi.interior_eq]
        intro y hy
        rw [(hs y hy).deriv]
        exact neg_nonpos.mpr (ih (k+1) y hy)
    exact sub_nonneg.mpr (hm hx (by change 0 < x+1; linarith) (by linarith))

#print axioms signedDifference_nonneg

noncomputable def momentTest (k m : ℕ) : C(I, ℝ) :=
  ⟨fun x => (x : ℝ)^k * (1-(x : ℝ))^m, by fun_prop⟩

private theorem momentTest_succ (k m : ℕ) :
    momentTest k (m+1) = momentTest k m - momentTest (k+1) m := by
  ext x
  change (x : ℝ)^k * (1-(x : ℝ))^(m+1) =
    (x : ℝ)^k * (1-(x : ℝ))^m - (x : ℝ)^(k+1) * (1-(x : ℝ))^m
  simp only [pow_succ]
  ring

private theorem momentTest_eq_difference (L : C(I, ℝ) →L[ℝ] ℝ)
    (f : ℝ → ℝ) (hL : ∀ k : ℕ, L (momentTest k 0) = f ((k : ℝ)+1))
    (k m : ℕ) : L (momentTest k m) = signedDifference m f ((k : ℝ)+1) := by
  induction m generalizing k with
  | zero => exact hL k
  | succ m ih =>
    rw [momentTest_succ, map_sub, ih k, ih (k+1)]
    simp [signedDifference, Nat.cast_succ]

/-- A continuous functional whose power moments are samples of a completely
monotone function is positive. The hypothesis `hd` gives successive signed
derivatives and `hnn` gives their nonnegativity. -/
theorem nonneg_of_sampled_moments
    (L : C(I, ℝ) →L[ℝ] ℝ) (d : ℕ → ℝ → ℝ)
    (hd : ∀ k x, 0 < x → HasDerivAt (d k) (-d (k+1) x) x)
    (hnn : ∀ k x, 0 < x → 0 ≤ d k x)
    (hL : ∀ k : ℕ, L (momentTest k 0) = d 0 ((k : ℝ)+1))
    (f : C(I, ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
  apply nonneg_of_bernstein L _ f hf
  intro n k _
  have he : bernstein n k = (n.choose k : ℝ) • momentTest k (n-k) := by
    ext x
    rw [bernstein_apply]
    change _ = (n.choose k : ℝ) * ((x : ℝ)^k * (1-(x : ℝ))^(n-k))
    ring
  rw [he, map_smul, smul_eq_mul, momentTest_eq_difference L (d 0) hL]
  exact mul_nonneg (Nat.cast_nonneg _) (signedDifference_nonneg d hd hnn _ _ _ (by positivity))

#print axioms nonneg_of_sampled_moments

/-- Complete monotonicity in the usual derivative convention on the positive axis. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
    ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ)^n * iteratedDeriv n f x

theorem nonneg_of_completelyMonotone_moments
    (L : C(I, ℝ) →L[ℝ] ℝ) (g : ℝ → ℝ) (hg : CompletelyMonotone g)
    (hL : ∀ k : ℕ, L (momentTest k 0) = g ((k : ℝ)+1))
    (f : C(I, ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
  let d (k : ℕ) (x : ℝ) := (-1 : ℝ)^k * iteratedDeriv k g x
  apply nonneg_of_sampled_moments L d _ hg.2 _ f hf
  · intro k x hx
    have hc : ContDiffAt ℝ ∞ g x :=
      (hg.1 x hx).contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hdF := hc.differentiableAt_iteratedFDeriv (show (k : ℕ∞ω) < ∞ from WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hd : DifferentiableAt ℝ (iteratedDeriv k g) x := by
      rw [← iteratedDerivWithin_univ, iteratedDerivWithin_eq_equiv_comp, iteratedFDerivWithin_univ]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt.comp x hdF
    have hd' := hd.hasDerivAt.const_mul ((-1 : ℝ)^k)
    change HasDerivAt (fun y => (-1 : ℝ)^k * iteratedDeriv k g y)
      (-((-1 : ℝ)^(k+1) * iteratedDeriv (k+1) g x)) x
    convert hd' using 1
    rw [iteratedDeriv_succ, pow_succ]
    ring
  · intro k
    simpa [d] using hL k

#print axioms nonneg_of_completelyMonotone_moments

open MeasureTheory

private theorem integrable_test {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw : Integrable w μ) {T : α → I} (hT : Measurable T)
    (f : C(I, ℝ)) : Integrable (fun a => w a * f (T a)) μ := by
  apply (hw.norm.mul_const ‖f‖).mono'
    (hw.aestronglyMeasurable.mul (f.continuous.measurable.comp hT).aestronglyMeasurable)
  filter_upwards [] with a
  change ‖w a * f (T a)‖ ≤ ‖w a‖ * ‖f‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f (T a)) (norm_nonneg _)

/-- The functional defined by a weighted integral of tests of a measurable map. -/
noncomputable def integralFunctional {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → ℝ) (hw : Integrable w μ) (T : α → I) (hT : Measurable T) :
    C(I, ℝ) →L[ℝ] ℝ := by
  let L : C(I, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ a, w a * f (T a) ∂μ
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_test hw hT f) (integrable_test hw hT g)
      map_smul' := by
        intro c f
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        conv_lhs => arg 2; ext a; rw [mul_left_comm]
        exact integral_const_mul _ _ }
  apply L.mkContinuous (∫ a, ‖w a‖ ∂μ)
  intro f
  change ‖∫ a, w a * f (T a) ∂μ‖ ≤ (∫ a, ‖w a‖ ∂μ) * ‖f‖
  calc
    _ ≤ ∫ a, ‖w a * f (T a)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ a, ‖w a‖ * ‖f‖ ∂μ := by
      apply integral_mono (integrable_test hw hT f).norm (hw.norm.mul_const _)
      intro a
      change ‖w a * f (T a)‖ ≤ ‖w a‖ * ‖f‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f (T a)) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

theorem nonneg_of_completelyMonotone_integral_moments
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {w : α → ℝ} (hw : Integrable w μ)
    {T : α → I} (hT : Measurable T) {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (hm : ∀ k : ℕ, (∫ a, w a * (T a : ℝ)^k ∂μ) = g ((k : ℝ)+1))
    (f : C(I, ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ ∫ a, w a * f (T a) ∂μ := by
  apply nonneg_of_completelyMonotone_moments (integralFunctional μ w hw T hT) g hg _ f hf
  intro k
  change (∫ a, w a * ((T a : ℝ)^k * (1-(T a : ℝ))^0) ∂μ) = _
  simpa only [pow_zero, mul_one] using hm k

#print axioms nonneg_of_completelyMonotone_integral_moments

/-- The sampled-moment criterion also tests the inverse image of any closed set. -/
theorem closed_test_nonneg
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {w : α → ℝ} (hw : Integrable w μ)
    {T : α → I} (hT : Measurable T) {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (hm : ∀ k : ℕ, (∫ a, w a * (T a : ℝ)^k ∂μ) = g ((k : ℝ)+1))
    (s : Set I) (hs : IsClosed s) :
    0 ≤ ∫ a in T ⁻¹' s, w a ∂μ := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) : C(I, ℝ) :=
    ⟨fun x => (thickenedIndicator (hδ n) s x : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hδ n) s).continuous⟩
  have hnn (n : ℕ) : 0 ≤ ∫ a, w a * f n (T a) ∂μ :=
    nonneg_of_completelyMonotone_integral_moments μ hw hT hg hm _ (fun _ => NNReal.coe_nonneg _)
  rw [← integral_indicator (hT hs.measurableSet)]
  have he : ∀ᶠ n : ℕ in atTop, 0 ≤ ∫ a, w a * f n (T a) ∂μ :=
    Filter.Eventually.of_forall hnn
  refine ge_of_tendsto ?_ he
  apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖w a‖)
  · exact Filter.Eventually.of_forall (fun n => (integrable_test hw hT (f n)).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro n
    filter_upwards [] with a
    change ‖w a * (thickenedIndicator (hδ n) s (T a) : ℝ)‖ ≤ ‖w a‖
    rw [norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by exact_mod_cast thickenedIndicator_le_one (hδ n) s (T a))
  · exact hw.norm
  · filter_upwards [] with a
    have hlim := tendsto_pi_nhds.1
      (thickenedIndicator_tendsto_indicator_closure hδ ht s) (T a)
    rw [hs.closure_eq] at hlim
    have hconst : Tendsto (fun _ : ℕ => w a) atTop (𝓝 (w a)) := tendsto_const_nhds
    have hmul := hconst.mul ((NNReal.continuous_coe.tendsto _).comp hlim)
    by_cases ha : T a ∈ s
    · simpa [f, Set.indicator_of_mem ha, Set.indicator_of_mem (show a ∈ T ⁻¹' s from ha)] using hmul
    · simpa [f, Set.indicator_of_notMem ha, Set.indicator_of_notMem (show a ∉ T ⁻¹' s from ha)] using hmul

#print axioms closed_test_nonneg

/-- Exponential coordinate on the nonnegative time axis. -/
noncomputable def expCoordinate (t : Set.Ici (0 : ℝ)) : I :=
  ⟨Real.exp (-(t : ℝ)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)⟩

theorem interval_test_nonneg
    (μ : Measure (Set.Ici (0 : ℝ))) {w : Set.Ici (0 : ℝ) → ℝ} (hw : Integrable w μ)
    {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (hm : ∀ k : ℕ, (∫ t, w t * Real.exp (-(k : ℝ) * (t : ℝ)) ∂μ) = g ((k : ℝ)+1))
    (a b : Set.Ici (0 : ℝ)) : 0 ≤ ∫ t in Set.Icc a b, w t ∂μ := by
  have hT : Measurable expCoordinate := by
    apply Measurable.subtype_mk
    exact (Real.continuous_exp.comp continuous_subtype_val.neg).measurable
  let s := Set.Icc (expCoordinate b) (expCoordinate a)
  have he : expCoordinate ⁻¹' s = Set.Icc a b := by
    ext t
    change (Real.exp (-(b : ℝ)) ≤ Real.exp (-(t : ℝ)) ∧
      Real.exp (-(t : ℝ)) ≤ Real.exp (-(a : ℝ))) ↔ (a ≤ t ∧ t ≤ b)
    rw [Real.exp_le_exp, Real.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff]
    exact and_comm
  rw [← he]
  apply closed_test_nonneg μ hw hT hg _ s isClosed_Icc
  intro k
  rw [← hm k]
  apply integral_congr_ae
  filter_upwards [] with t
  congr 1
  change Real.exp (-(t : ℝ)) ^ k = Real.exp (-(k : ℝ) * (t : ℝ))
  rw [← Real.exp_nat_mul]
  congr 1
  ring

#print axioms interval_test_nonneg

private noncomputable def realExpCoordinate (t : ℝ) : I :=
  ⟨Real.exp (-max t 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

/-- If the integer Laplace samples of an exponentially weighted density
come from a completely monotone function, the density is a.e. nonnegative. -/
theorem ae_nonneg_of_laplace_samples {w : ℝ → ℝ} (hw : Integrable w)
    (hw0 : ∀ t ≤ 0, w t = 0) {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (hm : ∀ k : ℕ, (∫ t, w t * Real.exp (-(k : ℝ) * t)) = g ((k : ℝ)+1)) :
    ∀ᵐ t, 0 ≤ w t := by
  have hT : Measurable realExpCoordinate := by
    apply Measurable.subtype_mk
    exact (Real.continuous_exp.comp (continuous_id.max continuous_const).neg).measurable
  have hm' (k : ℕ) : (∫ t, w t * (realExpCoordinate t : ℝ)^k) = g ((k : ℝ)+1) := by
    rw [← hm]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : 0 ≤ t
    · congr 1
      change Real.exp (-max t 0)^k = _
      rw [max_eq_left ht, ← Real.exp_nat_mul]
      congr 1
      ring
    · simp [hw0 _ (le_of_not_ge ht)]
  have hh (a b : ℝ) (ha : 0 < a) : 0 ≤ ∫ t in Set.Icc a b, w t := by
    let s : Set I := Set.Icc (realExpCoordinate b) (realExpCoordinate a)
    by_cases hab : a ≤ b
    · have he : realExpCoordinate ⁻¹' s = Set.Icc a b := by
        ext t
        change (Real.exp (-max b 0) ≤ Real.exp (-max t 0) ∧
          Real.exp (-max t 0) ≤ Real.exp (-max a 0)) ↔ (a ≤ t ∧ t ≤ b)
        rw [max_eq_left (ha.le.trans hab), max_eq_left ha.le,
          Real.exp_le_exp, Real.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff]
        by_cases ht : 0 ≤ t
        · rw [max_eq_left ht, and_comm]
        · rw [max_eq_right (le_of_not_ge ht)]
          constructor <;> intro h <;> linarith [h.1, h.2]
      rw [← he]
      exact closed_test_nonneg volume hw hT hg hm' s isClosed_Icc
    · rw [Set.Icc_eq_empty hab, setIntegral_empty]
  let A (b : ℝ) := ∫ t in 0..b, w t
  have hmono : MonotoneOn A (Set.Ioi 0) := by
    intro a ha b _ hab
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable (a := 0) (b := a)) (hw.intervalIntegrable (a := a) (b := b))
    have h := hh a b ha
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at h
    change (∫ t in 0..a, w t) ≤ ∫ t in 0..b, w t
    linarith
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hw.locallyIntegrable] with t ht
  by_cases h : 0 < t
  · have hder := (ht 0).hasDerivWithinAt (s := Set.Ioi 0)
    have hnn := hmono.derivWithin_nonneg (x := t)
    rw [hder.derivWithin (isOpen_Ioi.uniqueDiffWithinAt h)] at hnn
    exact hnn
  · rw [hw0 t (le_of_not_gt h)]

#print axioms ae_nonneg_of_laplace_samples

end LaplacePositivity
