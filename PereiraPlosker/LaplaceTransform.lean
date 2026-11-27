import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import LaplacePositivity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import PereiraPloskerBoundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution

open Filter MeasureTheory Finset
open scoped MeasureTheory NNReal Topology

namespace LaplaceTransform

/-- Laplace transform of one half-open rectangular pulse. -/
theorem rectangularPulse {a b z : ℝ} (hab : a ≤ b) (hz : z ≠ 0) :
    (∫ t in Set.Ico a b, Complex.exp (-((z : ℝ) : ℂ) * (t : ℂ))) =
      (Complex.exp (-(z : ℂ) * (a : ℂ)) - Complex.exp (-(z : ℂ) * (b : ℂ))) / (z : ℂ) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_exp_mul_complex (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hz))]
  ring

/-- The transform of a finite measure on nonnegative times. -/
noncomputable def finiteLaplace (μ : Measure ℝ≥0) (z : ℝ) : ℝ :=
  ∫ t, Real.exp (-z * (t : ℝ)) ∂μ

private theorem kernel_bound (z : ℝ) (hz : 0 ≤ z) (t : ℝ≥0) :
    ‖Real.exp (-z * (t : ℝ))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) t.2

theorem finiteLaplace_convolution (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℝ} (hz : 0 ≤ z) :
    finiteLaplace (μ ∗ ν) z = finiteLaplace μ z * finiteLaplace ν z := by
  unfold finiteLaplace
  rw [integral_conv]
  · simp_rw [NNReal.coe_add, mul_add, Real.exp_add, integral_const_mul, integral_mul_const]
  · exact Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (kernel_bound z hz))

/-- The exponential smoothing kernel contributes the factor `1 / (z+1)`. -/
theorem smoothingFactor {z : ℝ} (hz : 0 ≤ z) :
    (∫ t in Set.Ici 0, Real.exp (-t) * Real.exp (-z*t)) = 1 / (z+1) := by
  rw [integral_Ici_eq_integral_Ioi]
  simp_rw [← Real.exp_add, show ∀ t : ℝ, -t + -z*t = -(z+1)*t by intro t; ring]
  rw [integral_exp_mul_Ioi (show -(z+1) < 0 by linarith)]
  simp
  have h : z + 1 ≠ 0 := ne_of_gt (by linarith)
  have h' : -1 + -z ≠ 0 := ne_of_lt (by linarith)
  field_simp
  ring

#print axioms smoothingFactor
#print axioms rectangularPulse
#print axioms finiteLaplace_convolution

open PereiraPloskerBoundary

/-- A rectangular pulse multiplied by the Laplace kernel. -/
noncomputable def dampedPulse (z a b t : ℝ) : ℂ :=
  (Set.Ico a b).indicator (fun x : ℝ => Complex.exp (-(z : ℂ) * (x : ℂ))) t

theorem integrable_dampedPulse (z a b : ℝ) : Integrable (dampedPulse z a b) := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  apply IntegrableOn.mono_set _ Set.Ico_subset_Icc_self
  exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)

theorem integral_dampedPulse {z a b : ℝ} (hab : a ≤ b) (hz : z ≠ 0) :
    (∫ t, dampedPulse z a b t) =
      (Complex.exp (-(z : ℂ) * (a : ℂ)) - Complex.exp (-(z : ℂ) * (b : ℂ))) / (z : ℂ) := by
  unfold dampedPulse
  rw [integral_indicator measurableSet_Ico, rectangularPulse hab hz]

private theorem integral_norm_dampedPulse_le {z a b : ℝ} (hz : 0 ≤ z) (hab : a ≤ b) :
    (∫ t, ‖dampedPulse z a b t‖) ≤ (b-a) * Real.exp (-z*a) := by
  have he : (fun t => ‖dampedPulse z a b t‖) =
      (Set.Ico a b).indicator (fun t => Real.exp (-z*t)) := by
    funext t
    by_cases h : t ∈ Set.Ico a b
    · simp [dampedPulse, Set.indicator_of_mem h, Complex.norm_exp, Complex.mul_re]
    · simp [dampedPulse, Set.indicator_of_notMem h]
  rw [he, integral_indicator measurableSet_Ico]
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-z*t)) (Set.Ico a b) := by
    apply IntegrableOn.mono_set _ Set.Ico_subset_Icc_self
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  have hfinite : volume (Set.Ico a b) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫ _ in Set.Ico a b, Real.exp (-z*a) :=
      setIntegral_mono_on hi (integrableOn_const hfinite) measurableSet_Ico
        (fun t ht => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr hz)))
    _ = _ := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

/-- The damped difference of the two pulses in one witness block. -/
noncomputable def dampedBlock (z : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (coefficient n : ℂ) *
    (dampedPulse z (10*scale n) (11*scale n) t -
      dampedPulse z (11*scale n) (12*scale n) t)

private theorem integrable_dampedBlock (z : ℝ) (n : ℕ) : Integrable (dampedBlock z n) := by
  exact ((integrable_dampedPulse _ _ _).sub (integrable_dampedPulse _ _ _)).const_mul _

theorem integral_dampedBlock {z : ℝ} (hz : z ≠ 0) (n : ℕ) :
    (∫ t, dampedBlock z n t) = block n (z : ℂ) / (z : ℂ) := by
  have hs : 0 < scale n := by unfold scale; positivity
  unfold dampedBlock
  rw [integral_const_mul, integral_sub (integrable_dampedPulse _ _ _) (integrable_dampedPulse _ _ _),
    integral_dampedPulse (by linarith : 10*scale n ≤ 11*scale n) hz,
    integral_dampedPulse (by linarith : 11*scale n ≤ 12*scale n) hz, block_expansion]
  push_cast
  have e (k : ℂ) : -(z : ℂ) * (k * (scale n : ℂ)) = -(k * (scale n : ℂ)) * (z : ℂ) := by ring
  rw [e 10, e 11, e 12]
  ring

private theorem integral_norm_dampedBlock_le {z : ℝ} (hz : 0 < z) (n : ℕ) :
    (∫ t, ‖dampedBlock z n t‖) ≤ 2 * (Real.exp (-z)) ^ n := by
  have hs : 0 < scale n := by unfold scale; positivity
  have hc : 0 ≤ coefficient n := by unfold coefficient scale; positivity
  have hq : coefficient n * scale n = 1 / ((n : ℝ) + 1) := by
    unfold coefficient
    field_simp
  have hq1 : coefficient n * scale n ≤ 1 := by
    rw [hq]
    apply (div_le_iff₀ (by positivity)).2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  have hscale : (n : ℝ) ≤ scale n := by
    have h : n ≤ 100 ^ (n+1) := by
      clear hs hc hq hq1 hz
      induction n with
      | zero => simp
      | succ k ih =>
        have hp : 0 < (100 : ℕ) ^ (k+1) := by positivity
        change k+1 ≤ (100 : ℕ) ^ ((k+1)+1)
        calc
          k+1 ≤ (100 : ℕ) ^ (k+1) + 1 := Nat.succ_le_succ ih
          _ ≤ (100 : ℕ) ^ (k+1) * 100 := by omega
          _ = _ := (pow_succ (100 : ℕ) (k+1)).symm
    unfold scale
    exact_mod_cast h
  have h1 : Real.exp (-z*(10*scale n)) ≤ (Real.exp (-z))^n := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith
  have h2 : Real.exp (-z*(11*scale n)) ≤ (Real.exp (-z))^n := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith
  let p := dampedPulse z (10*scale n) (11*scale n)
  let q := dampedPulse z (11*scale n) (12*scale n)
  calc
    _ ≤ ∫ t, coefficient n * (‖p t‖ + ‖q t‖) := by
      apply integral_mono (integrable_dampedBlock z n).norm
        (((integrable_dampedPulse _ _ _).norm.add (integrable_dampedPulse _ _ _).norm).const_mul _)
      intro t
      change ‖(coefficient n : ℂ) * (p t - q t)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc
    _ = coefficient n * ((∫ t, ‖p t‖) + ∫ t, ‖q t‖) := by
      rw [integral_const_mul, integral_add (integrable_dampedPulse _ _ _).norm
        (integrable_dampedPulse _ _ _).norm]
    _ ≤ coefficient n * (scale n * (Real.exp (-z))^n + scale n * (Real.exp (-z))^n) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply add_le_add
      · apply (integral_norm_dampedPulse_le hz.le (show 10*scale n ≤ 11*scale n by linarith)).trans
        rw [show 11*scale n - 10*scale n = scale n by ring]
        exact mul_le_mul_of_nonneg_left h1 hs.le
      · apply (integral_norm_dampedPulse_le hz.le (show 11*scale n ≤ 12*scale n by linarith)).trans
        rw [show 12*scale n - 11*scale n = scale n by ring]
        exact mul_le_mul_of_nonneg_left h2 hs.le
    _ = 2 * (coefficient n * scale n) * (Real.exp (-z))^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem summable_integral_norm_dampedBlock {z : ℝ} (hz : 0 < z) :
    Summable (fun n => ∫ t, ‖dampedBlock z n t‖) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz))).mul_left 2).of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (integral_norm_dampedBlock_le hz)

/-- The Laplace transform can be taken term by term over the infinite signed blocks. -/
theorem integral_dampedBlock_series {z : ℝ} (hz : 0 < z) :
    (∫ t, ∑' n, dampedBlock z n t) = ∑' n, block n (z : ℂ) / (z : ℂ) := by
  have hS := summable_integral_norm_dampedBlock hz
  rw [← integral_tsum_of_summable_integral_norm (integrable_dampedBlock z) hS]
  exact tsum_congr (integral_dampedBlock (ne_of_gt hz))

private theorem integrable_dampedBlock_series {z : ℝ} (hz : 0 < z) :
    Integrable (fun t => ∑' n, dampedBlock z n t) := by
  refine ⟨AEStronglyMeasurable.tsum (fun n => (integrable_dampedBlock z n).1), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun n => (integrable_dampedBlock z n).1.enorm)]
  have he (n : ℕ) : ∫⁻ t, ‖dampedBlock z n t‖ₑ = ‖∫ t, ‖dampedBlock z n t‖‖ₑ := by
    change (∫⁻ t, (↑‖dampedBlock z n t‖₊ : ENNReal)) = _
    rw [lintegral_coe_eq_integral _ (integrable_dampedBlock z n).norm]
    exact (Real.enorm_of_nonneg (integral_nonneg
      (fun t => norm_nonneg (dampedBlock z n t)))).symm
  simp_rw [he]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
    (NNReal.summable_coe.1 (summable_integral_norm_dampedBlock hz).abs))

/-- The baseline and the entire damped pulse series have transform `F(z)/z`. -/
theorem integral_dampedWitness {z : ℝ} (hz : 0 < z) :
    (∫ t, dampedPulse z 1 2 t + ∑' n, dampedBlock z n t) = witness (z : ℂ) / (z : ℂ) := by
  rw [integral_add (integrable_dampedPulse z 1 2) (integrable_dampedBlock_series hz),
    integral_dampedPulse (by norm_num : (1 : ℝ) ≤ 2) (ne_of_gt hz),
    integral_dampedBlock_series hz, tsum_div_const]
  unfold witness
  rw [add_div]
  congr 1
  norm_num
  rw [mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  ring_nf

#print axioms integral_dampedBlock_series
#print axioms integral_dampedWitness

/-- Positive Dirichlet coefficients at the boundary give a measure on the
exponents. The weights below are the coefficients after the boundary shift. -/
noncomputable def atomMeasure (a : ℕ → ℝ≥0) (v : ℕ → ℝ≥0) : Measure ℝ≥0 :=
  Measure.sum (fun n => (a n : ENNReal) • Measure.dirac (v n))

theorem atomMeasure_finite (a : ℕ → ℝ≥0) (v : ℕ → ℝ≥0)
    (ha : Summable (fun n => (a n : ℝ))) : IsFiniteMeasure (atomMeasure a v) := by
  constructor
  rw [atomMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 ha))

theorem finiteLaplace_atoms (a : ℕ → ℝ≥0) (v : ℕ → ℝ≥0)
    (ha : Summable (fun n => (a n : ℝ))) {z : ℝ} (hz : 0 ≤ z) :
    finiteLaplace (atomMeasure a v) z = ∑' n, (a n : ℝ) * Real.exp (-z * (v n : ℝ)) := by
  let : IsFiniteMeasure (atomMeasure a v) := atomMeasure_finite a v ha
  have hi : Integrable (fun t : ℝ≥0 => Real.exp (-z * (t : ℝ))) (atomMeasure a v) :=
    Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (kernel_bound z hz))
  unfold finiteLaplace atomMeasure
  rw [integral_sum_measure hi]
  simp [integral_dirac, NNReal.smul_def]

#print axioms finiteLaplace_atoms

/-- Multiplication of transforms for an integrable damped density and a
finite nonnegative-time measure, expressed directly as an iterated integral. -/
private theorem integrable_and_integral_damped_convolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {z : ℝ} (hz : 0 ≤ z)
    (h : ℝ → ℂ) (hm : Measurable h) (hi : Integrable h) :
    Integrable (fun t => ∫ u, (Real.exp (-z*u) : ℂ) * h (t-u) ∂μ) ∧
    (∫ t, ∫ u, (Real.exp (-z*u) : ℂ) * h (t-u) ∂μ) =
      (∫ t, h t) * (∫ u, (Real.exp (-z*u) : ℂ) ∂μ) := by
  let K (u t : ℝ) := (Real.exp (-z*u) : ℂ) * h (t-u)
  have hK : Measurable (Function.uncurry K) := by
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).measurable).mul
      (hm.comp (measurable_snd.sub measurable_fst))
  have hInt : Integrable (Function.uncurry K) (μ.prod volume) := by
    apply (integrable_prod_iff hK.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with u
      change Integrable (fun y => (Real.exp (-z*u) : ℂ) * h (y-u)) volume
      exact ((measurePreserving_sub_right volume u).integrable_comp_of_integrable hi).const_mul (Real.exp (-z*u) : ℂ)
    · have he : (fun u => ∫ t, ‖K u t‖) =
          fun u => Real.exp (-z*u) * (∫ t, ‖h t‖) := by
        funext u
        unfold K
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [integral_const_mul, integral_sub_right_eq_self (fun t => ‖h t‖) u]
      change Integrable (fun u => ∫ t, ‖K u t‖) μ
      rw [he]
      apply Integrable.mul_const
      exact Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        1 (hsupp.mono fun u hu => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu)
  refine ⟨hInt.integral_prod_right, ?_⟩
  change (∫ t, ∫ u, K u t ∂μ) = _
  rw [← integral_integral_swap hInt]
  have he (u : ℝ) : (∫ t, K u t) = (Real.exp (-z*u) : ℂ) * ∫ t, h t := by
    unfold K
    rw [integral_const_mul, integral_sub_right_eq_self]
  simp_rw [he, integral_mul_const]
  rw [mul_comm]

theorem integral_damped_convolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {z : ℝ} (hz : 0 ≤ z)
    (h : ℝ → ℂ) (hm : Measurable h) (hi : Integrable h) :
    (∫ t, ∫ u, (Real.exp (-z*u) : ℂ) * h (t-u) ∂μ) =
      (∫ t, h t) * (∫ u, (Real.exp (-z*u) : ℂ) ∂μ) :=
  (integrable_and_integral_damped_convolution μ hsupp hz h hm hi).2

#print axioms integral_damped_convolution

/-- The witness and a finite nonnegative-time measure multiply under the
Laplace transform after damping the witness and the measure by the same rate. -/
theorem witness_damped_convolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {z : ℝ} (hz : 0 < z) :
    (∫ t, ∫ u, (Real.exp (-z*u) : ℂ) *
      (dampedPulse z 1 2 (t-u) + ∑' n, dampedBlock z n (t-u)) ∂μ) =
      (witness (z : ℂ) / (z : ℂ)) * ∫ u, (Real.exp (-z*u) : ℂ) ∂μ := by
  have hPulse (a b : ℝ) : Measurable (dampedPulse z a b) := by
    unfold dampedPulse
    apply Measurable.indicator _ measurableSet_Ico
    fun_prop
  have hBlock (n : ℕ) : Measurable (dampedBlock z n) := by
    unfold dampedBlock
    exact measurable_const.mul ((hPulse _ _).sub (hPulse _ _))
  rw [integral_damped_convolution μ hsupp hz.le
    (fun t => dampedPulse z 1 2 t + ∑' n, dampedBlock z n t)
    ((hPulse _ _).add (Measurable.tsum hBlock))
    ((integrable_dampedPulse _ _ _).add (integrable_dampedBlock_series hz)),
    integral_dampedWitness hz]

#print axioms witness_damped_convolution


private noncomputable def cpulse (a b x : ℝ) : ℂ :=
  Complex.ofReal ((Set.Ico a b).indicator (fun _ => (1 : ℝ)) x)

private theorem dampedPulse_factor (z a b t u : ℝ) :
    (Real.exp (-z*u) : ℂ) * dampedPulse z a b (t-u) =
      (Real.exp (-z*t) : ℂ) *
        cpulse a b (t-u) := by
  by_cases hm : t-u ∈ Set.Ico a b
  · simp only [cpulse, dampedPulse, Set.indicator_of_mem hm, Complex.ofReal_one, mul_one,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [cpulse, dampedPulse, Set.indicator_of_notMem hm]

private theorem measurable_pulse_indicator (a b t : ℝ) :
    Measurable (fun u => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) (t-u)) :=
  (measurable_const.indicator measurableSet_Ico).comp (measurable_const.sub measurable_id)

private theorem integral_complex_pulse (μ : Measure ℝ) [IsFiniteMeasure μ] (a b t : ℝ) :
    (∫ u, cpulse a b (t-u) ∂μ) =
      (pulseConvolution μ a b t : ℂ) := by
  unfold pulseConvolution cpulse
  exact integral_complex_ofReal (μ := μ) (f := fun u => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) (t-u))

private theorem pulse_indicator_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b t : ℝ) :
    Integrable (fun u => cpulse a b (t-u)) μ := by
  unfold cpulse
  refine Integrable.of_bound
    (Complex.continuous_ofReal.measurable.comp (measurable_pulse_indicator a b t)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall ?_)
  intro u
  by_cases hu : t-u ∈ Set.Ico a b
  · rw [Set.indicator_of_mem hu, Complex.ofReal_one, norm_one]
  · rw [Set.indicator_of_notMem hu, Complex.ofReal_zero, norm_zero]
    norm_num

private theorem shifted_tail_zero {N m : ℕ} {t u a b : ℝ}
    (hN : t < 10 * scale N) (hm : N ≤ m) (hu : 0 ≤ u) (ha : 10 * scale m ≤ a) :
    t-u ∉ Set.Ico a b := by
  have hscale : scale N ≤ scale m := by
    unfold scale
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  intro h
  linarith [h.1]

/-- Damping the concrete convolution equals convolving both damped factors. -/
theorem damped_eq_signedPulseConvolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) (z t : ℝ) :
    (∫ u, (Real.exp (-z*u) : ℂ) *
      (dampedPulse z 1 2 (t-u) + ∑' n, dampedBlock z n (t-u)) ∂μ) =
    (Real.exp (-z*t) : ℂ) * (signedPulseConvolution μ t : ℂ) := by
  obtain ⟨N, hN₀⟩ := pow_unbounded_of_one_lt t (show 1 < (100 : ℝ) by norm_num)
  have hN : t < 10 * scale N := by
    unfold scale
    rw [pow_succ]
    have hpow : 0 < (100 : ℝ)^N := by positivity
    linarith
  let p (m : ℕ) (u : ℝ) :=
    cpulse (10*scale m) (11*scale m) (t-u)
  let q (m : ℕ) (u : ℝ) :=
    cpulse (11*scale m) (12*scale m) (t-u)
  let r (u : ℝ) := cpulse (1 : ℝ) 2 (t-u)
  have hpq (m : ℕ) (u : ℝ) (hm : N ≤ m) (hu : 0 ≤ u) : p m u = 0 ∧ q m u = 0 := by
    have hs : 0 < scale m := by unfold scale; positivity
    exact ⟨by simp [p, cpulse, Set.indicator_of_notMem (shifted_tail_zero hN hm hu (le_refl _))],
      by simp [q, cpulse, Set.indicator_of_notMem (shifted_tail_zero hN hm hu
        (show 10*scale m ≤ 11*scale m by linarith))]⟩
  have he : (∫ u, (Real.exp (-z*u) : ℂ) *
      (dampedPulse z 1 2 (t-u) + ∑' n, dampedBlock z n (t-u)) ∂μ) =
      ∫ u, (Real.exp (-z*t) : ℂ) *
        (r u + ∑ m ∈ range N, (coefficient m : ℂ) * (p m u - q m u)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hsupp] with u hu
    have ht : (∑' n, dampedBlock z n (t-u)) = ∑ n ∈ range N, dampedBlock z n (t-u) := by
      apply tsum_eq_sum
      intro m hm
      have hm' : N ≤ m := Nat.le_of_not_gt (fun h => hm (mem_range.mpr h))
      have hs : 0 < scale m := by unfold scale; positivity
      simp [dampedBlock, dampedPulse,
        Set.indicator_of_notMem (shifted_tail_zero hN hm' hu (le_refl _)),
        Set.indicator_of_notMem (shifted_tail_zero hN hm' hu
          (show 10*scale m ≤ 11*scale m by linarith))]
    rw [ht, mul_add, mul_add, dampedPulse_factor, mul_sum, mul_sum]
    congr 1
    apply sum_congr rfl
    intro m _
    unfold dampedBlock
    rw [mul_left_comm, mul_sub, dampedPulse_factor, dampedPulse_factor]
    change (coefficient m : ℂ) * ((Real.exp (-z*t) : ℂ) * p m u -
      (Real.exp (-z*t) : ℂ) * q m u) = _
    ring
  rw [he, integral_const_mul]
  have hI (m : ℕ) : Integrable (fun u => (coefficient m : ℂ) * (p m u-q m u)) μ :=
    ((pulse_indicator_integrable μ _ _ _).sub (pulse_indicator_integrable μ _ _ _)).const_mul _
  rw [integral_add (pulse_indicator_integrable μ 1 2 t) (integrable_finsetSum _ fun m _ => hI m),
    integral_finsetSum _ (fun m _ => hI m)]
  have hv (m : ℕ) :
      (∫ u, (coefficient m : ℂ) * (p m u-q m u) ∂μ) =
        (coefficient m : ℂ) * ((pulseConvolution μ (10*scale m) (11*scale m) t : ℂ) -
          (pulseConvolution μ (11*scale m) (12*scale m) t : ℂ)) := by
    rw [integral_const_mul, integral_sub (pulse_indicator_integrable μ _ _ _)
      (pulse_indicator_integrable μ _ _ _)]
    simp only [integral_complex_pulse]
  simp_rw [hv]
  have h0 : (∫ u, r u ∂μ) = (pulseConvolution μ 1 2 t : ℂ) := integral_complex_pulse μ 1 2 t
  rw [h0]
  have htail (m : ℕ) (hm : N ≤ m) :
      pulseConvolution μ (10*scale m) (11*scale m) t = 0 ∧
      pulseConvolution μ (11*scale m) (12*scale m) t = 0 := by
    constructor
    · rw [← Complex.ofReal_eq_zero, ← integral_complex_pulse]
      exact integral_eq_zero_of_ae (hsupp.mono fun u hu => (hpq m u hm hu).1)
    · rw [← Complex.ofReal_eq_zero, ← integral_complex_pulse]
      exact integral_eq_zero_of_ae (hsupp.mono fun u hu => (hpq m u hm hu).2)
  have hP : (∑' m, coefficient m * pulseConvolution μ (10*scale m) (11*scale m) t) =
      ∑ m ∈ range N, coefficient m * pulseConvolution μ (10*scale m) (11*scale m) t := by
    apply tsum_eq_sum
    intro m hm
    rw [(htail m (Nat.le_of_not_gt (fun h => hm (mem_range.mpr h)))).1, mul_zero]
  have hQ : (∑' m, coefficient m * pulseConvolution μ (11*scale m) (12*scale m) t) =
      ∑ m ∈ range N, coefficient m * pulseConvolution μ (11*scale m) (12*scale m) t := by
    apply tsum_eq_sum
    intro m hm
    rw [(htail m (Nat.le_of_not_gt (fun h => hm (mem_range.mpr h)))).2, mul_zero]
  unfold signedPulseConvolution
  rw [hP,hQ]
  push_cast
  simp only [mul_sub, sum_sub_distrib]
  ring

#print axioms damped_eq_signedPulseConvolution


private theorem convolution_zero_nonpos (μ : Measure ℝ) (hsupp : ∀ᵐ u ∂μ, 0 ≤ u)
    {t : ℝ} (ht : t ≤ 0) : signedPulseConvolution μ t = 0 := by
  have hp (a b : ℝ) (ha : 0 < a) : pulseConvolution μ a b t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hsupp] with u hu
    have hmem : t-u ∉ Set.Ico a b := by intro h; linarith [h.1]
    simp [Set.indicator_of_notMem hmem]
  have hs : ∀ n, 0 < scale n := by intro n; unfold scale; positivity
  unfold signedPulseConvolution
  simp [hp 1 2 (by norm_num), hp _ _ (show ∀ {n : ℕ}, 0 < 10 * scale n by intro n; linarith [hs n]),
    hp _ _ (show ∀ {n : ℕ}, 0 < 11 * scale n by intro n; linarith [hs n])]

private theorem weighted_convolution_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {z : ℝ} (hz : 0 < z) :
    Integrable (fun t => Real.exp (-z*t) * signedPulseConvolution μ t) := by
  have hPulse (a b : ℝ) : Measurable (dampedPulse z a b) := by
    unfold dampedPulse
    apply Measurable.indicator _ measurableSet_Ico
    fun_prop
  have hBlock (n : ℕ) : Measurable (dampedBlock z n) := by
    unfold dampedBlock
    exact measurable_const.mul ((hPulse _ _).sub (hPulse _ _))
  have hi := (integrable_and_integral_damped_convolution μ hsupp hz.le
    (fun t => dampedPulse z 1 2 t + ∑' n, dampedBlock z n t)
    ((hPulse _ _).add (Measurable.tsum hBlock))
    ((integrable_dampedPulse _ _ _).add (integrable_dampedBlock_series hz))).1
  have he : (fun t => ∫ u, (Real.exp (-z*u) : ℂ) *
      (dampedPulse z 1 2 (t-u) + ∑' n, dampedBlock z n (t-u)) ∂μ) =
      fun t => Complex.ofReal (Real.exp (-z*t) * signedPulseConvolution μ t) := by
    funext t
    rw [damped_eq_signedPulseConvolution μ hsupp, Complex.ofReal_mul]
  rw [he] at hi
  have hr := Complex.reCLM.integrable_comp hi
  change Integrable (fun t => (Complex.ofReal (Real.exp (-z*t) *
    signedPulseConvolution μ t)).re) at hr
  simpa only [Complex.ofReal_re] using hr

theorem integral_weighted_convolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {z : ℝ} (hz : 0 < z) :
    (∫ t, Real.exp (-z*t) * signedPulseConvolution μ t) =
      (witness (z : ℂ)).re / z * (∫ u, Real.exp (-z*u) ∂μ) := by
  have hc := witness_damped_convolution μ hsupp hz
  simp_rw [damped_eq_signedPulseConvolution μ hsupp, ← Complex.ofReal_mul,
    integral_complex_ofReal] at hc
  rw [div_eq_mul_inv, ← Complex.ofReal_inv] at hc
  have he := congrArg Complex.re hc
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← div_eq_mul_inv] using he

/-- No nonzero finite measure on the nonnegative axis makes the witness's
Laplace transform completely monotone after multiplication. -/
theorem no_completelyMonotone_measure_product (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) (hμ : μ ≠ 0) :
    ¬ LaplacePositivity.CompletelyMonotone
      (fun z : ℝ => (witness (z : ℂ)).re / z * ∫ u, Real.exp (-z*u) ∂μ) := by
  intro hg
  let w (t : ℝ) := Real.exp (-1*t) * signedPulseConvolution μ t
  have hw : Integrable w := weighted_convolution_integrable μ hsupp (by norm_num)
  have hw0 : ∀ t ≤ 0, w t = 0 := by
    intro t ht
    simp [w, convolution_zero_nonpos μ hsupp ht]
  have hm (k : ℕ) :
      (∫ t, w t * Real.exp (-(k : ℝ)*t)) =
      (witness (((k : ℝ)+1) : ℂ)).re / ((k : ℝ)+1) *
        ∫ u, Real.exp (-((k : ℝ)+1)*u) ∂μ := by
    have he (t : ℝ) : w t * Real.exp (-(k : ℝ)*t) =
        Real.exp (-((k : ℝ)+1)*t) * signedPulseConvolution μ t := by
      unfold w
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      integral_weighted_convolution μ hsupp (z := (k : ℝ)+1) (by positivity)
  have hn := LaplacePositivity.ae_nonneg_of_laplace_samples hw hw0 hg
    (fun k => by simpa only [Complex.ofReal_add, Complex.ofReal_one] using hm k)
  apply not_ae_nonnegative_signedPulseConvolution μ hsupp hμ
  filter_upwards [hn] with t ht
  exact nonneg_of_mul_nonneg_right ht (Real.exp_pos _)

#print axioms no_completelyMonotone_measure_product


private noncomputable def smoothingMeasure : Measure ℝ :=
  (volume.restrict (Set.Ici 0)).withDensity (fun t => ENNReal.ofReal (Real.exp (-t)))

private theorem smoothingMeasure_univ : smoothingMeasure Set.univ = 1 := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_neg_Ioi 0
  unfold smoothingMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)]
  rw [show (∫ t in Set.Ici 0, Real.exp (-t)) = 1 by
    simpa using smoothingFactor (z := 0) (by norm_num)]
  simp

private instance smoothingMeasure_finite : IsFiniteMeasure smoothingMeasure :=
  ⟨by rw [smoothingMeasure_univ]; exact ENNReal.one_lt_top⟩

private theorem smoothingMeasure_support : ∀ᵐ u ∂smoothingMeasure, 0 ≤ u := by
  rw [ae_iff]
  change smoothingMeasure {u : ℝ | ¬ 0 ≤ u} = 0
  unfold smoothingMeasure
  have hset : {u : ℝ | ¬ 0 ≤ u} = Set.Iio 0 := by ext; simp
  rw [hset, withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  simp [Set.Iio_inter_Ici]

private theorem smoothingMeasure_transform {z : ℝ} (hz : 0 ≤ z) :
    (∫ u, Real.exp (-z*u) ∂smoothingMeasure) = 1 / (z+1) := by
  unfold smoothingMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using smoothingFactor hz

private theorem conv_support (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ y ∂ν, 0 ≤ y) :
    ∀ᵐ t ∂(μ ∗ ν), 0 ≤ t := by
  unfold Measure.conv
  rw [ae_map_iff (by fun_prop) (show MeasurableSet {t : ℝ | 0 ≤ t} from measurableSet_Ici)]
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 + p.2} by
    exact measurableSet_Ici.preimage (measurable_fst.add measurable_snd))).2
  filter_upwards [hμ] with x hx
  exact hν.mono fun y hy => add_nonneg hx hy

private theorem realLaplace_conv (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ u ∂μ, 0 ≤ u) (hν : ∀ᵐ u ∂ν, 0 ≤ u) {z : ℝ} (hz : 0 ≤ z) :
    (∫ u, Real.exp (-z*u) ∂(μ ∗ ν)) =
      (∫ u, Real.exp (-z*u) ∂μ) * ∫ u, Real.exp (-z*u) ∂ν := by
  have hi : Integrable (fun u => Real.exp (-z*u)) (μ ∗ ν) :=
    Integrable.of_bound (by fun_prop) 1
      ((conv_support μ ν hμ hν).mono fun u hu => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu)
  rw [integral_conv hi]
  simp_rw [mul_add, Real.exp_add, integral_const_mul, integral_mul_const]

private theorem conv_smoothing_ne_zero (μ : Measure ℝ) (hμ : μ ≠ 0) :
    μ ∗ smoothingMeasure ≠ 0 := by
  intro h
  have he := congrArg (fun v : Measure ℝ => v Set.univ) h
  change (μ ∗ smoothingMeasure) Set.univ = 0 at he
  unfold Measure.conv at he
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, smoothingMeasure_univ, mul_one] at he
  exact hμ (Measure.measure_univ_eq_zero.mp he)

/-- Multiplying (F(z)/(z(z+1))) by the Laplace transform of any nonzero
finite positive measure on nonnegative times cannot give a completely
monotone function. -/
theorem no_completelyMonotone_multiplier (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) (hμ : μ ≠ 0) :
    ¬ LaplacePositivity.CompletelyMonotone
      (fun z : ℝ => (witness (z : ℂ)).re * (∫ u, Real.exp (-z*u) ∂μ) / (z*(z+1))) := by
  intro hg
  have h := no_completelyMonotone_measure_product (μ ∗ smoothingMeasure)
    (conv_support μ smoothingMeasure hsupp smoothingMeasure_support) (conv_smoothing_ne_zero μ hμ)
  apply h
  -- Complete monotonicity only depends on the function on the open positive axis.
  have he : Set.EqOn
      (fun z : ℝ => (witness (z : ℂ)).re * (∫ u, Real.exp (-z*u) ∂μ) / (z*(z+1)))
      (fun z : ℝ => (witness (z : ℂ)).re / z * ∫ u, Real.exp (-z*u) ∂(μ ∗ smoothingMeasure))
      (Set.Ioi 0) := by
    intro z hz
    change 0 < z at hz
    dsimp only
    rw [realLaplace_conv μ smoothingMeasure hsupp smoothingMeasure_support hz.le,
      smoothingMeasure_transform hz.le]
    have hz1 : z + 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp
  refine ⟨hg.1.congr he.symm, ?_⟩
  intro n x hx
  have hEv := he.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
  rw [← hEv.iteratedDeriv_eq n]
  exact hg.2 n x hx

#print axioms no_completelyMonotone_multiplier


private theorem atomMeasure_ne_zero (a v : ℕ → ℝ≥0) (ha : ∃ k, 0 < a k) :
    atomMeasure a v ≠ 0 := by
  obtain ⟨k, hk⟩ := ha
  intro h
  have hl := Measure.le_sum (fun n => (a n : ENNReal) • Measure.dirac (v n)) k
  change (a k : ENNReal) • Measure.dirac (v k) ≤ atomMeasure a v at hl
  rw [h] at hl
  have he := hl Set.univ
  have he' : (a k : ENNReal) ≤ 0 := by
    simpa [Measure.smul_apply] using he
  exact (ne_of_gt hk) (by exact_mod_cast (nonpos_iff_eq_zero.mp he'))

/-- Formal counterexample for the complex boundary-derivative interpretation.
The positive Dirichlet coefficients are indexed by natural numbers. A finite
series can be padded with zeros. We allow arbitrary nonnegative exponents,
which includes the strictly increasing positive exponents in the question. -/
theorem no_positive_dirichlet_multiplier
    (a v : ℕ → ℝ≥0) (ha : Summable (fun n => (a n : ℝ))) (hne : ∃ k, 0 < a k) :
    ¬ LaplacePositivity.CompletelyMonotone
      (fun z : ℝ => (witness (z : ℂ)).re *
        (∑' n, (a n : ℝ) * Real.exp (-z * (v n : ℝ))) / (z*(z+1))) := by
  let ν := atomMeasure a v
  let : IsFiniteMeasure ν := atomMeasure_finite a v ha
  let μ : Measure ℝ := ν.map NNReal.toReal
  have hm : Measurable (NNReal.toReal : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hsupp : ∀ᵐ u ∂μ, 0 ≤ u := by
    change ∀ᵐ u ∂(ν.map NNReal.toReal), 0 ≤ u
    rw [ae_map_iff hm.aemeasurable (show MeasurableSet {t : ℝ | 0 ≤ t} from measurableSet_Ici)]
    exact Filter.Eventually.of_forall fun u => u.2
  have hμ : μ ≠ 0 := (Measure.map_ne_zero_iff hm.aemeasurable).2 (atomMeasure_ne_zero a v hne)
  intro hg
  apply no_completelyMonotone_multiplier μ hsupp hμ
  have he : Set.EqOn
      (fun z : ℝ => (witness (z : ℂ)).re *
        (∑' n, (a n : ℝ) * Real.exp (-z * (v n : ℝ))) / (z*(z+1)))
      (fun z : ℝ => (witness (z : ℂ)).re * (∫ u, Real.exp (-z*u) ∂μ) / (z*(z+1)))
      (Set.Ioi 0) := by
    intro z hz
    have hz' : 0 < z := hz
    have hL : (∫ u, Real.exp (-z*u) ∂μ) =
        ∑' n, (a n : ℝ) * Real.exp (-z * (v n : ℝ)) := by
      change (∫ u, Real.exp (-z*u) ∂(ν.map NNReal.toReal)) = _
      rw [integral_map hm.aemeasurable (by fun_prop)]
      exact finiteLaplace_atoms a v ha hz'.le
    dsimp only
    rw [hL]
  refine ⟨hg.1.congr he.symm, ?_⟩
  intro n x hx
  have hEv := he.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
  rw [← hEv.iteratedDeriv_eq n]
  exact hg.2 n x hx

#print axioms no_positive_dirichlet_multiplier


open scoped ContDiff

/-- Complete monotonicity on the original interval (s>1). -/
def CompletelyMonotoneAboveOne (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi 1) ∧
    ∀ (n : ℕ) (s : ℝ), 1 < s → 0 ≤ (-1 : ℝ)^n * iteratedDeriv n f s

private theorem shift_completelyMonotone {f : ℝ → ℝ} (hf : CompletelyMonotoneAboveOne f) :
    LaplacePositivity.CompletelyMonotone (fun z => f (z+1)) := by
  refine ⟨hf.1.comp ((contDiff_id.add contDiff_const).contDiffOn) ?_, ?_⟩
  · intro z hz
    change 1 < z + 1
    exact lt_add_of_pos_left _ hz
  · intro n z hz
    rw [iteratedDeriv_comp_add_const]
    exact hf.2 n (z+1) (by linarith)

/-- Counterexample in the original coordinate (s). The multiplier coefficients
are unshifted, with absolute convergence at (s=1) built into the hypothesis. -/
theorem no_positive_dirichlet_multiplier_above_one (a v : ℕ → ℝ≥0)
    (ha : Summable (fun n => (a n : ℝ) * Real.exp (-(v n : ℝ))))
    (hne : ∃ k, 0 < a k) :
    ¬ CompletelyMonotoneAboveOne
      (fun s : ℝ => (witness ((s-1 : ℝ) : ℂ)).re *
        (∑' n, (a n : ℝ) * Real.exp (-s * (v n : ℝ))) / (s*(s-1))) := by
  intro h
  let b (n : ℕ) : ℝ≥0 := a n * (Real.exp (-(v n : ℝ))).toNNReal
  have hb (n : ℕ) : (b n : ℝ) = (a n : ℝ) * Real.exp (-(v n : ℝ)) := by
    simp [b, Real.toNNReal_of_nonneg (Real.exp_pos _).le]
  have hbS : Summable (fun n => (b n : ℝ)) := by simpa only [hb] using ha
  have hbne : ∃ k, 0 < b k := by
    obtain ⟨k, hk⟩ := hne
    refine ⟨k, ?_⟩
    apply NNReal.coe_pos.mp
    rw [hb]
    exact mul_pos (NNReal.coe_pos.mpr hk) (Real.exp_pos _)
  apply no_positive_dirichlet_multiplier b v hbS hbne
  have he : (fun z : ℝ =>
      (witness (((z+1)-1 : ℝ) : ℂ)).re *
        (∑' n, (a n : ℝ) * Real.exp (-(z+1)*(v n : ℝ))) / ((z+1)*((z+1)-1))) =
      (fun z : ℝ => (witness (z : ℂ)).re *
        (∑' n, (b n : ℝ) * Real.exp (-z*(v n : ℝ))) / (z*(z+1))) := by
    funext z
    rw [add_sub_cancel_right, mul_comm (z+1) z]
    congr 2
    apply tsum_congr
    intro n
    rw [hb, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← he]
  exact shift_completelyMonotone h

#print axioms no_positive_dirichlet_multiplier_above_one


/-- Explicit Dirichlet terms, grouped in threes after the first two.
Absolute convergence of the expanded blocks is
`PereiraPloskerBoundary.summable_expanded_block_norms`. -/
theorem witness_expanded (z : ℂ) :
    witness z = Complex.exp (-z) - Complex.exp (-2*z) +
      ∑' n, ((coefficient n : ℂ) * Complex.exp (-((10 * scale n : ℝ) : ℂ) * z) -
        ((2 * coefficient n : ℝ) : ℂ) * Complex.exp (-((11 * scale n : ℝ) : ℂ) * z) +
        (coefficient n : ℂ) * Complex.exp (-((12 * scale n : ℝ) : ℂ) * z)) := by
  unfold witness
  simp_rw [block_expansion]
  rw [mul_sub, mul_one, ← Complex.exp_add]
  congr 3
  ring_nf

/-- The witness in unshifted coordinates has complex boundary derivative one. -/
theorem unshifted_boundary_derivative :
    Filter.Tendsto (fun s : ℂ => witness (s-1)/(s-1))
      (𝓝[ {s : ℂ | 1 ≤ s.re ∧ s ≠ 1} ] 1) (𝓝 1) := by
  apply witness_boundary_derivative.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun s : ℂ => s - 1) := continuous_id.sub continuous_const
    simpa using (hc.continuousAt (x := (1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨by
      rw [Complex.sub_re, Complex.one_re]
      exact sub_nonneg.mpr hs.1,
      sub_ne_zero.mpr hs.2⟩

#print axioms witness_expanded
#print axioms unshifted_boundary_derivative

end LaplaceTransform
