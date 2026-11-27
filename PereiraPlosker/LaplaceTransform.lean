import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import PereiraPloskerBoundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution

open MeasureTheory
open scoped MeasureTheory NNReal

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
theorem integral_damped_convolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {z : ℝ} (hz : 0 ≤ z)
    (h : ℝ → ℂ) (hm : Measurable h) (hi : Integrable h) :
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
  change (∫ t, ∫ u, K u t ∂μ) = _
  rw [← integral_integral_swap hInt]
  have he (u : ℝ) : (∫ t, K u t) = (Real.exp (-z*u) : ℂ) * ∫ t, h t := by
    unfold K
    rw [integral_const_mul, integral_sub_right_eq_self]
  simp_rw [he, integral_mul_const]
  rw [mul_comm]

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

end LaplaceTransform
