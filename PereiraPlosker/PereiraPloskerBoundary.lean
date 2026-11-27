import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pereira–Plosker boundary counterexample

Prepared for srdrkckk. Source problem: arXiv:1405.2845, Conjecture 1, p. 7.
The index `n` corresponds to `j = n + 1` in the written proof.
The derivation of the integrated window inequalities from complete monotonicity
is part of the written proof.
-/

open Filter Finset Function MeasureTheory
open scoped BigOperators Topology ENNReal

namespace PereiraPloskerBoundary

noncomputable section

def scale (n : ℕ) : ℝ := 100 ^ (n + 1)

def harmonic (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

def window (n : ℕ) : Set ℝ := Set.Icc (scale n / 2) (12 * scale n)

def weight (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) / (1 + harmonic (n + 1))

private theorem scale_succ (n : ℕ) : scale (n + 1) = 100 * scale n := by
  simp [scale, pow_succ, mul_comm]

theorem window_pairwise : Pairwise (Disjoint on window) := by
  have ordered : ∀ {i j : ℕ}, i < j → Disjoint (window i) (window j) := by
    intro i j hij
    have hpow : scale (i + 1) ≤ scale j := by
      unfold scale
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hi : 0 < scale i := by unfold scale; positivity
    apply Set.disjoint_left.mpr
    intro x hx hy
    change _ ≤ x ∧ x ≤ _ at hx hy
    linarith [hx.2, hy.1, scale_succ i]
  intro i j h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ordered hlt
  · exact (ordered hgt).symm

def testInterval (n : ℕ) : Set ℝ := Set.Icc (23 * scale n / 2) (47 * scale n / 4)

theorem test_sub_short_mem_negative {n : ℕ} {t u : ℝ}
    (ht : t ∈ testInterval n) (hu : u ∈ Set.Icc 0 (scale n / 2)) :
    t - u ∈ Set.Ico (11 * scale n) (12 * scale n) := by
  have hs : 0 < scale n := by unfold scale; positivity
  change _ ≤ t ∧ t ≤ _ at ht
  exact ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩

theorem lag_of_baseline {n : ℕ} {t u : ℝ} (ht : t ∈ testInterval n)
    (hu : t - u ∈ Set.Ico 1 2) : u ∈ window n := by
  have hs : 100 ≤ scale n := by
    unfold scale
    calc
      100 = (100 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  change _ ≤ t ∧ t ≤ _ at ht
  exact ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩

theorem lag_of_positive_block {m n : ℕ} {t u : ℝ} (ht : t ∈ testInterval n)
    (hu : 0 ≤ u) (hblock : t - u ∈ Set.Ico (10 * scale m) (11 * scale m)) :
    m ≤ n ∧ u ∈ window n := by
  have hs : 0 < scale n := by unfold scale; positivity
  change _ ≤ t ∧ t ≤ _ at ht
  have hmn : m ≤ n := by
    by_contra! h
    have hpow : scale (n + 1) ≤ scale m := by
      unfold scale
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [ht.2, hblock.1, scale_succ n]
  have hpow : scale m ≤ scale n := by
    unfold scale
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpositive : 0 < scale m := by unfold scale; positivity
  exact ⟨hmn, ⟨by linarith [ht.1, hblock.2], by linarith [ht.2, hblock.1]⟩⟩

private theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  unfold harmonic
  positivity

private theorem harmonic_succ (n : ℕ) :
    harmonic (n + 1) = harmonic n + 1 / ((n : ℝ) + 1) :=
  sum_range_succ _ _

theorem not_summable_weight : ¬ Summable weight := by
  have hstep (n : ℕ) :
      Real.log (1 + harmonic (n + 1)) - Real.log (1 + harmonic n) ≤ 2 * weight n := by
    let a := 1 + harmonic n
    let u := 1 / ((n : ℝ) + 1)
    have ha : 1 ≤ a := by dsimp [a]; linarith [harmonic_nonneg n]
    have hp : 0 < a := by linarith
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 := by
      dsimp [u]
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      simp
    have hap : 0 < a + u := by linarith
    unfold weight
    rw [harmonic_succ, ← add_assoc]
    change Real.log (a + u) - Real.log a ≤ 2 * (u / (a + u))
    calc
      _ = Real.log ((a + u) / a) := (Real.log_div (ne_of_gt hap) (ne_of_gt hp)).symm
      _ ≤ (a + u) / a - 1 := Real.log_le_sub_one_of_pos (div_pos hap hp)
      _ = u / a := by field_simp; ring
      _ ≤ 2 * (u / (a + u)) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hp hap).2
        nlinarith [mul_nonneg hu (sub_nonneg.mpr (show u ≤ a by linarith))]
  intro h
  have hw (n : ℕ) : 0 ≤ weight n := by
    unfold weight
    have := harmonic_nonneg (n + 1)
    positivity
  have hsum (n : ℕ) : Real.log (1 + harmonic n) ≤ 2 * ∑ i ∈ range n, weight i := by
    induction n with
    | zero => simp [harmonic]
    | succ n ih =>
      rw [sum_range_succ]
      linarith [hstep n]
  have hb (n : ℕ) : Real.log (1 + harmonic n) ≤ 2 * ∑' i, weight i :=
    (hsum n).trans (mul_le_mul_of_nonneg_left (h.sum_le_tsum _ (fun i _ => hw i)) (by norm_num))
  have hlim : Tendsto harmonic atTop atTop := by
    unfold harmonic
    simpa [Nat.cast_succ, one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn⟩ := (hlim.eventually_ge_atTop (Real.exp (2 * ∑' i, weight i + 1))).exists
  have hh : 0 < 1 + harmonic n := by linarith [harmonic_nonneg n]
  have he := Real.strictMonoOn_log
    (show Real.exp (2 * ∑' i, weight i + 1) ∈ Set.Ioi 0 from Real.exp_pos _)
    (show 1 + harmonic n ∈ Set.Ioi 0 from hh)
    (show Real.exp (2 * ∑' i, weight i + 1) < 1 + harmonic n by linarith)
  rw [Real.log_exp] at he
  linarith [hb n]

theorem no_summable_window_masses (mass : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (N : ℕ)
    (hm : Summable mass) (hlower : ∀ n ≥ N, c / 4 * weight n ≤ mass n) : False := by
  apply not_summable_weight
  apply (summable_nat_add_iff N).1
  have ht : Summable (fun n => mass (n + N)) := (summable_nat_add_iff N).2 hm
  have hp : 0 < c / 4 := by positivity
  have htail : Summable (fun n => c / 4 * weight (n + N)) := by
    apply ht.of_nonneg_of_le
    · intro n
      have := harmonic_nonneg (n + N + 1)
      unfold weight
      positivity
    · exact fun n => hlower (n + N) (by omega)
  exact (summable_mul_left_iff (ne_of_gt hp)).1 htail

/-- No finite Borel measure satisfies the eventual window estimates. -/
theorem no_finite_window_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : ℝ) (hc : 0 < c) (N : ℕ)
    (hlower : ∀ n ≥ N, c / 4 * weight n ≤ (μ (window n)).toReal) : False := by
  apply no_summable_window_masses _ c hc N _ hlower
  apply ENNReal.summable_toReal
  rw [← measure_iUnion window_pairwise (fun _ => measurableSet_Icc)]
  exact measure_ne_top μ _

def coefficient (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * scale n)

def block (n : ℕ) (z : ℂ) : ℂ :=
  (coefficient n : ℂ) * Complex.exp (-(10 * (scale n : ℂ)) * z) *
    (1 - Complex.exp (-(scale n : ℂ) * z)) ^ 2

def witness (z : ℂ) : ℂ :=
  Complex.exp (-z) * (1 - Complex.exp (-z)) + ∑' n, block n z

private theorem coefficient_nonneg (n : ℕ) : 0 ≤ coefficient n := by
  unfold coefficient scale
  positivity

private theorem coefficient_le (n : ℕ) : coefficient n ≤ (1 / 100 : ℝ) ^ n := by
  have hpow : 0 < (100 : ℝ) ^ n := by positivity
  have hn : 1 ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hprod := mul_le_mul_of_nonneg_right hn (show 0 ≤ (100 : ℝ) ^ n by positivity)
  unfold coefficient scale
  rw [div_pow, one_pow, pow_succ]
  apply one_div_le_one_div_of_le hpow
  nlinarith

private theorem exp_neg_mul_norm_le_one {a : ℝ} {z : ℂ}
    (ha : 0 ≤ a) (hz : 0 ≤ z.re) : ‖Complex.exp (-(a : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  simpa using (neg_nonpos.mpr (mul_nonneg ha hz))

theorem summable_expanded_block_norms {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun n =>
      ‖(coefficient n : ℂ) * Complex.exp (-((10 * scale n : ℝ) : ℂ) * z)‖ +
      ‖((2 * coefficient n : ℝ) : ℂ) * Complex.exp (-((11 * scale n : ℝ) : ℂ) * z)‖ +
      ‖(coefficient n : ℂ) * Complex.exp (-((12 * scale n : ℝ) : ℂ) * z)‖) := by
  apply ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (by norm_num : (1 / 100 : ℝ) < 1)).mul_left 4).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    have hs : 0 ≤ scale n := by unfold scale; positivity
    have hc := coefficient_nonneg n
    have h₁ := exp_neg_mul_norm_le_one (a := 10 * scale n) (by positivity) hz
    have h₂ := exp_neg_mul_norm_le_one (a := 11 * scale n) (by positivity) hz
    have h₃ := exp_neg_mul_norm_le_one (a := 12 * scale n) (by positivity) hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    nlinarith [coefficient_le n, mul_le_mul_of_nonneg_left h₁ hc,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * coefficient n by positivity),
      mul_le_mul_of_nonneg_left h₃ hc]

theorem block_expansion (n : ℕ) (z : ℂ) :
    block n z =
      (coefficient n : ℂ) * Complex.exp (-((10 * scale n : ℝ) : ℂ) * z) -
      ((2 * coefficient n : ℝ) : ℂ) * Complex.exp (-((11 * scale n : ℝ) : ℂ) * z) +
      (coefficient n : ℂ) * Complex.exp (-((12 * scale n : ℝ) : ℂ) * z) := by
  push_cast
  have h₁ : -(11 * (scale n : ℂ)) * z =
      -(10 * (scale n : ℂ)) * z + -(scale n : ℂ) * z := by ring
  have h₂ : -(12 * (scale n : ℂ)) * z =
      -(10 * (scale n : ℂ)) * z + (-(scale n : ℂ) * z + -(scale n : ℂ) * z) := by ring
  rw [h₁, h₂]
  simp only [block, Complex.exp_add]
  ring

private theorem summable_block_norm {z : ℂ} (hz : 0 ≤ z.re) : Summable (fun n => ‖block n z‖) := by
  apply (summable_expanded_block_norms hz).of_nonneg_of_le
  · exact fun _ => norm_nonneg _
  · intro n
    rw [block_expansion]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

theorem witness_positive {t : ℝ} (ht : 0 < t) : 0 < (witness (t : ℂ)).re := by
  have hs := (summable_block_norm (z := (t : ℂ)) (by simpa using ht.le)).of_norm
  unfold witness
  rw [Complex.add_re, Complex.re_tsum hs]
  have hbase : 0 < (Complex.exp (-(t : ℂ)) * (1 - Complex.exp (-(t : ℂ)))).re := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)))
  apply add_pos_of_pos_of_nonneg hbase
  apply tsum_nonneg
  intro n
  unfold block
  norm_cast
  exact mul_nonneg (mul_nonneg (coefficient_nonneg _) (Real.exp_pos _).le) (sq_nonneg _)

theorem witness_zero : witness 0 = 0 := by simp [witness, block]

private def cutoff (x : ℝ) : ℝ := x / (1 + x)

private theorem cutoff_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cutoff x := by
  unfold cutoff
  positivity

private theorem cutoff_le_one {x : ℝ} (hx : 0 ≤ x) : cutoff x ≤ 1 := by
  unfold cutoff
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem min_le_cutoff_difference {x : ℝ} (hx : 0 < x) :
    min x (1 / x) ≤ 3 * (cutoff (100 * x) - cutoff x) := by
  have he : cutoff (100 * x) - cutoff x =
      99 * x / ((1 + x) * (1 + 100 * x)) := by
    unfold cutoff
    field_simp
    ring
  rw [he, ← mul_div_assoc]
  have hp : 0 < (1 + x) * (1 + 100 * x) := by positivity
  by_cases h : x ≤ 1
  · apply (min_le_left _ _).trans
    apply (le_div_iff₀ hp).2
    have hden : (1 + x) * (1 + 100 * x) ≤ 202 :=
      (mul_le_mul (show 1 + x ≤ 2 by linarith) (show 1 + 100 * x ≤ 101 by linarith)
        (by positivity) (by norm_num)).trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hden (le_of_lt hx)]
  · have h' : 1 ≤ x := le_of_not_ge h
    apply (min_le_right _ _).trans
    apply (le_div_iff₀ hp).2
    have hden : (1 + x) * (1 + 100 * x) ≤ 202 * x ^ 2 := by
      calc
        _ ≤ (2 * x) * (101 * x) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (1 / x) * (202 * x ^ 2) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ = 202 * x := by field_simp
      _ ≤ _ := by linarith

theorem scale_kernel_sum_le (r : ℝ) (hr : 0 < r) (N : ℕ) :
    (∑ n ∈ range N, min (scale n * r) (1 / (scale n * r))) ≤ 3 := by
  have hs (n : ℕ) : 0 < scale n * r := by unfold scale; positivity
  have hi (k : ℕ) :
      (∑ n ∈ range k, min (scale n * r) (1 / (scale n * r))) ≤
        3 * (cutoff (scale k * r) - cutoff (scale 0 * r)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hb := min_le_cutoff_difference (hs k)
      rw [scale_succ, mul_assoc]
      linarith
  exact (hi N).trans (by linarith [cutoff_le_one (hs N).le, cutoff_nonneg (hs 0).le])

theorem block_quotient_norm_le {n : ℕ} {z : ℂ} (hz : 0 ≤ z.re) (hne : z ≠ 0) :
    ‖block n z / z‖ ≤ (4 / ((n : ℝ) + 1)) *
      min (scale n * ‖z‖) (1 / (scale n * ‖z‖)) := by
  have hs : 0 < scale n := by unfold scale; positivity
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hne
  let x := scale n * ‖z‖
  have hx : 0 < x := mul_pos hs hr
  have hm : ‖-(scale n : ℂ) * z‖ = x := by simp [x, abs_of_pos hs]
  have h₀ := exp_neg_mul_norm_le_one (a := scale n) hs.le hz
  have h₁ : ‖1 - Complex.exp (-(scale n : ℂ) * z)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(scale n : ℂ) * z)‖ := norm_sub_le _ _
      _ ≤ _ := by simp only [norm_one]; linarith
  have h₂ : ‖1 - Complex.exp (-(scale n : ℂ) * z)‖ ≤ 2 * x := by
    by_cases h : x ≤ 1
    · rw [norm_sub_rev]
      simpa only [hm] using Complex.norm_exp_sub_one_le (show ‖-(scale n : ℂ) * z‖ ≤ 1 by rwa [hm])
    · exact h₁.trans (by linarith)
  have hd := exp_neg_mul_norm_le_one (a := 10 * scale n) (by positivity) hz
  have hc := coefficient_nonneg n
  have ha : coefficient n * ‖Complex.exp (-(10 * (scale n : ℂ)) * z)‖ ≤ coefficient n := by
    simpa using mul_le_mul_of_nonneg_left hd hc
  unfold block
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4 / ((n : ℝ) + 1))]
  apply le_min
  · apply (div_le_iff₀ hr).2
    calc
      _ ≤ coefficient n * (2 * x) ^ 2 :=
        mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) h₂ _) (by positivity) hc
      _ = _ := by unfold coefficient x; field_simp; ring
  · apply (div_le_iff₀ hr).2
    calc
      _ ≤ coefficient n * 2 ^ 2 :=
        mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (by positivity) hc
      _ = _ := by unfold coefficient; field_simp; ring

private theorem quotient_norm_summable {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun n => ‖block n z / z‖) := by
  rw [show (fun n => ‖block n z / z‖) = fun n => ‖block n z‖ * ‖z‖⁻¹ by
    funext n; rw [norm_div, div_eq_mul_inv]]
  exact (summable_block_norm hz).mul_right _

theorem quotient_tail_bound (N : ℕ) {z : ℂ} (hz : 0 ≤ z.re) (hne : z ≠ 0) :
    ‖∑' n, block (n + N) z / z‖ ≤ 12 / ((N : ℝ) + 1) := by
  let k (n : ℕ) := min (scale n * ‖z‖) (1 / (scale n * ‖z‖))
  have hk (n : ℕ) : 0 ≤ k n := by
    unfold k
    have : 0 < scale n := by unfold scale; positivity
    exact le_min (by positivity) (by positivity)
  have htail := (summable_nat_add_iff N).2 (quotient_norm_summable hz)
  apply (norm_tsum_le_tsum_norm htail).trans
  apply le_of_tendsto htail.hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro m
  have hmono (n : ℕ) : (4 : ℝ) / ((↑(n + N) : ℝ) + 1) ≤ 4 / ((N : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum : ∑ n ∈ range m, k (n + N) ≤ 3 := by
    have hwhole := scale_kernel_sum_le ‖z‖ (norm_pos_iff.mpr hne) (N + m)
    change ∑ n ∈ range (N + m), k n ≤ 3 at hwhole
    rw [sum_range_add] at hwhole
    have h₀ : 0 ≤ ∑ n ∈ range N, k n := sum_nonneg (fun n _ => hk n)
    simpa [Nat.add_comm] using (show (∑ n ∈ range m, k (N + n)) ≤ 3 by linarith)
  calc
    _ ≤ ∑ n ∈ range m, (4 / ((N : ℝ) + 1)) * k (n + N) := by
      apply sum_le_sum
      intro n _
      exact (block_quotient_norm_le hz hne).trans (mul_le_mul_of_nonneg_right (hmono n) (hk _))
    _ = (4 / ((N : ℝ) + 1)) * ∑ n ∈ range m, k (n + N) := by rw [mul_sum]
    _ ≤ 4 / ((N : ℝ) + 1) * 3 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

private theorem baseline_quotient_bound {z : ℂ} (hz : 0 ≤ z.re) (hne : z ≠ 0)
    (hsmall : ‖z‖ ≤ 1) :
    ‖Complex.exp (-z) * (1 - Complex.exp (-z)) / z - 1‖ ≤ 3 * ‖z‖ := by
  have he : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re]
    exact neg_nonpos.mpr hz
  have h₁ : ‖Complex.exp (-z) - 1‖ ≤ 2 * ‖z‖ := by
    simpa using Complex.norm_exp_sub_one_le (x := -z) (by simpa using hsmall)
  have h₂ : ‖1 - Complex.exp (-z) - z‖ ≤ ‖z‖ ^ 2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := -z) (by simpa using hsmall)
    have eq : 1 - Complex.exp (-z) - z = -(Complex.exp (-z) - 1 - -z) := by ring
    simpa only [eq, norm_neg] using h
  have hd : ‖(1 - Complex.exp (-z) - z) / z‖ ≤ ‖z‖ := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
    simpa only [pow_two] using h₂
  have eq : Complex.exp (-z) * (1 - Complex.exp (-z)) / z - 1 =
      (Complex.exp (-z) - 1) + Complex.exp (-z) * ((1 - Complex.exp (-z) - z) / z) := by
    field_simp
    ring
  rw [eq]
  calc
    _ ≤ ‖Complex.exp (-z) - 1‖ + ‖Complex.exp (-z) * ((1 - Complex.exp (-z) - z) / z)‖ :=
      norm_add_le _ _
    _ ≤ 2 * ‖z‖ + 1 * ‖z‖ := by
      rw [norm_mul]
      exact add_le_add h₁ (mul_le_mul he hd (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The complex difference quotient tends to one along the closed right half-plane. -/
theorem witness_boundary_derivative :
    Tendsto (fun z : ℂ => witness z / z)
      (𝓝[ {z : ℂ | 0 ≤ z.re ∧ z ≠ 0} ] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (24 / ε)
  have ht : 12 / ((N : ℝ) + 1) < ε / 2 := by
    apply (div_lt_iff₀ (by positivity)).2
    have h' := (div_lt_iff₀ hε).1 hN
    nlinarith
  let A : ℝ := 3 + ∑ n ∈ range N, (4 / ((n : ℝ) + 1)) * scale n
  have hA : 0 < A := by
    unfold A
    have : 0 ≤ ∑ n ∈ range N, (4 / ((n : ℝ) + 1)) * scale n := by
      apply sum_nonneg
      intro n _
      unfold scale
      positivity
    linarith
  let δ := min 1 (ε / (2 * A))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ),
    self_mem_nhdsWithin] with z hzsmall hz
  have hzδ : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hzsmall
  have hsmall : ‖z‖ ≤ 1 := hzδ.le.trans (min_le_left _ _)
  have hnorm : A * ‖z‖ < ε / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * A by positivity)).1 (hzδ.trans_le (min_le_right _ _))
    nlinarith
  let q (n : ℕ) := block n z / z
  have hq : Summable q := (quotient_norm_summable hz.1).of_norm
  have hprefix : ‖∑ n ∈ range N, q n‖ ≤ (A - 3) * ‖z‖ := by
    apply (norm_sum_le _ _).trans
    unfold A
    rw [add_sub_cancel_left, sum_mul]
    apply sum_le_sum
    intro n _
    calc
      _ ≤ (4 / ((n : ℝ) + 1)) * min (scale n * ‖z‖) (1 / (scale n * ‖z‖)) :=
        block_quotient_norm_le hz.1 hz.2
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have heq : witness z / z - 1 =
      (Complex.exp (-z) * (1 - Complex.exp (-z)) / z - 1) +
        (∑ n ∈ range N, q n) + ∑' n, q (n + N) := by
    unfold witness
    rw [add_div, ← tsum_div_const, ← hq.sum_add_tsum_nat_add N]
    ring
  rw [dist_eq_norm, heq]
  calc
    _ ≤ (‖Complex.exp (-z) * (1 - Complex.exp (-z)) / z - 1‖ +
          ‖∑ n ∈ range N, q n‖) + ‖∑' n, q (n + N)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (3 * ‖z‖ + (A - 3) * ‖z‖) + 12 / ((N : ℝ) + 1) :=
      add_le_add (add_le_add (baseline_quotient_bound hz.1 hz.2 hsmall) hprefix)
        (quotient_tail_bound N hz.1 hz.2)
    _ < ε := by linarith [show 3 * ‖z‖ + (A - 3) * ‖z‖ = A * ‖z‖ by ring]

/-- Length of the overlap of the test interval and a translated pulse. -/
def overlapLength (n : ℕ) (a b u : ℝ) : ℝ :=
  max 0 (min (47 * scale n / 4) (b + u) - max (23 * scale n / 2) (a + u))

private theorem overlap_nonneg (n : ℕ) (a b u : ℝ) :
    0 ≤ overlapLength n a b u := le_max_left _ _

private theorem overlap_le_width (n : ℕ) {a b : ℝ} (h : a ≤ b) (u : ℝ) :
    overlapLength n a b u ≤ b - a := by
  apply max_le (by linarith)
  have hi : min (47 * scale n / 4) (b + u) ≤ b + u := min_le_right _ _
  have lo : a + u ≤ max (23 * scale n / 2) (a + u) := le_max_right _ _
  linarith

private theorem overlap_continuous (n : ℕ) (a b : ℝ) :
    Continuous (overlapLength n a b) := by
  unfold overlapLength
  fun_prop

private theorem overlap_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) {a b : ℝ} (h : a ≤ b) : Integrable (overlapLength n a b) μ := by
  apply Integrable.of_bound (overlap_continuous n a b).aestronglyMeasurable (b-a)
  filter_upwards [] with u
  rw [Real.norm_of_nonneg (overlap_nonneg n a b u)]
  exact overlap_le_width n h u

private theorem overlap_positive_witness {n : ℕ} {a b u : ℝ}
    (h : 0 < overlapLength n a b u) :
    ∃ t ∈ testInterval n, t - u ∈ Set.Ico a b := by
  let lo := max (23 * scale n / 2) (a + u)
  let hi := min (47 * scale n / 4) (b + u)
  have hgap : lo < hi := by
    unfold overlapLength at h
    change 0 < max 0 (hi-lo) at h
    rcases (lt_max_iff.mp h) with h₀ | h₁
    · exact (lt_irrefl 0 h₀).elim
    · linarith
  have h₁ : 23 * scale n / 2 ≤ lo := le_max_left _ _
  have h₂ : a + u ≤ lo := le_max_right _ _
  have h₃ : hi ≤ 47 * scale n / 4 := min_le_left _ _
  have h₄ : hi ≤ b + u := min_le_right _ _
  exact ⟨(lo + hi) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The overlap formula equals the actual Lebesgue measure of the
intersection with the translated half-open pulse. -/
theorem volume_test_pulse (n : ℕ) (a b u : ℝ) :
    volume (testInterval n ∩ {t | t - u ∈ Set.Ico a b}) =
      ENNReal.ofReal (overlapLength n a b u) := by
  let l := max (23 * scale n / 2) (a + u)
  let r := min (47 * scale n / 4) (b + u)
  have hl : Set.Ioo l r ⊆ testInterval n ∩ {t | t - u ∈ Set.Ico a b} := by
    intro t ht
    exact ⟨⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩,
      ⟨by linarith [(le_max_right _ _).trans ht.1.le],
        by linarith [ht.2.trans_le (min_le_right _ _)]⟩⟩
  have hu : testInterval n ∩ {t | t - u ∈ Set.Ico a b} ⊆ Set.Icc l r := by
    intro t ht
    exact ⟨max_le ht.1.1 (by linarith [ht.2.1]),
      le_min ht.1.2 (by linarith [ht.2.2])⟩
  have hlow := measure_mono (μ := volume) hl
  have hhigh := measure_mono (μ := volume) hu
  rw [Real.volume_Ioo] at hlow
  rw [Real.volume_Icc] at hhigh
  have he : ENNReal.ofReal (r-l) = ENNReal.ofReal (overlapLength n a b u) := by
    change ENNReal.ofReal (r-l) = ENNReal.ofReal (max 0 (r-l))
    by_cases h : 0 ≤ r-l
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),
        ENNReal.ofReal_zero]
  rw [he] at hlow hhigh
  exact le_antisymm hhigh hlow

/-- A single pulse's overlap integral is the interval integral of its convolution. -/
theorem integrated_pulse_eq_overlap (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (a b : ℝ) :
    (∫ t in testInterval n, (∫ u, (Set.Ico a b).indicator (fun _ => (1 : ℝ)) (t-u) ∂μ)) =
      ∫ u, overlapLength n a b u ∂μ := by
  let ν : Measure ℝ := volume.restrict (testInterval n)
  have hfinite : ν Set.univ ≠ ∞ := by
    simp only [ν, Measure.restrict_apply_univ, testInterval, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hfinite⟩
  let pulse (t u : ℝ) : ℝ := (Set.Ico a b).indicator (fun _ => 1) (t-u)
  have hm : Measurable (Function.uncurry pulse) := by
    have hp : Measurable ((Set.Ico a b).indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ico
    exact hp.comp (measurable_fst.sub measurable_snd)
  have hI : Integrable (Function.uncurry pulse) (ν.prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with x
    change ‖(Set.Ico a b).indicator (fun _ => (1 : ℝ)) (x.1-x.2)‖ ≤ 1
    by_cases hx : x.1-x.2 ∈ Set.Ico a b <;> simp [Set.indicator, hx]
  change (∫ t, (∫ u, pulse t u ∂μ) ∂ν) = _
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards [] with u
  have hp : MeasurableSet { t : ℝ | t-u ∈ Set.Ico a b } :=
    measurableSet_Ico.preimage (measurable_id.sub measurable_const)
  have eq : (fun t => pulse t u) = ({t | t-u ∈ Set.Ico a b} : Set ℝ).indicator (1 : ℝ → ℝ) := by
    funext t
    rfl
  rw [eq, integral_indicator_one hp]
  unfold Measure.real
  rw [show ν {t | t-u ∈ Set.Ico a b} = volume (testInterval n ∩ {t | t-u ∈ Set.Ico a b}) by
    rw [Measure.restrict_apply hp, Set.inter_comm]]
  rw [volume_test_pulse, ENNReal.toReal_ofReal (overlap_nonneg _ _ _ _)]

#print axioms integrated_pulse_eq_overlap

def positiveOverlap (n : ℕ) (u : ℝ) : ℝ :=
  overlapLength n 1 2 u +
    ∑ m ∈ range (n+1), coefficient m * overlapLength n (10 * scale m) (11 * scale m) u

def negativeOverlap (n : ℕ) (u : ℝ) : ℝ :=
  coefficient n * overlapLength n (11 * scale n) (12 * scale n) u

private theorem short_lag_overlap {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc 0 (scale n / 2)) :
    overlapLength n (11 * scale n) (12 * scale n) u = scale n / 4 := by
  have hs : 0 < scale n := by unfold scale; positivity
  unfold overlapLength
  have hhi : 47 * scale n / 4 ≤ 12 * scale n + u := by linarith [hu.1]
  have hlo : 11 * scale n + u ≤ 23 * scale n / 2 := by linarith [hu.2]
  rw [min_eq_left hhi, max_eq_left hlo, max_eq_right (by linarith)]
  ring

private theorem coefficient_mul_scale (n : ℕ) :
    coefficient n * scale n = 1 / ((n : ℝ) + 1) := by
  have hs : scale n ≠ 0 := ne_of_gt (by unfold scale; positivity)
  unfold coefficient
  field_simp

private theorem positiveOverlap_le (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    positiveOverlap n u ≤ (window n).indicator (fun _ => 1 + harmonic (n+1)) u := by
  by_cases hw : u ∈ window n
  · rw [Set.indicator_of_mem hw]
    unfold positiveOverlap harmonic
    apply add_le_add
    · nlinarith only [overlap_le_width n (show (1 : ℝ) ≤ 2 by norm_num) u]
    · apply sum_le_sum
      intro m _
      have hs : 0 < scale m := by unfold scale; positivity
      calc
        _ ≤ coefficient m * (11 * scale m - 10 * scale m) :=
          mul_le_mul_of_nonneg_left (overlap_le_width n (by linarith) u) (coefficient_nonneg m)
        _ = _ := by rw [show 11 * scale m - 10 * scale m = scale m by ring, coefficient_mul_scale]
  · rw [Set.indicator_of_notMem hw]
    have hz (a b : ℝ) (hh : ∀ t ∈ testInterval n, t - u ∈ Set.Ico a b → u ∈ window n) :
        overlapLength n a b u = 0 := by
      apply le_antisymm _ (overlap_nonneg _ _ _ _)
      by_contra! hp
      obtain ⟨t, ht, htu⟩ := overlap_positive_witness hp
      exact hw (hh t ht htu)
    unfold positiveOverlap
    rw [hz 1 2 (fun _ ht htu => lag_of_baseline ht htu)]
    simp [hz _ _ (fun _ ht htu => (lag_of_positive_block ht hu htu).2)]

private theorem negativeOverlap_ge {n : ℕ} {R : ℝ} (hR : R ≤ scale n / 2) (u : ℝ) :
    (Set.Icc 0 R).indicator (fun _ => 1 / (4 * ((n : ℝ) + 1))) u ≤ negativeOverlap n u := by
  by_cases hu : u ∈ Set.Icc 0 R
  · rw [Set.indicator_of_mem hu]
    unfold negativeOverlap
    rw [short_lag_overlap ⟨hu.1, hu.2.trans hR⟩, ← mul_div_assoc, coefficient_mul_scale]
    apply le_of_eq
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [Set.indicator_of_notMem hu]
    exact mul_nonneg (coefficient_nonneg _) (overlap_nonneg _ _ _ _)

private theorem positiveOverlap_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (positiveOverlap n) μ := by
  unfold positiveOverlap
  apply (overlap_integrable μ n (by norm_num : (1 : ℝ) ≤ 2)).add
  apply integrable_finsetSum
  intro m _
  have hs : 0 < scale m := by unfold scale; positivity
  exact (overlap_integrable μ n (by linarith : 10 * scale m ≤ 11 * scale m)).const_mul _

private theorem negativeOverlap_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (negativeOverlap n) μ := by
  unfold negativeOverlap
  have hs : 0 < scale n := by unfold scale; positivity
  exact (overlap_integrable μ n (by linarith : 11 * scale n ≤ 12 * scale n)).const_mul _

/-- The explicit integrated pulse tests rule out a nonnegative convolution.
The Laplace-transform implication that supplies these tests is separate. -/
theorem no_positive_overlap_tests (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) (R : ℝ) (hc : 0 < μ.real (Set.Icc 0 R))
    (h : ∀ n, (∫ u, negativeOverlap n u ∂μ) ≤ ∫ u, positiveOverlap n u ∂μ) : False := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * R) (show 1 < (100 : ℝ) by norm_num)
  apply no_finite_window_measure μ (μ.real (Set.Icc 0 R)) hc N
  intro n hn
  have hR : R ≤ scale n / 2 := by
    have hp : (100 : ℝ) ^ N ≤ scale n := by
      unfold scale
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpos := integral_mono_ae (positiveOverlap_integrable μ n)
    ((integrable_const _).indicator (show MeasurableSet (window n) from measurableSet_Icc))
    (hsupp.mono fun u hu => positiveOverlap_le n u hu)
  have hneg := integral_mono_ae
    ((integrable_const _).indicator (measurableSet_Icc (a := (0 : ℝ)) (b := R)))
    (negativeOverlap_integrable μ n)
    (Filter.Eventually.of_forall (negativeOverlap_ge hR))
  have hb := hneg.trans ((h n).trans hpos)
  rw [integral_indicator measurableSet_Icc, integral_indicator
    (show MeasurableSet (window n) from measurableSet_Icc)] at hb
  simp only [setIntegral_const, smul_eq_mul] at hb
  change μ.real (Set.Icc 0 R) * (1 / (4 * ((n : ℝ) + 1))) ≤
    μ.real (window n) * (1 + harmonic (n + 1)) at hb
  unfold weight
  have hp : 0 < 1 + harmonic (n + 1) := by linarith [harmonic_nonneg (n + 1)]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).2
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  change μ.real (Set.Icc 0 R) / 4 * (1 / ((n : ℝ) + 1)) ≤
    μ.real (window n) * (1 + harmonic (n + 1))
  convert hb using 1
  field_simp

/-- Every nonzero finite positive measure supported on the nonnegative
half-line fails at least one integrated pulse test. -/
theorem exists_negative_overlap_test (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) (hμ : μ ≠ 0) :
    ∃ n, (∫ u, positiveOverlap n u ∂μ) < ∫ u, negativeOverlap n u ∂μ := by
  by_contra! h
  have he : μ (Set.Iio 0) = 0 := by
    simpa only [ae_iff, Set.Iio, not_le] using hsupp
  have hg : ∃ n : ℕ, 0 < μ (Set.Icc 0 (n : ℝ)) := by
    by_contra! hn
    have hi : (⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ)) = Set.Ici 0 := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun ⟨_, h⟩ => h.1, fun hx => ⟨Nat.ceil x, hx, Nat.le_ceil x⟩⟩
    have hz : μ (Set.Ici 0) = 0 := by
      rw [← hi]
      apply measure_iUnion_null
      exact fun n => nonpos_iff_eq_zero.mp (hn n)
    have hu : μ Set.univ = 0 := by
      rw [← Set.Iio_union_Ici (a := (0 : ℝ))]
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [he, hz]))
    exact hμ (Measure.measure_univ_eq_zero.mp hu)
  obtain ⟨n, hn⟩ := hg
  exact no_positive_overlap_tests μ hsupp n
    (ENNReal.toReal_pos (ne_of_gt hn) (measure_ne_top μ _)) h

/-- Convolution of a half-open pulse with a finite measure. -/
def pulseConvolution (μ : Measure ℝ) (a b t : ℝ) : ℝ :=
  ∫ u, (Set.Ico a b).indicator (fun _ => (1 : ℝ)) (t-u) ∂μ

private theorem pulseConvolution_integrable (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : ℝ) :
    Integrable (pulseConvolution μ a b) ν := by
  let pulse (t u : ℝ) : ℝ := (Set.Ico a b).indicator (fun _ => 1) (t-u)
  have hm : Measurable (Function.uncurry pulse) := by
    have hp : Measurable ((Set.Ico a b).indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ico
    exact hp.comp (measurable_fst.sub measurable_snd)
  have hI : Integrable (Function.uncurry pulse) (ν.prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with x
    change ‖(Set.Ico a b).indicator (fun _ => (1 : ℝ)) (x.1-x.2)‖ ≤ 1
    by_cases hx : x.1-x.2 ∈ Set.Ico a b <;> simp [Set.indicator, hx]
  exact hI.integral_prod_left

/-- On a test interval all positive pulses that can contribute are in this
finite sum. All omitted negative pulses can only decrease the convolution. -/
def truncatedPositive (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  pulseConvolution μ 1 2 t +
    ∑ m ∈ range (n+1), coefficient m * pulseConvolution μ (10*scale m) (11*scale m) t

def singleNegative (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  coefficient n * pulseConvolution μ (11*scale n) (12*scale n) t

theorem integral_truncatedPositive (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (∫ t in testInterval n, truncatedPositive μ n t) = ∫ u, positiveOverlap n u ∂μ := by
  let ν : Measure ℝ := volume.restrict (testInterval n)
  have hfinite : ν Set.univ ≠ ∞ := by
    simp only [ν, Measure.restrict_apply_univ, testInterval, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hfinite⟩
  have hL (m : ℕ) : Integrable
      (fun t => coefficient m * pulseConvolution μ (10*scale m) (11*scale m) t) ν :=
    (pulseConvolution_integrable μ ν _ _).const_mul _
  have hR (m : ℕ) : Integrable
      (fun u => coefficient m * overlapLength n (10*scale m) (11*scale m) u) μ := by
    have hs : 0 < scale m := by unfold scale; positivity
    exact (overlap_integrable μ n (by linarith : 10*scale m ≤ 11*scale m)).const_mul _
  unfold truncatedPositive positiveOverlap
  rw [integral_add (pulseConvolution_integrable μ ν 1 2)
      (integrable_finsetSum _ (fun m _ => hL m)),
    integral_add (overlap_integrable μ n (by norm_num : (1 : ℝ) ≤ 2))
      (integrable_finsetSum _ (fun m _ => hR m))]
  rw [integral_finsetSum _ (fun m _ => hL m), integral_finsetSum _ (fun m _ => hR m)]
  have hEq (a b : ℝ) : (∫ t, pulseConvolution μ a b t ∂ν) =
      ∫ u, overlapLength n a b u ∂μ := integrated_pulse_eq_overlap μ n a b
  simp only [integral_const_mul, hEq]

theorem integral_singleNegative (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (∫ t in testInterval n, singleNegative μ n t) = ∫ u, negativeOverlap n u ∂μ := by
  simp only [singleNegative, negativeOverlap, integral_const_mul]
  rw [show (∫ t in testInterval n, pulseConvolution μ (11*scale n) (12*scale n) t) =
    ∫ u, overlapLength n (11*scale n) (12*scale n) u ∂μ from
      integrated_pulse_eq_overlap μ n _ _]

/-- Every nonzero finite positive measure on the nonnegative axis gives a
test interval on which the current negative pulse exceeds all eligible
positive pulses in integrated convolution mass. -/
theorem exists_negative_pulse_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) (hμ : μ ≠ 0) :
    ∃ n, (∫ t in testInterval n, truncatedPositive μ n t) <
          ∫ t in testInterval n, singleNegative μ n t := by
  simpa only [integral_truncatedPositive, integral_singleNegative] using
    exists_negative_overlap_test μ hsupp hμ

#print axioms exists_negative_pulse_integral

/-- The explicit convolution of the signed pulse density with the measure,
written as the difference of its positive and negative pulse series. -/
def signedPulseConvolution (μ : Measure ℝ) (t : ℝ) : ℝ :=
  pulseConvolution μ 1 2 t +
    (∑' m, coefficient m * pulseConvolution μ (10*scale m) (11*scale m) t) -
    (∑' m, coefficient m * pulseConvolution μ (11*scale m) (12*scale m) t)

private theorem pulseConvolution_nonneg (μ : Measure ℝ) (a b t : ℝ) :
    0 ≤ pulseConvolution μ a b t := by
  apply integral_nonneg
  intro u
  by_cases h : t-u ∈ Set.Ico a b <;> simp [Set.indicator, h]

private theorem later_pulse_zero (μ : Measure ℝ)
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {n m : ℕ} (hm : n < m) {t a b : ℝ}
    (ht : t ∈ testInterval n) (ha : 10 * scale m ≤ a) :
    pulseConvolution μ a b t = 0 := by
  have hpow : scale (n+1) ≤ scale m := by
    unfold scale
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : 0 < scale n := by unfold scale; positivity
  unfold pulseConvolution
  rw [← integral_zero ℝ]
  apply integral_congr_ae
  filter_upwards [hsupp] with u hu
  have h : t-u ∉ Set.Ico a b := by
    intro hmem
    linarith [ht.2, hmem.1, scale_succ n]
  simp [Set.indicator, h]

theorem signedPulseConvolution_le (μ : Measure ℝ)
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) {n : ℕ} {t : ℝ} (ht : t ∈ testInterval n) :
    signedPulseConvolution μ t ≤ truncatedPositive μ n t - singleNegative μ n t := by
  have hpos :
      (∑' m, coefficient m * pulseConvolution μ (10*scale m) (11*scale m) t) =
      ∑ m ∈ range (n+1), coefficient m * pulseConvolution μ (10*scale m) (11*scale m) t := by
    apply tsum_eq_sum
    intro m hm
    have hnm := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hm (mem_range.mpr h)))
    rw [later_pulse_zero μ hsupp hnm ht le_rfl, mul_zero]
  have hneg :
      (∑' m, coefficient m * pulseConvolution μ (11*scale m) (12*scale m) t) =
      ∑ m ∈ range (n+1), coefficient m * pulseConvolution μ (11*scale m) (12*scale m) t := by
    apply tsum_eq_sum
    intro m hm
    have hnm := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hm (mem_range.mpr h)))
    have hs : 0 < scale m := by unfold scale; positivity
    rw [later_pulse_zero μ hsupp hnm ht (by linarith), mul_zero]
  unfold signedPulseConvolution truncatedPositive singleNegative
  rw [hpos, hneg]
  apply sub_le_sub_left
  apply single_le_sum (f := fun m => coefficient m *
    pulseConvolution μ (11 * scale m) (12 * scale m) t)
  · exact fun m _ => mul_nonneg (coefficient_nonneg _) (pulseConvolution_nonneg μ _ _ _)
  · simp

/-- The signed pulse convolution cannot be nonnegative almost everywhere. -/
theorem not_ae_nonnegative_signedPulseConvolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, 0 ≤ u) (hμ : μ ≠ 0) :
    ¬ ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ signedPulseConvolution μ t := by
  intro hp
  obtain ⟨n, hn⟩ := exists_negative_pulse_integral μ hsupp hμ
  let ν : Measure ℝ := volume.restrict (testInterval n)
  have hfinite : ν Set.univ ≠ ∞ := by
    simp only [ν, Measure.restrict_apply_univ, testInterval, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hfinite⟩
  have hP : Integrable (truncatedPositive μ n) ν := by
    unfold truncatedPositive
    apply (pulseConvolution_integrable μ ν _ _).add
    exact integrable_finsetSum _ fun _ _ => (pulseConvolution_integrable μ ν _ _).const_mul _
  have hN : Integrable (singleNegative μ n) ν :=
    (pulseConvolution_integrable μ ν _ _).const_mul _
  apply (not_le_of_gt hn)
  apply integral_mono_ae hN hP
  have hp' : ∀ᵐ t ∂ν, 0 ≤ signedPulseConvolution μ t :=
    ae_restrict_of_ae hp
  have hmem : ∀ᵐ t ∂ν, t ∈ testInterval n := ae_restrict_mem measurableSet_Icc
  filter_upwards [hp', hmem] with t htp htm
  exact sub_nonneg.mp (htp.trans (signedPulseConvolution_le μ hsupp htm))

#print axioms not_ae_nonnegative_signedPulseConvolution

#print axioms exists_negative_overlap_test
#print axioms no_positive_overlap_tests

#print axioms summable_expanded_block_norms
#print axioms witness_positive
#print axioms witness_boundary_derivative
#print axioms no_finite_window_measure

end

end PereiraPloskerBoundary
