import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Unit-sphere correction. Write x = Tw and y = Tu, orienting y toward p. -/
noncomputable section

namespace Mismatch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p x y : E} {M t s K z : ℝ}

def point (p x y : E) (s z : ℝ) := p + (s • x + z • y)

private lemma shift_bound (hy : ‖y‖ ≤ M) (hz : |z| ≤ K * t ^ 2)
    (hsmall : K * t ^ 2 * M ≤ t / 2) : ‖z • y‖ ≤ t / 2 := by
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hz hy (norm_nonneg _) ((abs_nonneg _).trans hz)).trans hsmall

/-- At the left endpoint the radial drop covers the whole squared displacement. -/
theorem unit_root (L : E →ₗ[ℝ] ℝ)
    (hsqnorm : ∀ v, ‖p + v‖ ^ 2 = ‖p‖ ^ 2 + 2 * L v + ‖v‖ ^ 2)
    (hp : ‖p‖ = 1) (hort : L x = 0)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hM : 1 ≤ M)
    (hK : 0 ≤ K) (hdrop : 2 * M ^ 2 ≤ K * L y)
    (hs : |s| = t) (hsmall : K * t ^ 2 * M ≤ t / 2) :
    ∃ z : ℝ, |z| ≤ K * t ^ 2 ∧ ‖point p x y s z‖ = 1 := by
  have ht : 0 ≤ t := hs ▸ abs_nonneg s
  have hR : 0 ≤ K * t ^ 2 := by positivity
  have hv : ‖s • x + (-(K * t ^ 2)) • y‖ ≤ 2 * t * M := by
    apply (norm_add_le _ _).trans
    have hy' := shift_bound hy (le_of_eq (show |-(K * t ^ 2)| = K * t ^ 2 by
      rw [abs_neg, abs_of_nonneg hR])) hsmall
    rw [norm_smul, Real.norm_eq_abs, hs]
    linarith only [hy', mul_le_mul_of_nonneg_left hx ht, mul_le_mul_of_nonneg_left hM ht, ht]
  let f (r : ℝ) := ‖point p x y s r‖
  have hleft : f (-(K * t ^ 2)) ≤ 1 := by
    unfold f point
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have hnorm := hsqnorm (s • x + (-(K * t ^ 2)) • y)
    rw [hp, map_add, map_smul, hort, map_smul, smul_eq_mul, smul_eq_mul] at hnorm
    nlinarith only [hnorm, hsq, mul_le_mul_of_nonneg_left hdrop (sq_nonneg t)]
  have hright : 1 ≤ f 0 := by
    simp only [f, point, zero_smul, add_zero]
    have hnorm := hsqnorm (s • x)
    rw [hp, map_smul, smul_eq_mul, hort] at hnorm
    nlinarith only [hnorm, sq_nonneg ‖s • x‖, norm_nonneg (p + s • x)]
  have hf : Continuous f := by
    unfold f point
    exact (continuous_const.add
      (continuous_const.add (continuous_id.smul continuous_const))).norm
  obtain ⟨r, ⟨hr, hr'⟩, heq⟩ := intermediate_value_Icc (neg_nonpos.mpr hR)
    hf.continuousOn (show (1 : ℝ) ∈ Set.Icc (f (-(K * t ^ 2))) (f 0) from ⟨hleft, hright⟩)
  exact ⟨r, abs_le.mpr ⟨hr, hr'.trans hR⟩, heq⟩

#print axioms unit_root

omit [NormedSpace ℝ E] in
private lemma lower_add (a b : E) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
  simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le a (-b)

/-- Both representatives of the second line are far from the first. -/
theorem separated {r : ℝ} (hp : ‖p‖ = 1) (hx : 1 ≤ ‖x‖) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : ‖z • y‖ ≤ t / 2) (hr : ‖r • y‖ ≤ t / 2) :
    t ≤ min ‖point p x y t z - point p x y (-t) r‖
      ‖point p x y t z + point p x y (-t) r‖ := by
  unfold point
  rw [neg_smul]
  apply le_min
  · rw [show p + (t • x + z • y) - (p + (-(t • x) + r • y)) =
        (t + t) • x + (z • y - r • y) by rw [add_smul]; abel]
    apply le_trans _ (lower_add _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg ht ht)]
    linarith only [hz, hr, norm_sub_le (z • y) (r • y),
      mul_le_mul_of_nonneg_left hx ht]
  · rw [show p + (t • x + z • y) + (p + (-(t • x) + r • y)) =
        (2 : ℝ) • p + (z • y + r • y) by rw [two_smul]; abel]
    apply le_trans _ (lower_add _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hp]
    linarith only [hz, hr, norm_add_le (z • y) (r • y), ht']

#print axioms separated

/-- L is the inner product with p. K and the step threshold depend only on M and c. -/
theorem unit_pair (L : E →ₗ[ℝ] ℝ)
    (hsqnorm : ∀ v, ‖p + v‖ ^ 2 = ‖p‖ ^ 2 + 2 * L v + ‖v‖ ^ 2)
    (hp : ‖p‖ = 1) (hort : L x = 0) {c : ℝ} (hc : 0 < c) (hLy : c ≤ L y)
    (hx₀ : 1 ≤ ‖x‖) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (ht : 0 ≤ t) (ht' : t ≤ min 1 (1 / (2 * (2 * M ^ 2 / c) * M))) :
    ∃ z r : ℝ, |z| ≤ (2 * M ^ 2 / c) * t ^ 2 ∧ |r| ≤ (2 * M ^ 2 / c) * t ^ 2 ∧
      ‖point p x y t z‖ = 1 ∧ ‖point p x y (-t) r‖ = 1 ∧
      t ≤ min ‖point p x y t z - point p x y (-t) r‖
        ‖point p x y t z + point p x y (-t) r‖ := by
  let B := 2 * M ^ 2 / c
  have hM := hx₀.trans hx
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hB : 0 < B := by unfold B; positivity
  have hdrop : 2 * M ^ 2 ≤ B * L y := by
    exact (div_mul_cancel₀ (2 * M ^ 2) hc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hLy hB.le)
  have hsmall : B * t ^ 2 * M ≤ t / 2 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2 * B * M)).mp (le_min_iff.mp ht').2
    linarith only [mul_le_mul_of_nonneg_right h₁ ht]
  obtain ⟨z, hz, hnz⟩ := unit_root L hsqnorm hp hort hx hy hM hB.le hdrop
    (abs_of_nonneg ht) hsmall
  obtain ⟨r, hr, hnr⟩ := unit_root L hsqnorm hp hort hx hy hM hB.le hdrop
    ((abs_neg t).trans (abs_of_nonneg ht)) hsmall
  exact ⟨z, r, hz, hr, hnz, hnr, separated hp hx₀ ht (le_min_iff.mp ht').1
    (shift_bound hy hz hsmall) (shift_bound hy hr hsmall)⟩

#print axioms unit_pair

/-- Rows killing y are exact when the uncorrected square is sign invariant. -/
theorem exact_row (a : E →ₗ[ℝ] ℝ) (hay : a y = 0) (hax : a p * a x = 0)
    (hs : |s| = t) (z : ℝ) :
    (a (point p x y s z)) ^ 2 = (a p + t * a x) ^ 2 := by
  simp only [point, map_add, map_smul, smul_eq_mul, hay, mul_zero, add_zero]
  have hst : s ^ 2 = t ^ 2 := by rw [← hs, sq_abs]
  linarith only [congrArg (fun b => b * (a x) ^ 2) hst,
    congrArg (fun b => 2 * (s - t) * b) hax]

#print axioms exact_row

/-- Squared residual identity, allowing either orientation of the correction direction. -/
theorem mismatch (a : E →ₗ[ℝ] ℝ) (hap : a p = 0) (hs : |s| = t) (y : E) (z : ℝ) :
    (a (point p x y s z)) ^ 2 - (t * a x) ^ 2 =
      2 * s * a x * (z * a y) + (z * a y) ^ 2 := by
  simp only [point, map_add, map_smul, smul_eq_mul, hap, zero_add]
  have hst : s ^ 2 = t ^ 2 := by rw [← hs, sq_abs]
  linarith only [congrArg (fun b => b * (a x) ^ 2) hst]

#print axioms mismatch

private lemma row_correction (a : E →ₗ[ℝ] ℝ) (hay : |a y| ≤ 1)
    (hz : |z| ≤ K * t ^ 2) : |z * a y| ≤ K * t ^ 2 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg z) hay).trans hz

/-- The mixed term costs one factor of t and one correction. -/
theorem cubic (a : E →ₗ[ℝ] ℝ) (hap : a p = 0) (hax : |a x| ≤ M)
    (hay : |a y| ≤ 1) (hs : |s| = t) (ht : t ≤ 1) (hz : |z| ≤ K * t ^ 2) :
    |(a (point p x y s z)) ^ 2 - (t * a x) ^ 2| ≤ (2 * M * K + K ^ 2) * t ^ 3 := by
  have ht₀ : 0 ≤ t := hs ▸ abs_nonneg s
  have hb := row_correction a hay hz
  have hk := (abs_nonneg _).trans hb
  rw [mismatch a hap hs]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hs, abs_pow]
  calc
    _ ≤ 2 * t * M * (K * t ^ 2) + (K * t ^ 2) ^ 2 := by
      have hm := (abs_nonneg _).trans hax
      gcongr
    _ = 2 * M * K * t ^ 3 + K ^ 2 * t ^ 3 * t := by ring
    _ ≤ 2 * M * K * t ^ 3 + K ^ 2 * t ^ 3 := by
      have hnonneg : 0 ≤ K ^ 2 * t ^ 3 := mul_nonneg (sq_nonneg K) (pow_nonneg ht₀ 3)
      exact add_le_add le_rfl (mul_le_of_le_one_right hnonneg ht)
    _ = _ := by ring

#print axioms cubic

/-- When a x vanishes only the squared correction remains. -/
theorem quartic (a : E →ₗ[ℝ] ℝ) (hap : a p = 0) (hax : a x = 0)
    (hay : |a y| ≤ 1) (hs : |s| = t) (hz : |z| ≤ K * t ^ 2) :
    |(a (point p x y s z)) ^ 2 - (t * a x) ^ 2| ≤ K ^ 2 * t ^ 4 := by
  rw [mismatch a hap hs, hax, mul_zero, zero_mul, zero_add, abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (row_correction a hay hz) 2).trans_eq (by ring)

#print axioms quartic

end Mismatch
