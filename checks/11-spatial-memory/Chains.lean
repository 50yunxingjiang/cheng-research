import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Opposite deletions on equally spaced straight chains

A positive semidefinite symmetric real bilinear form suffices. The squared
length of a displacement x is B.sq x. In Euclidean space take B.dot to be
the usual dot product. No choice of coordinates or regularity of the
decoder is required.
-/

namespace StraightChains

structure Form (E : Type*) [AddCommGroup E] [Module ℝ E] where
  dot : E → E → ℝ
  add_left (x y z : E) : dot (x + y) z = dot x z + dot y z
  smul_left (r : ℝ) (x y : E) : dot (r • x) y = r * dot x y
  symm (x y : E) : dot x y = dot y x
  nonneg (x : E) : 0 ≤ dot x x

/-- Concrete Euclidean example, in arbitrary finite dimension. -/
noncomputable def euclidean (d : ℕ) : Form (Fin d → ℝ) where
  dot x y := ∑ i, x i * y i
  add_left x y z := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left r x y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  symm x y := by
    exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))
  nonneg x := by
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def mid (x y : E) := (1 / 2 : ℝ) • (x + y)

namespace Form

variable (B : Form E)

def sq (x : E) := B.dot x x

theorem sq_nonneg (x : E) : 0 ≤ B.sq x := B.nonneg x

private theorem add_right (x y z : E) : B.dot x (y + z) = B.dot x y + B.dot x z := by
  rw [B.symm, B.add_left, B.symm y x, B.symm z x]

private theorem smul_right (r : ℝ) (x y : E) : B.dot x (r • y) = r * B.dot x y := by
  rw [B.symm, B.smul_left, B.symm]

private theorem sub_left (x y z : E) : B.dot (x - y) z = B.dot x z - B.dot y z := by
  rw [show x - y = x + (-1 : ℝ) • y by module, B.add_left, B.smul_left]
  ring

private theorem sub_right (x y z : E) : B.dot x (y - z) = B.dot x y - B.dot x z := by
  rw [B.symm, B.sub_left, B.symm y x, B.symm z x]

private theorem sq_sub_comm (x y : E) : B.sq (x - y) = B.sq (y - x) := by
  simp only [sq, B.sub_left, B.sub_right]
  ring

private theorem sq_add (x y : E) : B.sq (x + y) = B.sq x + B.sq y + 2 * B.dot x y := by
  simp only [sq, B.add_left, B.add_right, B.symm y x]
  ring

private theorem sq_sub (x y : E) : B.sq (x - y) = B.sq x + B.sq y - 2 * B.dot x y := by
  simp only [sq, B.sub_left, B.sub_right, B.symm y x]
  ring

private theorem sq_scale (r : ℝ) (x : E) : B.sq (r • x) = r ^ 2 * B.sq x := by
  rw [sq, B.smul_left, B.smul_right, sq]
  ring

private theorem sq_sum_le (x y : E) : B.sq (x + y) ≤ 2 * (B.sq x + B.sq y) := by
  have h := B.sq_nonneg (x - y)
  rw [B.sq_sub] at h
  rw [B.sq_add]
  linarith

/-- A single output z within squared radius r of both x and y bounds their separation. -/
theorem common_ball {x y z : E} {r : ℝ} (hx : B.sq (x - z) ≤ r)
    (hy : B.sq (y - z) ≤ r) : B.sq (x - y) ≤ 4 * r := by
  have h := B.sq_sum_le (x - z) (z - y)
  rw [show x - z + (z - y) = x - y by module, B.sq_sub_comm z y] at h
  linarith

/-- A legal common report for two labels whose true positions are at distance at most two. -/
theorem common_mid {x y : E} (h : B.sq (x - y) ≤ 4) :
    B.sq (x - mid x y) ≤ 1 ∧ B.sq (y - mid x y) ≤ 1 := by
  unfold mid
  rw [show x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) by module,
      show y - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (y - x) by module,
      B.sq_scale, B.sq_scale, B.sq_sub_comm y x]
  constructor <;> linarith

/-- Midpoint stability, also useful for the two-survivor case of the common-answer lemma. -/
theorem near_mid {x y z : E} {ε : ℝ} (hx : B.sq (x - z) ≤ 1)
    (hy : B.sq (y - z) ≤ 1) (hxy : 4 - ε ≤ B.sq (x - y)) :
    B.sq (mid x y - z) ≤ ε / 4 := by
  rw [show mid x y - z = (1 / 2 : ℝ) • (x - z + (y - z)) by unfold mid; module,
      B.sq_scale, B.sq_add]
  rw [show x - y = (x - z) - (y - z) by module, B.sq_sub] at hxy
  linarith

private theorem axes {u u' : E} (hu : B.sq u = 1) (hu' : B.sq u' = 1) :
    B.dot (u - u') (mid u u') = 0 ∧ 4 * B.sq (mid u u') = 4 - B.sq (u - u') := by
  unfold mid
  rw [B.smul_right, B.sub_left, B.add_right, B.add_right, B.symm u' u,
      B.sq_scale, B.sq_add, B.sq_sub]
  change (1 / 2 : ℝ) * (B.sq u + B.dot u u' - (B.dot u u' + B.sq u')) = 0 ∧ _
  rw [hu, hu']
  constructor <;> ring

private theorem survivor_sq (w v U : E) (s : ℝ)
    (hvU : B.dot v U = 0) (hU : 4 * B.sq U = 4 - B.sq v) :
    B.sq (w - (2 : ℝ) • U + s • v) =
      B.sq (w + s • v) + 4 - B.sq v - 4 * B.dot w U := by
  rw [show w - (2 : ℝ) • U + s • v = (w + s • v) - (2 : ℝ) • U by module,
      B.sq_sub, B.sq_scale, B.smul_right, B.add_left, B.smul_left, hvU]
  linarith

private theorem survivor_bound (w v U : E) {n s : ℝ}
    (hs : -n ≤ s ∧ s ≤ n) (hvU : B.dot v U = 0) (hU : 4 * B.sq U = 4 - B.sq v)
    (hproj : B.sq w + n ^ 2 * B.sq v ≤ 2 * B.dot w U) :
    B.sq (w - (2 : ℝ) • U + s • v) ≤ 4 := by
  have hs2 : s ^ 2 ≤ n ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]
  have hsum := B.sq_sum_le w (s • v)
  rw [B.sq_scale] at hsum
  rw [B.survivor_sq w v U s hvU hU]
  linarith only [B.sq_nonneg v, mul_le_mul_of_nonneg_right hs2 (B.sq_nonneg v), hsum, hproj]


/-- Exact two-endpoint averaging behind the estimate for the two outer pairs. The hypotheses
are bounds on the unperturbed endpoint displacements, with squared-length
slack ε. Estimating the perturbations and little-o terms is separate. -/
theorem average_ends {w u u' : E} {n ε : ℝ} (hu : B.sq u = 1) (hu' : B.sq u' = 1)
    (hleft : B.sq (w - (2 : ℝ) • mid u u' + (1 - n) • (u - u')) ≤ 4 + ε)
    (hright : B.sq (w - (2 : ℝ) • mid u u' + (n - 1) • (u - u')) ≤ 4 + ε) :
    B.sq w + ((n - 1) ^ 2 - 1) * B.sq (u - u') ≤ ε + 4 * B.dot w (mid u u') := by
  obtain ⟨hortho, hnorm⟩ := B.axes hu hu'
  rw [B.survivor_sq _ _ _ _ hortho hnorm, B.sq_add, B.sq_scale, B.smul_right] at hleft hright
  linarith only [hleft, hright]

private theorem missing_bound (w v U : E) {n ρ : ℝ} (hn : 1 ≤ n)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hU : 4 * B.sq U = 4 - B.sq v)
    (hmiss : B.sq (w + (2 * n) • U) ≤ 4 * (n + ρ) ^ 2) :
    2 * B.dot w U ≤ B.sq w + n ^ 2 * B.sq v + 6 * ρ := by
  have hsq : B.sq (w + (2 * n) • U) =
      B.sq w + 4 * n ^ 2 - n ^ 2 * B.sq v + 4 * n * B.dot w U := by
    rw [B.sq_add, B.sq_scale, B.smul_right]
    linarith only [congrArg (fun r : ℝ => n ^ 2 * r) hU]
  rw [hsq] at hmiss
  have hpos : 0 < n := by linarith only [hn]
  have hw := B.sq_nonneg w
  have hv := mul_nonneg (_root_.sq_nonneg n) (B.sq_nonneg v)
  have hr := mul_le_mul_of_nonneg_right (le_trans hρ' hn) hρ
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hmiss, hw, hv, hr, mul_nonneg hpos.le hw, mul_le_mul_of_nonneg_right hn hv]


end Form

/-- The original chain has n+1 points. Its endpoint indices are 0 and n. -/
noncomputable def point (c u : E) (n i : ℕ) : E := c + (2 * (i : ℝ) - n) • u

namespace Form

variable (B : Form E)

/-- Offset 0 keeps labels 0 through n-1. Offset 1 keeps labels 1 through n. -/
def Reports (n : ℕ) (c u : E) (offset : ℕ) (Y : Fin n → E) : Prop :=
  ∀ i : Fin n, B.sq (point c u n (i.val + offset) - Y i) ≤ 1

/-- Correctness for the two endpoint deletions only. For a fixed code the
decoder receives the same ordered tuple Y in every compatible explanation. -/
def Decodes (n : ℕ) (ρ : ℝ) (D : (Fin n → E) → E) (c u : E) : Prop :=
  (∀ Y, B.Reports n c u 0 Y → B.sq (point c u n n - D Y) ≤ ((n : ℝ) + ρ) ^ 2) ∧
  (∀ Y, B.Reports n c u 1 Y → B.sq (point c u n 0 - D Y) ≤ ((n : ℝ) + ρ) ^ 2)

private theorem opposite_reports {c c' u u' : E} {n : ℕ}
    (hu : B.sq u = 1) (hu' : B.sq u' = 1)
    (hproj : B.sq (c - c') + (n : ℝ) ^ 2 * B.sq (u - u') ≤
      2 * B.dot (c - c') (mid u u')) :
    ∃ Y, B.Reports n c u 0 Y ∧ B.Reports n c' u' 1 Y := by
  obtain ⟨hortho, hnorm⟩ := B.axes hu hu'
  have h (i : Fin n) : B.sq (point c u n i.val - point c' u' n (i.val + 1)) ≤ 4 := by
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hs : -(n : ℝ) ≤ 2 * (i.val : ℝ) + 1 - n ∧
        2 * (i.val : ℝ) + 1 - n ≤ n := by
      constructor <;> linarith only [hi, Nat.cast_nonneg (α := ℝ) i.val]
    rw [show point c u n i.val - point c' u' n (i.val + 1) =
        c - c' - (2 : ℝ) • mid u u' + (2 * (i.val : ℝ) + 1 - n) • (u - u') by
      unfold point mid
      rw [Nat.cast_add, Nat.cast_one]
      module]
    exact B.survivor_bound _ _ _ hs hortho hnorm hproj
  refine ⟨fun i => mid (point c u n i.val) (point c' u' n (i.val + 1)), ?_, ?_⟩
  · exact fun i => (B.common_mid (h i)).1
  · exact fun i => (B.common_mid (h i)).2


private theorem directed {c c' u u' : E} {n : ℕ} {ρ : ℝ} {D : (Fin n → E) → E}
    (hn : 1 ≤ n) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hu : B.sq u = 1) (hu' : B.sq u' = 1)
    (h : B.Decodes n ρ D c u) (h' : B.Decodes n ρ D c' u') :
    2 * B.dot (c - c') (mid u u') ≤ B.sq (c - c') + (n : ℝ) ^ 2 * B.sq (u - u') + 6 * ρ := by
  rcases le_total (2 * B.dot (c - c') (mid u u'))
      (B.sq (c - c') + (n : ℝ) ^ 2 * B.sq (u - u')) with hsmall | hlarge
  · linarith only [hsmall, hρ]
  obtain ⟨Y, hy, hy'⟩ := B.opposite_reports hu hu' hlarge
  have hsep := B.common_ball (h.1 Y hy) (h'.2 Y hy')
  rw [show point c u n n - point c' u' n 0 = c - c' + (2 * (n : ℝ)) • mid u u' by
    unfold point mid
    rw [Nat.cast_zero]
    module] at hsep
  exact B.missing_bound _ _ _ (by exact_mod_cast hn) hρ hρ' (B.axes hu hu').2 hsep

/-- A stronger bound than the bound in eq_two below, by reversing the two chains. -/
theorem projection {c c' u u' : E} {n : ℕ} {ρ : ℝ} {D : (Fin n → E) → E}
    (hn : 1 ≤ n) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hu : B.sq u = 1) (hu' : B.sq u' = 1)
    (h : B.Decodes n ρ D c u) (h' : B.Decodes n ρ D c' u') :
    |B.dot (c - c') (mid u u')| ≤ (B.sq (c - c') + (n : ℝ) ^ 2 * B.sq (u - u')) / 2 + 3 * ρ := by
  have forward := B.directed hn hρ hρ' hu hu' h h'
  have backward := B.directed hn hρ hρ' hu' hu h' h
  rw [show mid u' u = mid u u' by unfold mid; rw [add_comm u' u],
      B.sq_sub_comm c' c, B.sq_sub_comm u' u, B.sub_left] at backward
  rw [B.sub_left] at forward
  rw [abs_le, B.sub_left]
  constructor <;> linarith only [forward, backward]

/-- A convenient relaxed bound. Both chains use the same decoder D
for any ordered list of n legal reports after either endpoint deletion. -/
theorem eq_two {c c' u u' : E} {n : ℕ} {ρ : ℝ} {D : (Fin n → E) → E}
    (hn : 1 ≤ n) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hu : B.sq u = 1) (hu' : B.sq u' = 1)
    (h : B.Decodes n ρ D c u) (h' : B.Decodes n ρ D c' u') :
    |B.dot (c - c') (mid u u')| ≤ 4 * (B.sq (c - c') + (n : ℝ) ^ 2 * B.sq (u - u') + ρ) := by
  have hproj := B.projection hn hρ hρ' hu hu' h h'
  have hv := mul_nonneg (_root_.sq_nonneg (n : ℝ)) (B.sq_nonneg (u - u'))
  linarith only [hproj, B.sq_nonneg (c - c'), hv, hρ]

#print axioms eq_two
#print axioms projection
#print axioms average_ends
#print axioms near_mid

end Form
end StraightChains
