import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Module
import Mathlib.Data.Int.ModEq

/-!
# Two unlabeled points in finite-dimensional Euclidean space

We work with coordinates and prove the needed Euclidean facts by finite sums.
All lengths, comparisons and grid bounds are exact. An index j denotes the
dominant axis, and d includes this axis. The near branch is independent of
the second observation. In the far branch *every* observation in the survivor
ball must give the correct sign and uniquely recover the rounded grid indices.
This is a mathematical verification, not a floating-point implementation.
-/

noncomputable section
namespace Plane

abbrev Pt (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def dot (x y : Pt d) : ℝ := ∑ i, x i * y i
def sq (x : Pt d) : ℝ := ∑ i, x i ^ 2
def len (x : Pt d) : ℝ := √(sq x)

section Geometry

variable (x y z : Pt d) (a : ℝ)

theorem sq_nonneg' : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem len_nn : 0 ≤ len x := Real.sqrt_nonneg _
theorem len_sq : len x ^ 2 = sq x := Real.sq_sqrt (sq_nonneg' x)
theorem le_len {t : ℝ} (h : t^2 ≤ sq x) : t ≤ len x := Real.le_sqrt_of_sq_le h
theorem len_le {t : ℝ} (ht : 0 ≤ t) (h : sq x ≤ t^2) : len x ≤ t :=
  Real.sqrt_le_iff.mpr ⟨ht, h⟩

theorem dot_self : dot x x = sq x := by simp [dot, sq, pow_two]
theorem dot_symm : dot x y = dot y x := by simp [dot, mul_comm]
theorem dot_add : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
theorem dot_sub : dot x (y-z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
theorem dot_scale : dot x (a • y) = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem sq_add : sq (x+y) = sq x + 2 * dot x y + sq y := by
  simp only [sq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem sq_sub : sq (x-y) = sq x - 2 * dot x y + sq y := by
  simp only [sq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem sq_scale : sq (a • x) = a^2 * sq x := by
  simp [sq, mul_pow, Finset.mul_sum]

theorem len_scale : len (a • x) = |a| * len x := by
  apply le_antisymm
  · apply (sq_le_sq₀ (len_nn _) (mul_nonneg (abs_nonneg a) (len_nn _))).mp
    rw [len_sq, sq_scale, mul_pow, sq_abs, len_sq]
  · apply (sq_le_sq₀ (mul_nonneg (abs_nonneg a) (len_nn _)) (len_nn _)).mp
    rw [len_sq, sq_scale, mul_pow, sq_abs, len_sq]

theorem dot_bound : |dot x y| ≤ len x * len y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (len_nn _) (len_nn _))).mp
  rw [sq_abs, mul_pow, len_sq, len_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem triangle : len (x+y) ≤ len x + len y := by
  apply len_le _ (add_nonneg (len_nn _) (len_nn _))
  rw [sq_add, add_sq, len_sq, len_sq]
  linarith [(le_abs_self _).trans (dot_bound x y)]

theorem coord (j : Fin d) : |x j| ≤ len x := by
  apply le_len
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

theorem erase_sq (j : Fin d) : (∑ i ∈ Finset.univ.erase j, x i ^ 2) + x j ^ 2 = sq x :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)

theorem erase_bound (j : Fin d) {t : ℝ} (h : ∀ i, i ≠ j → |x i| ≤ t) :
    (∑ i ∈ Finset.univ.erase j, x i ^ 2) ≤ ((d : ℝ)-1) * t^2 := by
  have hc : (Finset.univ.erase j).card = d-1 := by simp
  have hd : 1 ≤ d := by have := j.isLt; omega
  have hs := Finset.sum_le_card_nsmul (Finset.univ.erase j) (fun i => x i ^ 2) (t^2)
    (fun i hi => sq_le_sq.mpr ((h i (Finset.mem_erase.mp hi).1).trans (le_abs_self _)))
  rw [hc, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hs
  exact hs

theorem sq_bound {t : ℝ} (h : ∀ i, |x i| ≤ t) : sq x ≤ d * t^2 := by
  have hs := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (t^2)
    (fun i _ => sq_le_sq.mpr ((h i).trans (le_abs_self _)))
  simpa [sq] using hs

end Geometry

/-- Complete a vector with one omitted coordinate by making it orthogonal
to v. For the near branch this is the displacement; for the far branch
it is the rounded projection of the center. -/
def complete (v : Pt d) (j : Fin d) (z : Pt d) : Pt d :=
  Function.update z j ((-(∑ i ∈ Finset.univ.erase j, v i * z i)) / v j)

variable {v u z c : Pt d} {j : Fin d} {e r : ℝ}

theorem complete_off (v z : Pt d) {i : Fin d} (hi : i ≠ j) : complete v j z i = z i :=
  Function.update_of_ne hi _ _

theorem complete_perp (hj : v j ≠ 0) (z : Pt d) : dot v (complete v j z) = 0 := by
  unfold dot
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hs : (∑ i ∈ Finset.univ.erase j, v i * complete v j z i) =
      ∑ i ∈ Finset.univ.erase j, v i * z i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [complete_off _ _ (Finset.mem_erase.mp hi).1]
  rw [hs]
  simp [complete, mul_div_cancel₀ _ hj]

/-- A uniform off-axis coordinate error t costs at most d(d−1)t² in
squared norm after filling the omitted coordinate. -/
theorem completed_sq (hj : v j ≠ 0) (hm : ∀ i, |v i| ≤ |v j|)
    (hp : dot v z = 0) {t : ℝ} (h : ∀ i, i ≠ j → |z i| ≤ t) :
    sq z ≤ d * ((d : ℝ)-1) * t^2 := by
  let s := Finset.univ.erase j
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s v z
  have hs : (∑ i ∈ s, v i * z i) = -(v j * z j) := by
    apply eq_neg_of_add_eq_zero_left
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans hp
  rw [hs, neg_sq, mul_pow] at hc
  have hv := erase_bound v j (fun i _ => hm i)
  rw [sq_abs] at hv
  have hsq : z j ^ 2 ≤ ((d : ℝ)-1) * ∑ i ∈ s, z i ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hj)
    calc
      _ ≤ _ := hc
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by ring
  rw [← erase_sq z j]
  have hmul := mul_le_mul_of_nonneg_left (erase_bound z j h) (Nat.cast_nonneg (α := ℝ) d)
  unfold s at hsq
  linarith

theorem update_len (z : Pt d) (j : Fin d) (b : ℝ) :
    len (Function.update z j b - z) = |b - z j| := by
  have h : sq (Function.update z j b - z) = (b - z j)^2 := by
    rw [← erase_sq _ j]
    have ho : ∑ i ∈ Finset.univ.erase j, (Function.update z j b - z) i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [ho]
    simp
  unfold len
  rw [h, Real.sqrt_sq_eq_abs]

def compensated (u c z : Pt d) (j : Fin d) : Pt d := c + complete u j (z-c)

/-- z holds the rounded off-axis coordinates; b is the final fine rounding.
The signed offset a can be either +r or −r, including zero. -/
theorem near {a s b : ℝ} (he : 0 < e) (ha : |a| ≤ 1 + e/2)
    (hu : sq u = 1) (hj : u j ≠ 0) (hm : ∀ i, |u i| ≤ |u j|)
    (hs : d * ((d : ℝ)-1) * s^2 ≤ e)
    (hz : ∀ i, i ≠ j → |z i - c i| ≤ s/2)
    (hb : |b - compensated u c z j j| ≤ e/4) :
    len (Function.update (compensated u c z j) j b - (c + a • u)) ≤ 1 + e := by
  let w := complete u j (z-c)
  have hp : dot u w = 0 := complete_perp hj _
  have hw : sq w ≤ e/4 := by
    have h := completed_sq hj hm hp (t := s/2) (by
      intro i hi
      unfold w
      rw [complete_off _ _ hi]
      exact hz i hi)
    linarith
  have ha2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have hlen : len (w - a • u) ≤ 1 + 3*e/4 := by
    apply len_le _ (by linarith)
    rw [sq_sub, dot_scale, dot_symm w u, hp, sq_scale, hu]
    nlinarith [sq_nonneg e]
  let m := compensated u c z j
  have hfin : len (Function.update m j b - m) ≤ e/4 := by rw [update_len]; exact hb
  have hid : Function.update m j b - (c + a • u) =
      (Function.update m j b - m) + (w - a • u) := by
    change Function.update m j b - (c + a • u) =
      (Function.update m j b - (c + w)) + (w - a • u)
    module
  rw [hid]
  exact (triangle _ _).trans (by linarith)

/-- Orthogonal projection onto the hyperplane normal to v. -/
def proj (v x : Pt d) := x - (dot v x / sq v) • v

theorem proj_perp (hv : 0 < sq v) (x : Pt d) : dot v (proj v x) = 0 := by
  rw [proj, dot_sub, dot_scale, dot_self, div_mul_cancel₀ _ hv.ne', sub_self]

theorem proj_sub (v x y : Pt d) : proj v (x-y) = proj v x - proj v y := by
  unfold proj
  rw [dot_sub, sub_div]
  module

theorem proj_add (v x y : Pt d) : proj v (x+y) = proj v x + proj v y := by
  unfold proj
  rw [dot_add, add_div]
  module

theorem proj_scale (v x : Pt d) (a : ℝ) : proj v (a • x) = a • proj v x := by
  unfold proj
  rw [dot_scale, mul_div_assoc]
  module

theorem proj_line (hv : 0 < sq v) (x : Pt d) (a : ℝ) :
    proj v (x - a • v) = proj v x := by
  rw [proj_sub, proj_scale, show proj v v = 0 by
    rw [proj, dot_self, div_self hv.ne', one_smul, sub_self]]
  simp

theorem split_sq (hv : 0 < sq v) (x : Pt d) :
    sq (proj v x) + (dot v x)^2 / sq v = sq x := by
  rw [proj, sq_sub, sq_scale, dot_scale, dot_symm x v]
  field_simp
  ring

theorem proj_bound (hv : 0 < sq v) (x : Pt d) : sq (proj v x) ≤ sq x := by
  have h := split_sq hv x
  linarith [div_nonneg (sq_nonneg (dot v x)) hv.le]

theorem proj_len (hv : 0 < sq v) (x : Pt d) : len (proj v x) ≤ len x :=
  Real.sqrt_le_sqrt (proj_bound hv _)

theorem one_le_sq (hvj : v j = 1) : 1 ≤ sq v := by
  have h := coord v j
  rw [hvj, abs_one] at h
  have h2 := (sq_le_sq₀ (by norm_num) (len_nn v)).mpr h
  simpa [len_sq] using h2

theorem one_le_len (hvj : v j = 1) : 1 ≤ len v := by simpa [hvj] using coord v j

theorem sq_pos (hvj : v j = 1) : 0 < sq v := lt_of_lt_of_le zero_lt_one (one_le_sq hvj)

theorem len_le_dim (hm : ∀ i, |v i| ≤ 1) : len v ≤ √(d : ℝ) :=
  Real.sqrt_le_sqrt (by simpa using sq_bound v hm)

/-- Direction rounding conditions. S is the denominator of the slope grid.
The two squared conditions on S are the ones used by the ceiling formula. -/
structure Direction (e r S : ℝ) (u v : Pt d) (j : Fin d) : Prop where
  dim : 2 ≤ d
  eps_pos : 0 < e
  eps_le : e ≤ 1
  far : 1 + e/2 < r
  unit : sq u = 1
  axis : 0 < u j
  vj : v j = 1
  vmax : ∀ i, |v i| ≤ 1
  S_pos : 0 < S
  S_angle : (d : ℝ)-1 ≤ e * S^2
  S_offset : 9 * r^2 * ((d : ℝ)-1) ≤ S^2
  snapped : ∀ i, i ≠ j → |v i - u i / u j| ≤ 1/(2*S)

variable {S : ℝ}

namespace Direction
variable (h : Direction e r S u v j)
include h

theorem r_pos : 0 < r := by linarith [h.far, h.eps_pos]

theorem deviation : sq (u - u j • v) ≤ ((d : ℝ)-1) * (1/(2*S))^2 := by
  have hu : u j ≤ 1 := by
    have h1 : len u = 1 := by simp [len, h.unit]
    exact ((le_abs_self _).trans (coord u j)).trans h1.le
  rw [← erase_sq _ j]
  have he : (u - u j • v) j = 0 := by simp [h.vj]
  rw [he, zero_pow (by decide : 2 ≠ 0), add_zero]
  apply erase_bound
  intro i hi
  have hid : (u - u j • v) i = (u i / u j - v i) * u j := by
    rw [sub_mul, div_mul_cancel₀ _ h.axis.ne']
    simp [mul_comm]
  rw [hid, abs_mul, abs_of_pos h.axis, abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (h.snapped i hi)

theorem deviation_eps : sq (u - u j • v) ≤ e/4 := by
  apply h.deviation.trans
  apply le_of_mul_le_mul_right _ (show 0 < (2*S)^2 by have := h.S_pos; positivity)
  rw [mul_assoc, ← mul_pow, one_div_mul_cancel (by have := h.S_pos; positivity)]
  linarith [h.S_angle]

theorem transverse : len (proj v (r • u)) ≤ 1/6 := by
  apply len_le _ (by norm_num)
  rw [proj_scale, sq_scale]
  have hp := proj_bound (sq_pos h.vj) (u - u j • v)
  rw [proj_line (sq_pos h.vj)] at hp
  apply (mul_le_mul_of_nonneg_left (hp.trans h.deviation) (sq_nonneg r)).trans
  apply le_of_mul_le_mul_right _ (show 0 < (2*S)^2 by have := h.S_pos; positivity)
  rw [mul_assoc, mul_assoc, ← mul_pow, one_div_mul_cancel (by have := h.S_pos; positivity)]
  linarith [h.S_offset]

theorem acute : 0 < dot v u := by
  have he := h.deviation_eps
  rw [sq_sub, h.unit, dot_scale, dot_symm u v] at he
  by_contra! hle
  linarith [h.eps_le, sq_nonneg' (u j • v), mul_nonpos_of_nonneg_of_nonpos h.axis.le hle]

/-- Positive margin between the two unit balls, including the e/4 error
in the plane offset. The proof avoids inverse trigonometric functions. -/
theorem separation : len v + e/4 < dot v (r • u) := by
  have hv := sq_pos h.vj
  have hp := proj_bound hv (u - u j • v)
  rw [proj_line hv] at hp
  have hd := hp.trans h.deviation_eps
  have hc : 1 - e/4 ≤ (dot v u)^2 / sq v := by
    have he := split_sq hv u
    rw [h.unit] at he
    linarith
  have hr2 : (1 + e/2)^2 ≤ r^2 :=
    (sq_le_sq₀ (by linarith [h.eps_pos]) h.r_pos.le).mpr h.far.le
  have hg : (1+e/4)^2 < (1 + e/2)^2 * (1 - e/4) := by
    have h2 := mul_le_mul_of_nonneg_left h.eps_le h.eps_pos.le
    have h3 := mul_le_mul_of_nonneg_left h.eps_le (sq_nonneg e)
    linarith [h.eps_pos]
  have hq := hg.trans_le (mul_le_mul hr2 hc (by linarith [h.eps_le]) (sq_nonneg r))
  rw [← mul_div_assoc, lt_div_iff₀ hv] at hq
  have hx : (1 + e/4) * len v < r * dot v u := by
    apply (sq_lt_sq₀ (mul_nonneg (by linarith [h.eps_pos]) (len_nn v))
      (mul_pos h.r_pos h.acute).le).mp
    rw [mul_pow, len_sq, mul_pow]
    exact hq
  rw [dot_scale]
  have h₁ := mul_le_mul_of_nonneg_left (one_le_len h.vj) h.eps_pos.le
  linarith

end Direction

def side (x : ℝ) : ℝ := if 0 < x then 1 else -1

/-- y is any new reading from the point c + σ(r u). b is the snapped
plane offset, and σ ∈ {−1,1} is unknown to the reader. -/
structure Scene (e r S : ℝ) (u v : Pt d) (j : Fin d)
    (c y : Pt d) (b σ : ℝ) : Prop extends Direction e r S u v j where
  sign : |σ| = 1
  offset : |b - dot v c| ≤ e/4
  noise : len (y - (c + σ • (r • u))) ≤ 1

variable {y : Pt d} {b σ : ℝ}

namespace Scene

variable (h : Scene e r S u v j c y b σ)
include h

theorem axial_obs :
    |(dot v y - b) - σ * dot v (r • u)| ≤ len v + e/4 := by
  have hnoise := (dot_bound v _).trans
    (mul_le_mul_of_nonneg_left h.noise (len_nn v))
  rw [mul_one, dot_sub, dot_add, dot_scale v (r • u)] at hnoise
  have hsum := abs_sub_le (dot v y - σ * dot v (r • u)) (dot v c) b
  rw [abs_sub_comm (dot v c) b] at hsum
  rw [show dot v y - b - σ * dot v (r • u) =
      dot v y - σ * dot v (r • u) - b by ring]
  rw [show dot v y - σ * dot v (r • u) - dot v c =
      dot v y - (dot v c + σ * dot v (r • u)) by ring] at hsum
  exact hsum.trans (add_le_add hnoise h.offset)

/-- No allowed observation is on the plane; even the sign is strict. -/
theorem sign_correct : 0 < σ * (dot v y - b) ∧ side (dot v y - b) = σ := by
  have hsep := h.toDirection.separation
  obtain ⟨hl, hr⟩ := abs_le.mp h.axial_obs
  rcases (abs_eq zero_le_one).mp h.sign with hs | hs
  · rw [hs] at hl ⊢
    have hp : 0 < dot v y - b := by linarith
    simp [side, hp]
  · rw [hs] at hr ⊢
    have hp : dot v y - b < 0 := by linarith
    simp [side, not_lt.mpr hp.le]
    linarith

theorem axial_grid {q : ℤ} (hq : |(q : ℝ)/2 - dot v (r • u)| ≤ 1/4) :
    |(|dot v y - b|) - (q : ℝ)/2| ≤ √(d : ℝ) + 1/2 := by
  have hp : 0 < dot v (r • u) := by
    have := h.toDirection.separation
    linarith [len_nn v, h.eps_pos]
  have h₁ := (abs_abs_sub_abs_le_abs_sub _ _).trans h.axial_obs
  rw [abs_mul, h.sign, one_mul, abs_of_pos hp] at h₁
  rw [abs_sub_comm] at hq
  exact (abs_sub_le _ (dot v (r • u)) _).trans
    ((add_le_add h₁ hq).trans (by linarith [h.eps_le, len_le_dim h.vmax]))

theorem projected_obs : len (proj v y - proj v c) ≤ 7/6 := by
  have hn := (proj_len (sq_pos h.vj) _).trans h.noise
  rw [proj_sub, proj_add, proj_scale v (r • u)] at hn
  let w := σ • proj v (r • u)
  have hw : len w ≤ 1/6 := by
    unfold w
    rw [len_scale, h.sign, one_mul]
    exact h.toDirection.transverse
  have ht := triangle (proj v y - (proj v c + w)) w
  rw [show proj v y - (proj v c + w) + w = proj v y - proj v c by module] at ht
  exact ht.trans (by change len (proj v y - (proj v c + w)) ≤ 1 at hn; linarith)

end Scene

/-- Nearest index in one congruence class, in units of the grid spacing. -/
def liftIndex (x : ℝ) (n a : ℤ) : ℤ :=
  a + n * ⌊(x - (a : ℝ)) / (n : ℝ) + 1/2⌋

theorem lift_correct {x : ℝ} {n i : ℤ} (h : 2 * |x - (i : ℝ)| < (n : ℝ)) :
    liftIndex x n (i % n) = i := by
  have hn : 0 < (n : ℝ) := by linarith [abs_nonneg (x - (i : ℝ))]
  have he : ((i % n : ℤ) : ℝ) + (n : ℝ) * ((i / n : ℤ) : ℝ) = (i : ℝ) := by
    exact_mod_cast (Int.emod_add_ediv i n)
  have hf : ⌊(x - ((i % n : ℤ) : ℝ)) / (n : ℝ) + 1/2⌋ = i / n := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ hn]
      linarith [neg_le_abs (x - (i : ℝ))]
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hn]
      linarith [le_abs_self (x - (i : ℝ))]
  rw [liftIndex, hf, Int.emod_add_ediv]

def axialPeriod (d : ℕ) : ℤ := ⌈4 * √(d : ℝ)⌉ + 3
def crossPeriod (d : ℕ) : ℤ := ⌈7 * ((d : ℝ)-1) / 3⌉ + 2

theorem dim_pos (hd : 2 ≤ d) : 1 ≤ (d : ℝ)-1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

namespace Scene

variable (h : Scene e r S u v j c y b σ)
include h

theorem axial_recovery {q : ℤ} (hq : |(q : ℝ)/2 - dot v (r • u)| ≤ 1/4) :
    liftIndex (2 * |dot v y - b|) (axialPeriod d) (q % axialPeriod d) = q := by
  apply lift_correct
  rw [show 2 * |dot v y - b| - (q : ℝ) = 2 * (|dot v y - b| - (q : ℝ)/2) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold axialPeriod
  push_cast
  linarith [h.axial_grid hq, Int.le_ceil (4 * √(d : ℝ))]

theorem transverse_recovery {i : Fin d} {a : ℤ}
    (ha : |(a : ℝ)/((d : ℝ)-1) - proj v c i| ≤ 1/(2*((d : ℝ)-1))) :
    liftIndex (((d : ℝ)-1) * proj v y i) (crossPeriod d) (a % crossPeriod d) = a := by
  have hd : 0 < (d : ℝ)-1 := by linarith [dim_pos h.dim]
  have ht := (coord _ i).trans h.projected_obs
  rw [Pi.sub_apply] at ht
  rw [abs_sub_comm] at ha
  have hu := (abs_sub_le (proj v y i) (proj v c i) _).trans (add_le_add ht ha)
  have hg := mul_le_mul_of_nonneg_left hu hd.le
  rw [mul_add, show ((d : ℝ)-1) * (1/(2*((d : ℝ)-1))) = 1/2 by field_simp] at hg
  nth_rw 1 [← abs_of_pos hd] at hg
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hd.ne'] at hg
  apply lift_correct
  unfold crossPeriod
  push_cast
  linarith [Int.le_ceil (7 * ((d : ℝ)-1) / 3)]

end Scene

/-- The axis coordinate is never transmitted among the transverse indices. -/
def residues (j : Fin d) (a : Fin d → ℤ) (i : Fin d) : ℤ :=
  if i = j then 0 else a i % crossPeriod d

def coarse (v : Pt d) (j : Fin d) (a : Fin d → ℤ) : Pt d :=
  complete v j (fun i => (a i : ℝ) / ((d : ℝ)-1))

def reconstruct (v : Pt d) (j : Fin d) (b σ : ℝ) (q : ℤ) (a : Fin d → ℤ) : Pt d :=
  coarse v j a + ((b - σ * ((q : ℝ)/2)) / sq v) • v

/-- Public reader. It sees y, the plane, and residue classes only. -/
def readFar (y v : Pt d) (j : Fin d) (b : ℝ) (Q : ℤ) (A : Fin d → ℤ) : Pt d :=
  reconstruct v j b (side (dot v y - b))
    (liftIndex (2 * |dot v y - b|) (axialPeriod d) Q)
    (fun i => liftIndex (((d : ℝ)-1) * proj v y i) (crossPeriod d) (A i))

theorem complete_congr {x z : Pt d} (v : Pt d)
    (h : ∀ i, i ≠ j → x i = z i) : complete v j x = complete v j z := by
  funext i
  by_cases hi : i = j
  · subst i
    have he : (∑ r ∈ Finset.univ.erase j, v r * x r) =
        ∑ r ∈ Finset.univ.erase j, v r * z r :=
      Finset.sum_congr rfl (fun r hr => by rw [h r (Finset.mem_erase.mp hr).1])
    simp [complete, he]
  · rw [complete_off _ _ hi, complete_off _ _ hi, h i hi]

/-- The only required information about the two coarse grids. -/
structure Grids (v c w : Pt d) (j : Fin d) (q : ℤ) (a : Fin d → ℤ) : Prop where
  axial : |(q : ℝ)/2 - dot v w| ≤ 1/4
  cross : ∀ i, i ≠ j → |(a i : ℝ)/((d : ℝ)-1) - proj v c i| ≤ 1/(2*((d : ℝ)-1))

variable {q : ℤ} {a : Fin d → ℤ}

theorem coarse_perp (hv : v j = 1) (a : Fin d → ℤ) : dot v (coarse v j a) = 0 :=
  complete_perp (by rw [hv]; norm_num : v j ≠ 0) _

theorem coarse_bound (hd : 2 ≤ d) (hv : v j = 1) (hm : ∀ i, |v i| ≤ 1)
    {w : Pt d} (hg : Grids v c w j q a) :
    sq (coarse v j a - proj v c) ≤ 1/2 := by
  have hp : dot v (coarse v j a - proj v c) = 0 := by
    rw [dot_sub, coarse_perp hv, proj_perp (sq_pos hv), sub_self]
  have hj : v j ≠ 0 := by simp [hv]
  have hmax : ∀ i, |v i| ≤ |v j| := by simpa [hv]
  have he := completed_sq hj hmax hp (t := 1/(2*((d : ℝ)-1))) (by
    intro i hi
    rw [Pi.sub_apply, coarse, complete_off _ _ hi]
    exact hg.cross i hi)
  have hdim := dim_pos hd
  have hd' : 0 < (d : ℝ)-1 := by linarith
  apply he.trans
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith

namespace Scene

variable (h : Scene e r S u v j c y b σ) (hg : Grids v c (r • u) j q a)
include h hg

theorem recover : readFar y v j b (q % axialPeriod d) (residues j a) =
    reconstruct v j b σ q a := by
  rw [readFar, h.sign_correct.2, h.axial_recovery hg.axial]
  unfold reconstruct coarse
  congr 1
  apply complete_congr
  intro i hi
  simp only [residues, if_neg hi, h.transverse_recovery (hg.cross i hi)]

theorem axial_error :
    |dot v (reconstruct v j b σ q a - (c - σ • (r • u)))| ≤ (1+e)/4 := by
  rw [dot_sub, reconstruct, dot_add, coarse_perp h.vj, dot_scale, dot_self,
    div_mul_cancel₀ _ (sq_pos h.vj).ne', dot_sub, dot_scale]
  have hh := (abs_sub_le (b - dot v c) 0 (σ * ((q : ℝ)/2 - dot v (r • u))))
  rw [sub_zero, zero_sub, abs_neg, abs_mul, h.sign, one_mul] at hh
  rw [show 0 + (b - σ * ((q : ℝ)/2)) - (dot v c - σ * dot v (r • u)) =
    b - dot v c - σ * ((q : ℝ)/2 - dot v (r • u)) by ring]
  exact hh.trans (by linarith [h.offset, hg.axial])

theorem cross_error :
    len (proj v (reconstruct v j b σ q a - (c - σ • (r • u)))) ≤ 3/4 + 1/6 := by
  have hv := sq_pos h.vj
  have hperp : proj v (coarse v j a) = coarse v j a := by
    simp [proj, coarse_perp h.vj]
  have hvv : proj v v = 0 := by simp [proj, dot_self, div_self hv.ne']
  have hp : len (coarse v j a - proj v c) ≤ 3/4 :=
    len_le _ (by norm_num) ((coarse_bound h.dim h.vj h.vmax hg).trans (by norm_num))
  have hu : len (σ • proj v (r • u)) ≤ 1/6 := by
    rw [len_scale, h.sign, one_mul]
    exact h.toDirection.transverse
  rw [proj_sub, reconstruct, proj_add, hperp, proj_scale, hvv, smul_zero, add_zero,
    proj_sub, proj_scale v (r • u), sub_sub_eq_add_sub, add_sub_right_comm]
  exact (triangle _ _).trans (add_le_add hp hu)

/-- The actual far reader, not an oracle supplied with the original grid
indices, estimates the opposite point with strict error below 1+e. -/
theorem far_correct :
    len (readFar y v j b (q % axialPeriod d) (residues j a) - (c - σ • (r • u))) < 1 + e := by
  rw [h.recover hg]
  let z := reconstruct v j b σ q a - (c - σ • (r • u))
  have h1 : sq (proj v z) ≤ (3/4+1/6)^2 := by
    rw [← len_sq]
    exact (sq_le_sq₀ (len_nn _) (by norm_num)).mpr (h.cross_error hg)
  have h2 : (dot v z)^2 / sq v ≤ ((1+e)/4)^2 := by
    apply le_trans (div_le_self (sq_nonneg _) (one_le_sq h.vj))
    exact sq_le_sq.mpr ((h.axial_error hg).trans (le_abs_self _))
  apply (sq_lt_sq₀ (len_nn _) (by linarith [h.eps_pos])).mp
  rw [len_sq, ← split_sq (sq_pos h.vj)]
  exact (add_le_add h1 h2).trans_lt (by nlinarith [sq_nonneg e, h.eps_pos])

end Scene

/-! ## Explicit writer and end-to-end correctness -/

/-- Nearest integer, with ties resolved toward the larger integer. -/
def index (x : ℝ) : ℤ := ⌊x + 1/2⌋
def snap (N x : ℝ) : ℝ := (index (N*x) : ℝ) / N

theorem index_error (x : ℝ) : |(index x : ℝ) - x| ≤ 1/2 := by
  unfold index
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x+1/2)],
    by linarith [Int.floor_le (x+1/2)]⟩

theorem snap_error (x : ℝ) (hN : 0 < S) : |snap S x - x| ≤ 1/(2*S) := by
  rw [snap, div_sub' hN.ne', abs_div, abs_of_pos hN]
  rw [show 1/(2*S) = (1/2)/S by ring]
  exact div_le_div_of_nonneg_right (index_error (S*x)) hN.le

theorem snap_fine (x : ℝ) (he : 0 < e) : |snap (2/e) x - x| ≤ e/4 := by
  apply (snap_error x (by positivity : 0 < 2/e)).trans
  field_simp
  norm_num

theorem snap_endpoint {N : ℕ} (hN : 0 < (N : ℝ)) {x : ℝ} (hx : x = 1 ∨ x = -1) :
    snap N x = x := by
  have hi : ∀ i : ℤ, index (i : ℝ) = i := by
    intro i
    rw [index, Int.floor_eq_iff]
    constructor <;> linarith
  rcases hx with rfl | rfl
  · rw [snap, mul_one, show index (N : ℝ) = N by simpa using hi N]
    simp [hN.ne']
  · have hn : index (-(N : ℝ)) = -(N : ℤ) := by simpa using hi (-(N : ℤ))
    rw [snap, mul_neg_one, hn]
    simp [hN.ne']

theorem snap_unit {N : ℕ} (hN : 0 < (N : ℝ)) {x : ℝ} (hx : |x| ≤ 1) :
    |snap N x| ≤ 1 := by
  have hm : Monotone (snap (N : ℝ)) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ hN.le
    apply Int.cast_le.mpr
    exact Int.floor_mono (add_le_add_right (mul_le_mul_of_nonneg_left hab hN.le) _)
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  have h1 := hm hl
  have h2 := hm hr
  rw [snap_endpoint hN (Or.inr rfl)] at h1
  rw [snap_endpoint hN (Or.inl rfl)] at h2
  exact abs_le.mpr ⟨h1, h2⟩

def nearN (d : ℕ) (e : ℝ) : ℕ := ⌈√((d : ℝ) * (d-1) / e)⌉₊
def farN (d : ℕ) (e R : ℝ) : ℕ :=
  max (max ⌈√(((d : ℝ)-1)/e)⌉₊ ⌈3*R*√((d : ℝ)-1)⌉₊) 1

/-- The near output itself is the near message. -/
def writeNear (u c : Pt d) (j : Fin d) (e : ℝ) : Pt d :=
  let z : Pt d := fun i => snap (nearN d e) (c i)
  let m := compensated u c z j
  Function.update m j (snap (2/e) (m j))

theorem writeNear_correct {a : ℝ} (hd : 2 ≤ d) (he : 0 < e) (ha : |a| ≤ 1+e/2)
    (hu : sq u = 1) (hj : 0 < u j) (hm : ∀ i, |u i| ≤ u j) (c : Pt d) :
    len (writeNear u c j e - (c + a • u)) ≤ 1+e := by
  have hd' : 0 < (d : ℝ)-1 := by linarith [dim_pos hd]
  have ht : 0 < (d : ℝ) * (d-1) / e := by
    have hd'' : 0 < (d : ℝ) := by linarith
    positivity
  have hN : 0 < (nearN d e : ℝ) := (Real.sqrt_pos.mpr ht).trans_le (Nat.le_ceil _)
  have hs : (d : ℝ) * (d-1) * (1/(nearN d e : ℝ))^2 ≤ e := by
    have h : √((d : ℝ) * (d-1) / e) ≤ (nearN d e : ℝ) := Nat.le_ceil _
    rw [Real.sqrt_le_iff, div_le_iff₀ he] at h
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    exact h.2.trans_eq (mul_comm _ _)
  have hz : ∀ i, i ≠ j → |snap (nearN d e) (c i) - c i| ≤ (1/(nearN d e : ℝ))/2 := by
    intro i _
    exact (snap_error _ hN).trans_eq (by ring)
  exact near he ha hu hj.ne' (by simpa [abs_of_pos hj]) hs hz (snap_fine _ he)

def slopes (N : ℕ) (u : Pt d) (j : Fin d) : Pt d :=
  fun i => snap N (u i / u j)

variable {R : ℝ}

theorem make_direction (hd : 2 ≤ d) (he : 0 < e) (he1 : e ≤ 1)
    (hr : 1+e/2 < r) (hR : r ≤ R) (hu : sq u = 1)
    (hj : 0 < u j) (hm : ∀ i, |u i| ≤ u j) :
    Direction e r (farN d e R) u (slopes (farN d e R) u j) j := by
  let N := farN d e R
  have hp : (1 : ℝ) ≤ N := by simp [N, farN, Nat.cast_max]
  have hN : 0 < (N : ℝ) := by linarith
  have hd' : 0 < (d : ℝ)-1 := by linarith [dim_pos hd]
  have hS : √(((d : ℝ)-1)/e) ≤ (N : ℝ) := by
    unfold N farN
    rw [Nat.cast_max, Nat.cast_max]
    exact le_max_of_le_left (le_max_of_le_left (Nat.le_ceil _))
  have hS' : 3*r*√((d : ℝ)-1) ≤ (N : ℝ) := by
    unfold N farN
    rw [Nat.cast_max, Nat.cast_max]
    apply le_max_of_le_left
    apply le_max_of_le_right
    exact (mul_le_mul_of_nonneg_right (by linarith : 3*r ≤ 3*R) (Real.sqrt_nonneg _)).trans
      (Nat.le_ceil _)
  refine ⟨hd, he, he1, hr, hu, hj, ?_, ?_, hN, ?_, ?_, ?_⟩
  · exact (snap_endpoint hN (Or.inl (div_self hj.ne'))).trans (div_self hj.ne')
  · intro i
    apply snap_unit hN
    rw [abs_div, abs_of_pos hj, div_le_iff₀ hj, one_mul]
    exact hm i
  · rw [Real.sqrt_le_iff, div_le_iff₀ he] at hS
    exact hS.2.trans_eq (mul_comm _ _)
  · have hr' : 0 < r := by linarith
    have hsq := (sq_le_sq₀ (by positivity) hN.le).mpr hS'
    rw [mul_pow, Real.sq_sqrt hd'.le, mul_pow] at hsq
    linarith
  · intro i _
    exact snap_error _ hN

structure PlaneData (d : ℕ) where
  normal : Pt d
  axis : Fin d
  offset : ℝ
  axial : ℤ
  transverse : Fin d → ℤ

def writeFar (u c : Pt d) (j : Fin d) (e R r : ℝ) : PlaneData d :=
  let v := slopes (farN d e R) u j
  let q := index (2 * dot v (r • u))
  let a := fun i => index (((d : ℝ)-1) * proj v c i)
  ⟨v, j, snap (2/e) (dot v c), q % axialPeriod d, residues j a⟩

/-- A single point in the near case; plane data in the far case. -/
def write (u c : Pt d) (j : Fin d) (e R r : ℝ) : Pt d ⊕ PlaneData d :=
  if r ≤ 1+e/2 then .inl (writeNear u c j e) else .inr (writeFar u c j e R r)

def read (y : Pt d) : Pt d ⊕ PlaneData d → Pt d
  | .inl z => z
  | .inr m => readFar y m.normal m.axis m.offset m.axial m.transverse

/-- End-to-end guarantee. The input pair is c ± r u, with j an oriented
dominant axis of u. Both possible survivor signs and the entire closed unit
noise ball are covered. R only needs to dominate r for this estimate.
No bound on message cardinality or floating-point roundoff is asserted. -/
theorem correct (hd : 2 ≤ d) (he : 0 < e) (he1 : e ≤ 1)
    (hr : 0 ≤ r) (hR : r ≤ R) (hu : sq u = 1)
    (hj : 0 < u j) (hm : ∀ i, |u i| ≤ u j) (hσ : |σ| = 1)
    (hy : len (y - (c + σ • (r • u))) ≤ 1) :
    len (read y (write u c j e R r) - (c - σ • (r • u))) ≤ 1+e := by
  unfold write
  split
  · rename_i hnear
    have ha : |-(σ*r)| ≤ 1+e/2 := by
      rw [abs_neg, abs_mul, hσ, abs_of_nonneg hr, one_mul]
      exact hnear
    rw [read, show c - σ • (r • u) = c + (-(σ*r)) • u by module]
    exact writeNear_correct hd he ha hu hj hm _
  · rename_i hfar
    let v := slopes (farN d e R) u j
    let q := index (2 * dot v (r • u))
    let a := fun i => index (((d : ℝ)-1) * proj v c i)
    have h : Scene e r (farN d e R) u v j c y (snap (2/e) (dot v c)) σ :=
      ⟨make_direction hd he he1 (not_le.mp hfar) hR hu hj hm, hσ, snap_fine _ he, hy⟩
    have hg : Grids v c (r • u) j q a := by
      constructor
      · change |snap 2 (dot v (r • u)) - dot v (r • u)| ≤ 1/4
        exact (snap_error _ (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
      · intro i _
        exact snap_error _ (by linarith [dim_pos hd] : 0 < (d : ℝ)-1)
    exact (h.far_correct hg).le


/-- Public ranges of the records. An inl point has one fine coordinate,
the others use the near grid. An inr message has bounded slopes, a fine
offset, and bounded residues. The unused transverse slot is always zero. -/
def InRange (R e : ℝ) : Pt d ⊕ PlaneData d → Prop
  | .inl z => ∃ j : Fin d, ∀ i, |z i| ≤ R+3/4 ∧
      ∃ k : ℤ, z i = (k : ℝ) / (if i = j then 2/e else (nearN d e : ℝ))
  | .inr m =>
      m.normal m.axis = 1 ∧
      (∀ i, |m.normal i| ≤ 1 ∧ ∃ k : ℤ, m.normal i = (k : ℝ) / (farN d e R : ℝ)) ∧
      |m.offset| ≤ √(d : ℝ)*R+1/4 ∧ (∃ k : ℤ, m.offset = (k : ℝ)/(2/e)) ∧
      (0 ≤ m.axial ∧ m.axial < axialPeriod d) ∧
      (∀ i, 0 ≤ m.transverse i ∧ m.transverse i < crossPeriod d) ∧ m.transverse m.axis = 0

theorem write_range (hd : 2 ≤ d) (he : 0 < e) (he1 : e ≤ 1)
    (hR : r ≤ R) (hu : sq u = 1) (hj : 0 < u j) (hm : ∀ i, |u i| ≤ u j)
    (hc : len c ≤ R) : InRange R e (write u c j e R r) := by
  unfold write
  split
  · let z := fun i => snap (nearN d e) (c i)
    let w := complete u j (z-c)
    have ht : 0 < (d : ℝ) * (d-1) / e := by
      have hd' : 0 < (d : ℝ)-1 := by linarith [dim_pos hd]
      have hd'' : 0 < (d : ℝ) := by linarith
      positivity
    have hN : 0 < (nearN d e : ℝ) := (Real.sqrt_pos.mpr ht).trans_le (Nat.le_ceil _)
    have hw : len w ≤ 1/2 := by
      have hsq := completed_sq hj.ne' (by simpa [abs_of_pos hj] : ∀ i, |u i| ≤ |u j|)
        (complete_perp hj.ne' (z-c)) (t := 1/(2*(nearN d e : ℝ))) (by
          intro i hi
          rw [complete_off _ _ hi]
          exact snap_error _ hN)
      apply len_le _ (by norm_num)
      apply hsq.trans
      have hs : √((d : ℝ) * (d-1) / e) ≤ (nearN d e : ℝ) := Nat.le_ceil _
      rw [Real.sqrt_le_iff, div_le_iff₀ he] at hs
      have hh := hs.2.trans (mul_le_of_le_one_right (sq_nonneg _) he1)
      field_simp
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hz : len (writeNear u c j e) ≤ R+3/4 := by
      let m := compensated u c z j
      have hm' : len m ≤ R+1/2 := (triangle c w).trans (add_le_add hc hw)
      have hfin : len (writeNear u c j e - m) ≤ e/4 := by
        change len (Function.update m j (snap (2/e) (m j)) - m) ≤ e/4
        rw [update_len]
        exact snap_fine _ he
      have hh := triangle (writeNear u c j e - m) m
      rw [sub_add_cancel] at hh
      linarith
    refine ⟨j, fun i => ⟨(coord _ i).trans hz, ?_⟩⟩
    by_cases hi : i = j
    · subst i
      rw [writeNear, Function.update_self, if_pos rfl]
      exact ⟨_, rfl⟩
    · rw [writeNear, Function.update_of_ne hi, if_neg hi]
      change ∃ k : ℤ, (c + w) i = (k : ℝ)/(nearN d e : ℝ)
      unfold w
      rw [Pi.add_apply, complete_off _ _ hi, Pi.sub_apply, add_sub_cancel]
      exact ⟨_, rfl⟩
  · rename_i hfar
    let v := slopes (farN d e R) u j
    have h := make_direction hd he he1 (not_le.mp hfar) hR hu hj hm
    have hb : |snap (2/e) (dot v c)| ≤ √(d : ℝ)*R+1/4 := by
      have hdv := (dot_bound v c).trans
        (mul_le_mul (len_le_dim h.vmax) hc (len_nn c) (Real.sqrt_nonneg _))
      have hh := abs_sub_le (snap (2/e) (dot v c)) (dot v c) 0
      rw [sub_zero, sub_zero] at hh
      linarith [snap_fine (dot v c) he]
    have hp : 0 < axialPeriod d := by
      apply (Int.cast_pos (R := ℝ)).mp
      unfold axialPeriod
      push_cast
      linarith [Int.le_ceil (4 * √(d : ℝ)), Real.sqrt_nonneg (d : ℝ)]
    have ht : 0 < crossPeriod d := by
      apply (Int.cast_pos (R := ℝ)).mp
      unfold crossPeriod
      push_cast
      linarith [Int.le_ceil (7 * ((d : ℝ)-1) / 3), dim_pos hd]
    refine ⟨h.vj, fun i => ⟨h.vmax i, ⟨_, rfl⟩⟩, hb, ⟨_, rfl⟩,
      ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩, ?_, ?_⟩
    · intro i
      simp only [writeFar, residues]
      split
      · exact ⟨le_rfl, ht⟩
      · exact ⟨Int.emod_nonneg _ ht.ne', Int.emod_lt_of_pos _ ht⟩
    · simp [writeFar, residues]

/-- Orient a half-difference w along a positive maximal coordinate.
The zero half-difference uses an arbitrary coordinate axis. -/
theorem orient (hd : 2 ≤ d) (w : Pt d) :
    ∃ (u : Pt d) (j : Fin d) (σ : ℝ), sq u = 1 ∧ 0 < u j ∧
    (∀ i, |u i| ≤ u j) ∧ |σ| = 1 ∧ σ • (len w • u) = w := by
  let i₀ : Fin d := ⟨0, by omega⟩
  by_cases hw : len w = 0
  · have hz : w = 0 := by
      funext i
      exact abs_eq_zero.mp (le_antisymm ((coord w i).trans hw.le) (abs_nonneg _))
    refine ⟨fun i => if i = i₀ then 1 else 0, i₀, 1, ?_, by simp, ?_, abs_one, ?_⟩
    · simp [sq]
    · intro i
      by_cases h : i = i₀ <;> simp [h]
    · rw [hw, zero_smul, smul_zero, hz]
  let a := (1 / len w) • w
  have ha : sq a = 1 := by
    unfold a
    rw [sq_scale, ← len_sq, ← mul_pow, one_div_mul_cancel hw, one_pow]
  obtain ⟨j, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|)
    ⟨i₀, Finset.mem_univ _⟩
  have hj : 0 < |a j| := by
    by_contra! hn
    have he : a = 0 := by
      funext i
      exact abs_eq_zero.mp (le_antisymm ((hm i (Finset.mem_univ i)).trans hn) (abs_nonneg _))
    simp [he, sq] at ha
  have he : len w • a = w := by
    unfold a
    rw [smul_smul, mul_one_div, div_self hw, one_smul]
  by_cases hs : 0 < a j
  · rw [abs_of_pos hs] at hm
    exact ⟨a, j, 1, ha, hs, fun i => hm i (Finset.mem_univ i), abs_one, by rwa [one_smul]⟩
  · rw [abs_of_nonpos (not_lt.mp hs)] at hm hj
    refine ⟨(-1 : ℝ) • a, j, -1, ?_, ?_, ?_, by simp, ?_⟩
    · rw [sq_scale, ha]; norm_num
    · simpa using hj
    · intro i
      simpa using hm i (Finset.mem_univ i)
    · simp [he]

/-- For two arbitrarily ordered old points in the closed R-ball, a single
bounded message works for either survivor, including coincident points. -/
theorem unordered {x z : Pt d} (hd : 2 ≤ d) (he : 0 < e) (he1 : e ≤ 1)
    (hx : len x ≤ R) (hz : len z ≤ R) :
    ∃ m : Pt d ⊕ PlaneData d, InRange R e m ∧
      (∀ y, len (y-x) ≤ 1 → len (read y m - z) ≤ 1+e) ∧
      (∀ y, len (y-z) ≤ 1 → len (read y m - x) ≤ 1+e) := by
  let c := (1/2 : ℝ) • (x+z)
  let w := (1/2 : ℝ) • (x-z)
  have hc : len c ≤ R := by
    unfold c
    rw [len_scale, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [triangle x z]
  have hw : len w ≤ R := by
    unfold w
    rw [len_scale, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h := triangle x ((-1 : ℝ) • z)
    rw [len_scale, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
    linarith
  obtain ⟨u, j, σ, hu, hj, hm, hσ, hs⟩ := orient hd w
  have ha : c + w = x := by unfold c w; module
  have hb : c - w = z := by unfold c w; module
  refine ⟨write u c j e R (len w), write_range hd he he1 hw hu hj hm hc, ?_, ?_⟩
  · intro y hy
    have hn : len (y - (c + σ • (len w • u))) ≤ 1 := by rwa [hs, ha]
    have h := correct hd he he1 (len_nn w) hw hu hj hm hσ hn
    rwa [hs, hb] at h
  · intro y hy
    have hn : len (y - (c + (-σ) • (len w • u))) ≤ 1 := by
      rwa [neg_smul, hs, ← sub_eq_add_neg, hb]
    have h := correct hd he he1 (len_nn w) hw hu hj hm ((abs_neg σ).trans hσ) hn
    rwa [neg_smul, hs, sub_neg_eq_add, ha] at h

#print axioms near
#print axioms Direction.separation
#print axioms Scene.sign_correct
#print axioms Scene.axial_recovery
#print axioms Scene.transverse_recovery
#print axioms Scene.far_correct
#print axioms correct
#print axioms write_range
#print axioms unordered

end Plane
