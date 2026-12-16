import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite scale weights

The dyadic sum and the passage from a one-scale lower bound to decay are
proved here. Integrals can be represented abstractly by sequences V and C.
A separate finite model uses decreasing nonnegative masses on finitely
many atoms. The proof excludes measure theory, slicing and the construction of
good rectangles. The last section checks the conditional error bounds.
-/

namespace ScaleWeights

open Finset

noncomputable def ψ (u : ℝ) : ℝ := min u (1 / u)

@[simp] theorem psi_zero : ψ 0 = 0 := by simp [ψ]

theorem psi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ ψ u :=
  le_min hu (div_nonneg zero_le_one hu)

/-- This potential gives 3 instead of the convenient upper bound 4. -/
private noncomputable def P (u : ℝ) : ℝ := if u ≤ 1 then 3 - u else 2 / u

private theorem potential_bounds {u : ℝ} (hu : 0 ≤ u) : 0 ≤ P u ∧ P u ≤ 3 := by
  unfold P
  split
  · constructor <;> linarith
  · rename_i h
    have hp : 0 < u := by linarith
    exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩

private theorem potential_step (u : ℝ) : ψ u + P (2 * u) ≤ P u := by
  by_cases h : u ≤ 1
  · rw [P, P, if_pos h]
    have hmin : ψ u ≤ u := min_le_left _ _
    split
    · linarith
    · rename_i h2
      have hp : 0 < u := by linarith
      have hcross : 2 / (2 * u) ≤ 3 - 2 * u := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * u)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge h2))]
      linarith
  · have h2 : ¬ 2 * u ≤ 1 := by linarith
    rw [P, P, if_neg h, if_neg h2]
    have hp : 0 < u := by linarith
    calc
      _ ≤ 1 / u + 2 / (2 * u) := add_le_add (min_le_right u (1 / u)) le_rfl
      _ = 2 / u := by field_simp; ring

private theorem telescoping (u : ℝ) (T : ℕ) :
    (∑ j ∈ range T, ψ (2 ^ j * u)) + P (2 ^ T * u) ≤ P u := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, pow_succ', mul_assoc]
    linarith only [ih, potential_step (2 ^ T * u)]

theorem dyadic_sum {u : ℝ} (hu : 0 ≤ u) (T : ℕ) :
    ∑ j ∈ range T, ψ (2 ^ j * u) ≤ 3 := by
  have hp := (potential_bounds (by positivity : 0 ≤ 2 ^ T * u)).1
  linarith only [hp, (potential_bounds hu).2, telescoping u T]

theorem dyadic_sum_four {u : ℝ} (hu : 0 ≤ u) (T : ℕ) :
    ∑ j ∈ range T, ψ (2 ^ j * u) ≤ 4 :=
  (dyadic_sum hu T).trans (by norm_num)

/-- Number of layers in one block for K ≥ 1 and 0 < c ≤ 1. -/
noncomputable def block (K c : ℝ) : ℕ := ⌈8 * √K / c⌉₊

theorem block_bounds {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) :
    8 * √K ≤ (block K c : ℝ) * c ∧ (block K c : ℝ) * c ≤ 9 * √K := by
  have hs := Real.one_le_sqrt.mpr hK
  have hq : 0 ≤ 8 * √K / c := by positivity
  refine ⟨(div_le_iff₀ hc).mp (Nat.le_ceil _), ?_⟩
  have hceil : (block K c : ℝ) < 8 * √K / c + 1 := Nat.ceil_lt_add_one hq
  have he : ((block K c : ℝ) - 1) * c < 8 * √K :=
    (lt_div_iff₀ hc).mp (by linarith only [hceil])
  linarith only [he, hc', hs]

/-- V is occupied mass, C is its weighted charge. The one-scale input is
only needed at levels below the final level J. -/
structure Scales (V C : ℕ → ℝ) (K c : ℝ) (J : ℕ) : Prop where
  nonneg : ∀ j, 0 ≤ V j
  decreasing : Antitone V
  lower : ∀ j, j < J → c * V j ≤ √K * C j
  upper : ∀ a T, a + T ≤ J → ∑ k ∈ range T, C (a + k) ≤ 4 * V a

namespace Scales

variable {V C : ℕ → ℝ} {K c : ℝ} {J : ℕ} (S : Scales V C K c J)

include S

/-- One block halves occupied mass. The upper bound may come from
finite sums below, or from an independently justified integral estimate. -/
theorem halve (hK : 1 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) (a : ℕ)
    (ha : a + block K c ≤ J) : 2 * V (a + block K c) ≤ V a := by
  let T := block K c
  have hs : 0 < √K := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hK)
  have hsum : ∑ _k ∈ range T, c * V (a + T) ≤ ∑ k ∈ range T, √K * C (a + k) := by
    refine sum_le_sum (fun k hk => ?_)
    have hlt : a + k < a + T := Nat.add_lt_add_left (mem_range.mp hk) a
    exact (mul_le_mul_of_nonneg_left (S.decreasing hlt.le) hc.le).trans
      (S.lower (a + k) (hlt.trans_le ha))
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left (S.upper a T ha) hs.le)
  have hfloor := mul_le_mul_of_nonneg_right (block_bounds hK hc hc').1 (S.nonneg (a + T))
  apply le_of_mul_le_mul_left _ hs
  change √K * (2 * V (a + T)) ≤ √K * V a
  linarith only [htotal, hfloor]

theorem iterate (hK : 1 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) (m : ℕ)
    (hm : m * block K c ≤ J) : 2 ^ m * V (m * block K c) ≤ V 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at hm ⊢
    have hprev := ih (le_trans (Nat.le_add_right _ _) hm)
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (S.halve hK hc hc' _ hm) (by positivity)).trans hprev


/-- Integer form of the exponent c / (9 √K) in (6). The floor loses
strictly less than one doubling. Real powers are not needed. -/
theorem decay (hK : 1 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) :
    2 ^ ⌊(J : ℝ) * c / (9 * √K)⌋₊ * V J ≤ V 0 := by
  let m := ⌊(J : ℝ) * c / (9 * √K)⌋₊
  have hs : 0 < √K := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hK)
  have hf : (m : ℝ) * (9 * √K) ≤ J * c :=
    (le_div_iff₀ (by positivity : 0 < 9 * √K)).mp (Nat.floor_le (by positivity))
  have hbound := (mul_le_mul_of_nonneg_left (block_bounds hK hc hc').2
    (Nat.cast_nonneg (α := ℝ) m)).trans hf
  rw [← mul_assoc] at hbound
  have hm : m * block K c ≤ J := by
    exact_mod_cast le_of_mul_le_mul_right hbound hc
  exact (mul_le_mul_of_nonneg_left (S.decreasing hm) (by positivity : 0 ≤ (2 : ℝ) ^ m)).trans
    (S.iterate hK hc hc' m hm)

end Scales

/-- A finite analogue of nested occupied regions. For example, each
atom's mass can be fixed until the first level where that atom disappears. -/
structure Atoms (α : Type*) where
  support : Finset α
  mass : ℕ → α → ℝ
  initial : α → ℝ
  nonneg : ∀ j x, 0 ≤ mass j x
  decreasing : ∀ x, Antitone (fun j => mass j x)
  initial_nonneg : ∀ x, 0 ≤ initial x

namespace Atoms

variable {α : Type*} (A : Atoms α)

noncomputable def volume (j : ℕ) : ℝ := ∑ x ∈ A.support, A.mass j x

noncomputable def charge (j : ℕ) : ℝ :=
  ∑ x ∈ A.support, A.mass j x * ψ (2 ^ j * A.initial x)

theorem total_charge (a T : ℕ) :
    ∑ k ∈ range T, A.charge (a + k) ≤ 4 * A.volume a := by
  unfold charge volume
  rw [sum_comm, mul_sum]
  refine sum_le_sum (fun x _ => ?_)
  have hu : 0 ≤ 2 ^ a * A.initial x := mul_nonneg (by positivity) (A.initial_nonneg x)
  calc
    _ ≤ ∑ k ∈ range T, A.mass a x * ψ (2 ^ k * (2 ^ a * A.initial x)) := by
      refine sum_le_sum (fun k _ => ?_)
      rw [Nat.add_comm a k, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right (A.decreasing x (Nat.le_add_left a k))
        (psi_nonneg (mul_nonneg (by positivity) hu))
    _ ≤ 4 * A.mass a x := by
      rw [← mul_sum, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (dyadic_sum_four hu T) (A.nonneg a x)

theorem scales {J : ℕ} {K c : ℝ}
    (h : ∀ j, j < J → c * A.volume j ≤ √K * A.charge j) :
    Scales A.volume A.charge K c J where
  nonneg j := sum_nonneg (fun x _ => A.nonneg j x)
  decreasing := fun _ _ hij => sum_le_sum (fun x _ => A.decreasing x hij)
  lower := h
  upper := fun a T _ => A.total_charge a T

theorem decay {J : ℕ} {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hc' : c ≤ 1)
    (h : ∀ j, j < J → c * A.volume j ≤ √K * A.charge j) :
    2 ^ ⌊(J : ℝ) * c / (9 * √K)⌋₊ * A.volume J ≤ A.volume 0 :=
  (A.scales h).decay hK hc hc'

end Atoms



/-! ## Constants after (5)

A permutation lists the successor of each boundary node. The hypotheses
below are the triangle inequality and the bound on the alternating form.
The quantitative estimates use no compactness or measure theory.
-/

structure Geometry (E : Type*) [AddCommGroup E] where
  len : E → ℝ
  nonneg (x : E) : 0 ≤ len x
  triangle (x y : E) : len (x + y) ≤ len x + len y
  reverse (x y : E) : len (x - y) = len (y - x)
  ω : E → E → ℝ
  sub_left (x y z : E) : ω (x - y) z = ω x z - ω y z
  skew (x y : E) : ω x y = -ω y x
  bound (x y : E) : |ω x y| ≤ len x * len y

namespace Geometry

variable {E ι : Type*} [AddCommGroup E] (G : Geometry E)

/-- Cost of a perturbed edge including the noise term. -/
private theorem cost_edge {a a' b b' : E} {r s σ : ℝ}
    (ha : G.len (a' - a) ≤ r / 2) (hb : G.len (b - a) ≤ r)
    (hb' : G.len (b' - a') ≤ s) (hσ : 0 ≤ σ) (hσr : σ ≤ r) :
    G.len (b' - b) ^ 2 + σ ^ 2 ≤ 19/4 * r ^ 2 + 5/2 * s ^ 2 := by
  have htriangle (x y z : E) : G.len (x - z) ≤ G.len (x - y) + G.len (y - z) := by
    simpa only [sub_add_sub_cancel] using G.triangle (x - y) (y - z)
  have hd : G.len (b' - b) ≤ 3/2 * r + s := by
    rw [G.reverse b a] at hb
    linarith only [htriangle b' a' b, htriangle a' a b, ha, hb, hb']
  have hd2 := (sq_le_sq₀ (G.nonneg _) ((G.nonneg _).trans hd)).mpr hd
  have hσ2 := (sq_le_sq₀ hσ (hσ.trans hσr)).mpr hσr
  nlinarith only [hd2, hσ2, sq_nonneg (r - s)]

private theorem sub_right (x y z : E) : G.ω x (y - z) = G.ω x y - G.ω x z := by
  rw [G.skew, G.sub_left, G.skew y x, G.skew z x]
  ring

/-- Subtract a discrete difference, which sums to zero around the boundary.
This avoids dependence on the absolute positions of the vertices. -/
private theorem area_edge {a a' b b' : E} {r s : ℝ}
    (ha : G.len (a' - a) ≤ r / 2) (hb : G.len (b - a) ≤ r)
    (hb' : G.len (b' - a') ≤ s) :
    |G.ω b b' - G.ω a a' + (G.ω a b - G.ω a' b')| ≤
      5/4 * r ^ 2 + 3/4 * s ^ 2 := by
  have hident : G.ω b b' - G.ω a a' + (G.ω a b - G.ω a' b') =
      G.ω (b - a) (a' - a) + G.ω (a - a') (b' - a') + G.ω (b - a) (b' - a') := by
    simp only [G.sub_left, G.sub_right]
    have hz (x : E) : G.ω x x = 0 := by linarith only [G.skew x x]
    rw [hz a, hz a', G.skew b a]
    ring
  have hp : 0 ≤ r := (G.nonneg _).trans hb
  have h₁ := (G.bound _ _).trans (mul_le_mul hb ha (G.nonneg _) hp)
  have h₂ := (G.bound _ _).trans
    (mul_le_mul ((G.reverse a a').le.trans ha) hb' (G.nonneg _) (by positivity))
  have h₃ := (G.bound _ _).trans (mul_le_mul hb hb' (G.nonneg _) hp)
  rw [hident]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h₃).trans ?_)
  nlinarith only [h₁, h₂, sq_nonneg (r - s)]


variable [Fintype ι] (s : Equiv.Perm ι)

noncomputable def area (a : ι → E) : ℝ := 1/2 * ∑ i, G.ω (a i) (a (s i))

noncomputable def cost (b : ι → E) (σ : ℝ) : ℝ :=
  ∑ i, (G.len (b (s i) - b i) ^ 2 + σ ^ 2)

theorem cost_bound {a b : ι → E} {r : ι → ℝ} {σ : ℝ}
    (ha : ∀ i, G.len (a (s i) - a i) ≤ r i / 2)
    (hb : ∀ i, G.len (b i - a i) ≤ r i) (hσ : 0 ≤ σ) (hσr : ∀ i, σ ≤ r i) :
    G.cost s b σ ≤ 29/4 * ∑ i, r i ^ 2 := by
  calc
    _ ≤ ∑ i, (19/4 * r i ^ 2 + 5/2 * r (s i) ^ 2) :=
      sum_le_sum (fun i _ => G.cost_edge (ha i) (hb i) (hb (s i)) hσ (hσr i))
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp s (fun i => r i ^ 2)]
      ring

theorem area_change {a b : ι → E} {r : ι → ℝ}
    (ha : ∀ i, G.len (a (s i) - a i) ≤ r i / 2)
    (hb : ∀ i, G.len (b i - a i) ≤ r i) :
    |G.area s b - G.area s a| ≤ ∑ i, r i ^ 2 := by
  have h : |∑ i, (G.ω (b i) (b (s i)) - G.ω (a i) (a (s i)) +
      (G.ω (a i) (b i) - G.ω (a (s i)) (b (s i))))| ≤
      ∑ i, (5/4 * r i ^ 2 + 3/4 * r (s i) ^ 2) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ =>
      G.area_edge (ha i) (hb i) (hb (s i))))
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      Equiv.sum_comp s (fun i => G.ω (a i) (b i)), sub_self, add_zero,
      sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp s (fun i => r i ^ 2)] at h
  unfold area
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [h]

/-- Under the loop constraint (2) on the displaced polygon, the
original area is at most (33/4) K times the sum of squared radii. -/
theorem area_bound {a b : ι → E} {r : ι → ℝ} {K σ : ℝ}
    (ha : ∀ i, G.len (a (s i) - a i) ≤ r i / 2)
    (hb : ∀ i, G.len (b i - a i) ≤ r i) (hσ : 0 ≤ σ) (hσr : ∀ i, σ ≤ r i)
    (hK : 1 ≤ K) (hloop : |G.area s b| ≤ K * G.cost s b σ) :
    |G.area s a| ≤ 33/4 * K * ∑ i, r i ^ 2 := by
  have he := abs_sub_abs_le_abs_sub (G.area s a) (G.area s b)
  rw [abs_sub_comm] at he
  have herr := he.trans (G.area_change s ha hb)
  have hcost := mul_le_mul_of_nonneg_left (G.cost_bound s ha hb hσ hσr)
    (zero_le_one.trans hK)
  have hA : 0 ≤ ∑ i, r i ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  linarith only [herr, hcost, hloop, mul_le_mul_of_nonneg_right hK hA]

/-- The one-edge height constraint in alternating coordinates implies
the loop constraint by cancellation. For ω(v,v') = t·x' - t'·x take
F(v) = f(v) - (t·x)/2. -/
theorem loop {b : ι → E} {K σ : ℝ} (F : ι → ℝ)
    (h : ∀ i, |F (s i) - F i - (1/2) * G.ω (b i) (b (s i))| ≤
       K * (G.len (b (s i) - b i) ^ 2 + σ ^ 2)) :
    |G.area s b| ≤ K * G.cost s b σ := by
  have hsum : |∑ i, (F (s i) - F i - (1/2) * G.ω (b i) (b (s i)))| ≤
      ∑ i, K * (G.len (b (s i) - b i) ^ 2 + σ ^ 2) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => h i))
  rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp s F, sub_self,
      zero_sub, abs_neg, ← mul_sum, ← mul_sum] at hsum
  exact hsum

/-- Numerical accounting from the aggregate full-step and short-step
bounds. The selection and construction of the steps are external inputs. -/
theorem radius_budget {A full c τ : ℝ}
    (hfull : full ≤ 4 * (32 * c * τ ^ 2))
    (htail : A ≤ full + 9/4 * full) :
    A ≤ 416 * c * τ ^ 2 := by
  linarith only [hfull, htail]

/-- With (5) as input, the loop bound contradicts area at least L²/4
when c ≤ 2⁻¹⁴. The existence of the nodes is not asserted. -/
theorem rectangle_impossible {a b : ι → E} {r : ι → ℝ} {K σ L c : ℝ}
    (ha : ∀ i, G.len (a (s i) - a i) ≤ r i / 2)
    (hb : ∀ i, G.len (b i - a i) ≤ r i) (hσ : 0 ≤ σ) (hσr : ∀ i, σ ≤ r i)
    (hK : 1 ≤ K) (hloop : |G.area s b| ≤ K * G.cost s b σ)
    (hL : 0 < L) (hc : c ≤ 1 / 16384)
    (hA : ∑ i, r i ^ 2 ≤ 416 * c * (L / √K) ^ 2)
    (hrect : L ^ 2 / 4 ≤ |G.area s a|) : False := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hτ : K * (L / √K) ^ 2 = L ^ 2 := by
    rw [div_pow, Real.sq_sqrt hKpos.le]
    field_simp
  have harea := G.area_bound s ha hb hσ hσr hK hloop
  have hsmall : L ^ 2 / 4 ≤ 3432 * c * L ^ 2 := by
    calc
      _ ≤ 33/4 * K * (416 * c * (L / √K) ^ 2) := (hrect.trans harea).trans
        (mul_le_mul_of_nonneg_left hA (by positivity))
      _ = 3432 * c * (K * (L / √K) ^ 2) := by ring
      _ = _ := by rw [hτ]
  linarith only [hsmall, mul_le_mul_of_nonneg_right hc (sq_nonneg L), sq_pos_of_pos hL]

end Geometry

#print axioms dyadic_sum
#print axioms dyadic_sum_four
#print axioms block_bounds
#print axioms Scales.halve
#print axioms Scales.iterate
#print axioms Scales.decay
#print axioms Atoms.decay
#print axioms Geometry.loop
#print axioms Geometry.radius_budget
#print axioms Geometry.cost_bound
#print axioms Geometry.area_change
#print axioms Geometry.rectangle_impossible

end ScaleWeights
