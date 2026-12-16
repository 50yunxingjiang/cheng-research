import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# The staircase lower bound

We work with the reduced, sorted real-valued tables for the staircase lower bound.
L denotes λ. We assume n,k ≥ 1 and 0 < ε < A ≤ L, and set M = nL+A,
P = nL+ε and b = ⌈A/ε⌉−1.
Indices of both input and output tables start at zero. A deletion plan is a
partition of the original positions into two increasing lists. A clash means
that two plans keep entries within L coordinatewise and leave a gap greater
than P at some common rank of the missing lists.

This file constructs the tables and the deletion plans, proves the tables distinct, counts them,
and proves the lower bound for any finite code separating clashes. It does
not derive the clash criterion from noisy observations or prove an upper bound.
-/

namespace Ladder

/-- Increasing lists of kept and deleted positions, accounting for every slot. -/
structure Plan (n k : ℕ) where
  keep : Fin n → Fin (n + k)
  lost : Fin k → Fin (n + k)
  keep_inc : StrictMono keep
  lost_inc : StrictMono lost
  disjoint : ∀ i j, keep i ≠ lost j
  covers : ∀ u, (∃ i, keep i = u) ∨ (∃ j, lost j = u)

/-- Keep a contiguous block of n entries starting at r. -/
def block (n k r : ℕ) (hr : r ≤ k) : Plan n k where
  keep i := ⟨r + i.val, by omega⟩
  lost j := ⟨if j.val < r then j.val else j.val + n, by split <;> omega⟩
  keep_inc := by
    intro i j hij
    change r + i.val < r + j.val
    omega
  lost_inc := by
    intro i j hij
    change (if i.val < r then i.val else i.val + n) <
      (if j.val < r then j.val else j.val + n)
    split <;> split <;> omega
  disjoint := by
    intro i j heq
    have h := congrArg Fin.val heq
    change r + i.val = (if j.val < r then j.val else j.val + n) at h
    split at h <;> omega
  covers := by
    intro u
    by_cases h : u.val < r
    · right
      refine ⟨⟨u.val, by omega⟩, Fin.ext ?_⟩
      exact if_pos h
    by_cases h' : u.val < r + n
    · left
      refine ⟨⟨u.val - r, by omega⟩, Fin.ext ?_⟩
      change r + (u.val - r) = u.val
      omega
    · right
      refine ⟨⟨u.val - n, by omega⟩, Fin.ext ?_⟩
      change (if u.val - n < r then u.val - n else u.val - n + n) = u.val
      split <;> omega

structure Params where
  n : ℕ
  k : ℕ
  L : ℝ
  A : ℝ
  ε : ℝ
  hn : 0 < n
  hk : 0 < k
  hε : 0 < ε
  hA : ε < A
  hL : A ≤ L

noncomputable section

namespace Params

variable (p : Params)

def M : ℝ := p.n * p.L + p.A
def P : ℝ := p.n * p.L + p.ε
def b : ℕ := ⌈p.A / p.ε⌉₊ - 1
def h : ℝ := p.A / p.b
def lastStage : ℕ := (p.n + 1) * p.b

theorem b_pos : 0 < p.b := by
  have hc : 1 < ⌈p.A / p.ε⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, lt_div_iff₀ p.hε, one_mul]
    exact p.hA
  unfold b
  omega

theorem h_gt : p.ε < p.h := by
  have hc : p.b < ⌈p.A / p.ε⌉₊ := by
    have hb := p.b_pos
    unfold b at *
    omega
  have hbr : (0 : ℝ) < p.b := Nat.cast_pos.mpr p.b_pos
  rw [h, lt_div_iff₀ hbr, mul_comm]
  exact (lt_div_iff₀ p.hε).mp (Nat.lt_ceil.mp hc)

theorem h_pos : 0 < p.h := p.hε.trans p.h_gt
theorem L_pos : 0 < p.L := (p.hε.trans p.hA).trans_le p.hL

theorem width : (p.b : ℝ) * p.h = p.A := by
  rw [h, mul_comm, div_mul_cancel₀]
  exact (Nat.cast_pos.mpr p.b_pos).ne'

/-- The extra index is the very last stage of group zero. -/
abbrev Index := Option (Fin p.k × Fin p.lastStage)

def group : p.Index → ℕ
  | none => 0
  | some z => z.1.val

def stage : p.Index → ℕ
  | none => p.lastStage
  | some z => z.2.val

theorem count : Fintype.card p.Index = 1 + p.k * (p.n + 1) * p.b := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    lastStage, mul_assoc, add_comm]

theorem group_lt (z : p.Index) : p.group z < p.k := by
  cases z with
  | none => exact p.hk
  | some z => exact z.1.isLt

theorem stage_le (z : p.Index) : p.stage z ≤ p.lastStage := by
  cases z with
  | none => exact le_rfl
  | some z => exact z.2.isLt.le

theorem stage_lt {z : p.Index} (hg : 0 < p.group z) : p.stage z < p.lastStage := by
  cases z with
  | none => exact absurd hg (lt_irrefl 0)
  | some z => exact z.2.isLt

theorem index_ext {x y : p.Index} (hg : p.group x = p.group y)
    (hs : p.stage x = p.stage y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact absurd hs (Fin.isLt _).ne'
  · exact absurd hs (Fin.isLt _).ne
  · exact congrArg some (Prod.ext (Fin.ext hg) (Fin.ext hs))

def offset (s i : ℕ) : ℝ := ((s + i) / (p.n + 1) : ℕ) * p.h
def step (s i : ℕ) : ℝ := i * p.L + p.offset s i

theorem offset_mono {s t i j : ℕ} (hle : s + i ≤ t + j) :
    p.offset s i ≤ p.offset t j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_div_right hle)) p.h_pos.le

theorem offset_nonneg (s i : ℕ) : 0 ≤ p.offset s i :=
  mul_nonneg (Nat.cast_nonneg _) p.h_pos.le

theorem offset_le {s i : ℕ} (hs : s ≤ p.lastStage) (hi : i ≤ p.n) :
    p.offset s i ≤ p.A := by
  have hd : (s + i) / (p.n + 1) < p.b + 1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), add_mul, one_mul, mul_comm p.b]
    exact Nat.add_lt_add_of_le_of_lt hs (Nat.lt_succ_of_le hi)
  rw [← p.width]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ hd)) p.h_pos.le

theorem step_mono (s : ℕ) {i j : ℕ} (hij : i ≤ j) : p.step s i ≤ p.step s j :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) p.L_pos.le)
    (p.offset_mono (Nat.add_le_add_left hij s))

theorem step_bounds {s i : ℕ} (hs : s ≤ p.lastStage) (hi : i ≤ p.n) :
    0 ≤ p.step s i ∧ p.step s i ≤ p.M :=
  ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) p.L_pos.le) (p.offset_nonneg s i),
    add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p.L_pos.le)
      (p.offset_le hs hi)⟩

/-- Within one group the lower stage loses its first step, the higher its last. -/
theorem same_keep {s t i : ℕ} (hst : s < t) (ht : t ≤ p.lastStage) (hi : i < p.n) :
    |p.step s (i + 1) - p.step t i| ≤ p.L := by
  have hu : p.offset s (i + 1) ≤ p.offset t i := p.offset_mono (by omega)
  have hv := (p.offset_le ht hi.le).trans p.hL
  have hw := p.offset_nonneg s (i + 1)
  rw [abs_sub_le_iff, step, step, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [hu, hv, hw, p.L_pos]

theorem same_gap {s t : ℕ} (hst : s < t) : p.P < p.step t p.n - p.step s 0 := by
  have hd : s / (p.n + 1) + 1 ≤ (t + p.n) / (p.n + 1) := by
    rw [← Nat.add_div_right s (Nat.succ_pos p.n)]
    exact Nat.div_le_div_right (by omega)
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd) p.h_pos.le
  rw [Nat.cast_add, Nat.cast_one] at he
  simp only [P, step, offset, Nat.cast_zero, zero_mul, zero_add, add_zero]
  linarith only [he, p.h_gt]

/-- Across groups both tables lose their first step. -/
theorem cross_keep {s t i : ℕ} (hs : s ≤ p.lastStage) (ht : t ≤ p.lastStage)
    (hi : i ≤ p.n) : |p.step s i - p.step t i| ≤ p.L := by
  rw [abs_sub_le_iff, step, step]
  constructor <;> linarith only [p.offset_le hs hi, p.offset_le ht hi,
    p.offset_nonneg s i, p.offset_nonneg t i, p.hL]

theorem cross_gap {t : ℕ} (ht : t < p.lastStage) : p.P < p.M - p.step t 0 := by
  have hd : t / (p.n + 1) < p.b := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), mul_comm]
    exact ht
  have he := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt hd)) p.h_pos.le
  rw [Nat.cast_succ, p.width] at he
  simp only [P, M, step, offset, Nat.cast_zero, zero_mul, zero_add, add_zero]
  linarith only [he, p.h_gt]

/-- Prefix of zeros, staircase of n+1 entries, suffix of M's. -/
def row (z : p.Index) (u : Fin (p.n + p.k)) : ℝ :=
  if u.val < p.group z then 0
  else if u.val ≤ p.group z + p.n then p.step (p.stage z) (u.val - p.group z)
  else p.M

theorem row_zero {z : p.Index} {u : Fin (p.n + p.k)} (hu : u.val < p.group z) :
    p.row z u = 0 := if_pos hu

theorem row_step {z : p.Index} {u : Fin (p.n + p.k)} {i : ℕ}
    (hu : u.val = p.group z + i) (hi : i ≤ p.n) :
    p.row z u = p.step (p.stage z) i := by
  rw [row, if_neg (by omega), if_pos (by omega), hu, Nat.add_sub_cancel_left]

theorem row_end {z : p.Index} {u : Fin (p.n + p.k)} (hu : p.group z + p.n < u.val) :
    p.row z u = p.M := by
  rw [row, if_neg (by omega), if_neg (by omega)]

theorem row_bounds (z : p.Index) (u : Fin (p.n + p.k)) :
    0 ≤ p.row z u ∧ p.row z u ≤ p.M := by
  have hM : 0 ≤ p.M :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) p.L_pos.le) (p.hε.trans p.hA).le
  unfold row
  split
  · exact ⟨le_rfl, hM⟩
  split
  · exact p.step_bounds (p.stage_le z) (by omega)
  · exact ⟨hM, le_rfl⟩

theorem row_mono (z : p.Index) : Monotone (p.row z) := by
  intro u v huv
  by_cases hu : u.val < p.group z
  · rw [p.row_zero hu]
    exact (p.row_bounds z v).1
  by_cases hv : p.group z + p.n < v.val
  · rw [p.row_end hv]
    exact (p.row_bounds z u).2
  rw [row, if_neg hu, if_pos (by omega), row, if_neg (by omega), if_pos (by omega)]
  exact p.step_mono _ (by omega)

/-- Advancing even one stage increases some coordinate strictly. Choose the
coordinate where s+i is the last integer before a multiple of n+1. -/
theorem advance {s t : ℕ} (hst : s < t) : ∃ i ≤ p.n, p.step s i < p.step t i := by
  have hden : 0 < p.n + 1 := Nat.succ_pos _
  let i := p.n - s % (p.n + 1)
  let q := s / (p.n + 1) + 1
  have he : s + i + 1 = q * (p.n + 1) := by
    unfold q i
    rw [add_mul, one_mul, mul_comm (s / (p.n + 1))]
    have hm := Nat.mod_add_div s (p.n + 1)
    have hr := Nat.mod_lt s hden
    omega
  have hlo : (s + i) / (p.n + 1) < q :=
    (Nat.div_lt_iff_lt_mul hden).mpr (by omega)
  have hhi : q ≤ (t + i) / (p.n + 1) :=
    (Nat.le_div_iff_mul_le hden).mpr (by omega)
  refine ⟨i, Nat.sub_le _ _, ?_⟩
  unfold step offset
  exact add_lt_add_left (mul_lt_mul_of_pos_right
    (Nat.cast_lt.mpr (hlo.trans_le hhi)) p.h_pos) _

theorem same_ne {x y : p.Index} (hg : p.group x = p.group y)
    (hs : p.stage x < p.stage y) : p.row x ≠ p.row y := by
  obtain ⟨i, hi, hstep⟩ := p.advance hs
  have hx := p.group_lt x
  let u : Fin (p.n + p.k) := ⟨p.group x + i, by omega⟩
  intro he
  have hu := congrFun he u
  rw [p.row_step (i := i) rfl hi, p.row_step (congrArg (· + i) hg) hi] at hu
  exact hstep.ne hu

theorem cross_ne {x y : p.Index} (hg : p.group x < p.group y) :
    p.row x ≠ p.row y := by
  have hy := p.group_lt y
  have hn := p.hn
  let u : Fin (p.n + p.k) := ⟨p.group x + 1, by omega⟩
  let v : Fin (p.n + p.k) := ⟨p.group y, by omega⟩
  have h₁ : p.L ≤ p.row x u := by
    rw [p.row_step (i := 1) rfl hn, step, Nat.cast_one, one_mul]
    exact le_add_of_nonneg_right (p.offset_nonneg _ _)
  have h₂ : p.row y v < p.L := by
    rw [p.row_step (i := 0) rfl (Nat.zero_le _)]
    have hgap := p.cross_gap (p.stage_lt (by omega : 0 < p.group y))
    unfold P M at hgap
    linarith only [hgap, p.hL, p.hε]
  have huv : u ≤ v := hg
  intro he
  rw [he] at h₁
  exact (h₂.not_ge (h₁.trans (p.row_mono y huv)))

/-- The indexing counts distinct input rows, independently of any code. -/
theorem row_injective : Function.Injective p.row := by
  intro x y he
  rcases lt_trichotomy (p.group x) (p.group y) with hg | hg | hg
  · exact False.elim (p.cross_ne hg he)
  · rcases lt_trichotomy (p.stage x) (p.stage y) with hs | hs | hs
    · exact False.elim (p.same_ne hg hs he)
    · exact p.index_ext hg hs
    · exact False.elim (p.same_ne hg.symm hs he.symm)
  · exact False.elim (p.cross_ne hg he.symm)

/-- Existential witness of a clash between actual tables, independent of their labels. -/
def Clash (x y : Fin (p.n + p.k) → ℝ) : Prop :=
  ∃ a b : Plan p.n p.k,
    (∀ i, |x (a.keep i) - y (b.keep i)| ≤ p.L) ∧
    ∃ j, p.P < |x (a.lost j) - y (b.lost j)|

theorem clash_symm {x y : Fin (p.n + p.k) → ℝ} (hc : p.Clash x y) :
    p.Clash y x := by
  obtain ⟨a, b, h, j, hj⟩ := hc
  refine ⟨b, a, fun i => ?_, j, ?_⟩
  · rw [abs_sub_comm]
    exact h i
  · rw [abs_sub_comm]
    exact hj

def loseFirst (z : p.Index) : Plan p.n p.k :=
  block p.n p.k (p.group z + 1) (p.group_lt z)

def loseLast (z : p.Index) : Plan p.n p.k :=
  block p.n p.k (p.group z) (p.group_lt z).le

theorem keep_tail (z : p.Index) (i : Fin p.n) :
    p.row z ((p.loseFirst z).keep i) = p.step (p.stage z) (i.val + 1) := by
  apply p.row_step _ i.isLt
  change p.group z + 1 + i.val = p.group z + (i.val + 1)
  omega

theorem keep_head (z : p.Index) (i : Fin p.n) :
    p.row z ((p.loseLast z).keep i) = p.step (p.stage z) i.val :=
  p.row_step rfl i.isLt.le

theorem lost_first (z : p.Index) {j : Fin p.k} (hj : j.val = p.group z) :
    p.row z ((p.loseFirst z).lost j) = p.step (p.stage z) 0 := by
  apply p.row_step _ (Nat.zero_le _)
  change (if j.val < p.group z + 1 then j.val else j.val + p.n) = p.group z + 0
  split <;> omega

theorem lost_last (z : p.Index) {j : Fin p.k} (hj : j.val = p.group z) :
    p.row z ((p.loseLast z).lost j) = p.step (p.stage z) p.n := by
  apply p.row_step _ le_rfl
  change (if j.val < p.group z then j.val else j.val + p.n) = p.group z + p.n
  split <;> omega

/-- Missing rank r (one-based r+1) witnesses a same-group clash. -/
theorem same_group {x y : p.Index} (hg : p.group x = p.group y)
    (hs : p.stage x < p.stage y) : p.Clash (p.row x) (p.row y) := by
  refine ⟨p.loseFirst x, p.loseLast y, fun i => ?_, ⟨p.group x, p.group_lt x⟩, ?_⟩
  · rw [p.keep_tail, p.keep_head]
    exact p.same_keep hs (p.stage_le y) i.isLt
  · rw [p.lost_first x rfl, p.lost_last y hg, abs_sub_comm]
    exact (p.same_gap hs).trans_le (le_abs_self _)

/-- Missing rank r+1 (one-based r+2) witnesses a cross-group clash. -/
theorem cross_group {x y : p.Index} (hg : p.group x < p.group y) :
    p.Clash (p.row x) (p.row y) := by
  have hgy := p.group_lt y
  let j : Fin p.k := ⟨p.group x + 1, by omega⟩
  refine ⟨p.loseFirst x, p.loseFirst y, fun i => ?_, j, ?_⟩
  · rw [p.keep_tail, p.keep_tail]
    exact p.cross_keep (p.stage_le x) (p.stage_le y) i.isLt
  · have hx : p.row x ((p.loseFirst x).lost j) = p.M := by
      apply p.row_end
      change p.group x + p.n < (if j.val < p.group x + 1 then j.val else j.val + p.n)
      unfold j
      simp only
      split <;> omega
    have hy : p.row y ((p.loseFirst y).lost j) ≤ p.step (p.stage y) 0 := by
      by_cases he : j.val = p.group y
      · exact (p.lost_first y he).le
      rw [p.row_zero]
      · exact (p.step_bounds (p.stage_le y) (Nat.zero_le _)).1
      · change (if j.val < p.group y + 1 then j.val else j.val + p.n) < p.group y
        have hj : j.val = p.group x + 1 := rfl
        split <;> omega
    rw [hx]
    exact ((p.cross_gap (p.stage_lt (by omega : 0 < p.group y))).trans_le
      (sub_le_sub_left hy p.M)).trans_le (le_abs_self _)

theorem pairwise_clash {x y : p.Index} (hne : x ≠ y) :
    p.Clash (p.row x) (p.row y) := by
  rcases lt_trichotomy (p.group x) (p.group y) with hg | hg | hg
  · exact p.cross_group hg
  · rcases lt_trichotomy (p.stage x) (p.stage y) with hs | hs | hs
    · exact p.same_group hg hs
    · exact False.elim (hne (p.index_ext hg hs))
    · exact p.clash_symm (p.same_group hg.symm hs)
  · exact p.clash_symm (p.cross_group hg)

/-- A code only needs to separate clashes on sorted inputs in the permitted range. -/
theorem lower_bound {C : Type*} [Fintype C] (code : (Fin (p.n + p.k) → ℝ) → C)
    (separates : ∀ x y, x ≠ y → Monotone x → Monotone y →
      (∀ u, 0 ≤ x u ∧ x u ≤ p.M) → (∀ u, 0 ≤ y u ∧ y u ≤ p.M) →
      p.Clash x y → code x ≠ code y) :
    1 + p.k * (p.n + 1) * p.b ≤ Fintype.card C := by
  rw [← p.count]
  apply Fintype.card_le_of_injective (fun z => code (p.row z))
  intro x y hxy
  by_contra hne
  exact separates _ _ (p.row_injective.ne hne) (p.row_mono x) (p.row_mono y) (p.row_bounds x) (p.row_bounds y)
    (p.pairwise_clash hne) hxy

end Params

end

#print axioms Params.count
#print axioms Params.row_injective
#print axioms Params.row_mono
#print axioms Params.row_bounds
#print axioms Params.pairwise_clash
#print axioms Params.lower_bound

end Ladder
