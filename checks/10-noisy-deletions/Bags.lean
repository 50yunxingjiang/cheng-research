import Sensor
import Uncross
import Mathlib.Tactic.NormNum

/-!
# Minimum alphabet for a pair of noisy multisets

All four bags have canonical nondecreasing representatives. An admissible
history partitions old positions and uses three *arbitrary* permutations of
the two true sublists to account for error, including ties. No correspondence
is available to either endpoint. Each true value lies in [0,B]; readings
themselves may lie outside. Only the old reading determines the message.
The output must be ordered and satisfy the coordinatewise error requirement.

A = B - 2η - nλ is a signed range parameter, λ = 2(η+δ), and ε = 2ρ.
The target radius is η + (nλ + ε)/2. Values of A at or below ε
include the midpoint case. We certify the exact formula for A ≤ λ.
-/

noncomputable section
namespace FirstJump.Bags

structure Instance where
  n : ℕ
  k : ℕ
  η : ℝ
  δ : ℝ
  ε : ℝ
  A : ℝ
  hn : 0 < n
  hk : 0 < k
  hη : 0 ≤ η
  hδ : 0 ≤ δ
  hε : 0 < ε
  hB : 0 < (n : ℝ) * (2 * (η + δ)) + A + 2 * η

namespace Instance

variable (e : Instance)

def gap := 2 * (e.η + e.δ)
def B := e.n * e.gap + e.A + 2 * e.η
def radius := e.η + (e.n * e.gap + e.ε) / 2
abbrev Old := Fin (e.n + e.k) → ℝ
abbrev Kept := Fin e.n → ℝ
abbrev Lost := Fin e.k → ℝ

structure Legal (o : e.Old) (y s : e.Kept) (d : e.Lost) : Prop where
  old_mono : Monotone o
  new_mono : Monotone y
  kept_mono : Monotone s
  lost_mono : Monotone d
  kept_range : ∀ i, 0 ≤ s i ∧ s i ≤ e.B
  lost_range : ∀ j, 0 ≤ d j ∧ d j ≤ e.B
  partition : ∃ (a : Ladder.Plan e.n e.k)
      (π : Equiv.Perm (Fin e.n)) (σ : Equiv.Perm (Fin e.k)) (τ : Equiv.Perm (Fin e.n)),
    (∀ i, |o (a.keep i) - s (π i)| ≤ e.η) ∧
    (∀ j, |o (a.lost j) - d (σ j)| ≤ e.η) ∧
    (∀ i, |y i - s (τ i)| ≤ e.δ)

def Feasible (q : ℕ) : Prop :=
  ∃ (send : e.Old → Fin q) (read : Fin q → e.Kept → e.Lost),
    (∀ c y, Monotone (read c y)) ∧
    ∀ o y s d, e.Legal o y s d → ∀ j, |read (send o) y j - d j| ≤ e.radius

def model (h : e.ε < e.A) (hw : e.A ≤ e.gap) : Sensor.Model where
  p := ⟨e.n,e.k,e.gap,e.A,e.ε,e.hn,e.hk,e.hε,h,hw⟩
  η := e.η
  δ := e.δ
  hη := e.hη
  hδ := e.hδ
  hL := rfl

theorem ordered (h : e.ε < e.A) (hw : e.A ≤ e.gap)
    {o : e.Old} {y s : e.Kept} {d : e.Lost} :
    e.Legal o y s d ↔ (e.model h hw).Possible o y s d := by
  constructor
  · rintro ⟨ho,hy,hs,hd,rs,rd,a,ha⟩
    refine ⟨ho,hy,hs,hd,rs,rd,a,?_⟩
    exact (Uncross.three_matches_iff ho hy hs hd a.keep_inc a.lost_inc e.η e.δ).mp ha
  · rintro ⟨ho,hy,hs,hd,rs,rd,a,ha⟩
    refine ⟨ho,hy,hs,hd,rs,rd,a,?_⟩
    exact (Uncross.three_matches_iff ho hy hs hd a.keep_inc a.lost_inc e.η e.δ).mpr ha

theorem constant_case (h : e.A ≤ e.ε) :
    IsLeast {q : ℕ | e.Feasible q} 1 := by
  constructor
  · refine ⟨fun _ => 0, fun _ _ _ => e.B/2, fun _ _ _ _ _ => le_rfl, ?_⟩
    intro o y s d hist j
    have hr := hist.lost_range j
    have hb : e.B ≤ 2 * e.radius := by
      unfold B radius
      linarith
    change |e.B/2 - d j| ≤ e.radius
    rw [abs_le]
    constructor <;> linarith [hr.1,hr.2]
  · rintro q ⟨send, _⟩
    have hq := (send (fun _ => 0)).isLt
    omega

theorem exact_count (hw : e.A ≤ e.gap) :
    IsLeast {q : ℕ | e.Feasible q}
      (1 + e.k * (e.n+1) * (⌈e.A / e.ε⌉₊ - 1)) := by
  rcases le_or_gt e.A e.ε with h|h
  · have hc : ⌈e.A / e.ε⌉₊ ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one, div_le_iff₀ e.hε, one_mul]
      exact h
    simpa only [Nat.sub_eq_zero_of_le hc, Nat.mul_zero, Nat.add_zero] using
      e.constant_case h
  · let f := e.model h hw
    constructor
    · refine ⟨f.encode, f.decode, f.decode_mono, ?_⟩
      intro o y s d history j
      exact f.correct o y s d ((e.ordered h hw).mp history) j
    · rintro q ⟨send, read, _, ok⟩
      have v : f.Correct send read := by
        intro o y s d history
        exact ok o y s d ((e.ordered h hw).mpr history)
      have hn := f.necessary v
      rw [Fintype.card_fin] at hn
      exact hn

theorem first_step (hw : e.A ≤ e.gap) (ha : e.ε < e.A) (hb : e.A ≤ 2 * e.ε) :
    IsLeast {q : ℕ | e.Feasible q} (1 + e.k * (e.n + 1)) := by
  have h₁ : 1 < ⌈e.A / e.ε⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, lt_div_iff₀ e.hε, one_mul]
    exact ha
  have h₂ : ⌈e.A / e.ε⌉₊ ≤ 2 := by
    rw [Nat.ceil_le, Nat.cast_ofNat, div_le_iff₀ e.hε]
    exact hb
  have hc : ⌈e.A / e.ε⌉₊ - 1 = 1 := by omega
  simpa only [hc, Nat.mul_one] using e.exact_count hw

/-- The 100-item example, parameterized by a nonnegative range increment. -/
def hundred (r : ℝ) (hr : 0 ≤ r) : Instance where
  n := 50
  k := 50
  η := 0
  δ := 1
  ε := 1/2
  A := 1/2+r
  hn := by decide
  hk := by decide
  hη := le_rfl
  hδ := by norm_num
  hε := by norm_num
  hB := by norm_num; linarith

theorem hundred_zero :
    IsLeast {q : ℕ | (hundred 0 le_rfl).Feasible q} 1 := by
  exact (hundred 0 le_rfl).constant_case (by norm_num [hundred])

theorem hundred_jump (r : ℝ) (hr : 0 < r) (hu : r ≤ 1/2) :
    let e := hundred r hr.le
    e.B = 201/2+r ∧ e.radius = 201/4 ∧ IsLeast {q : ℕ | e.Feasible q} 2551 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · norm_num [B, gap, hundred]
    ring
  · norm_num [radius, gap, hundred]
  · let e := hundred r hr.le
    have units : (2551 : ℕ) = 1 + e.k * (e.n + 1) := by norm_num [e,hundred]
    rw [units]
    apply (hundred r hr.le).first_step
    · norm_num [hundred,gap]
      linarith
    · norm_num [hundred]
      linarith
    · norm_num [hundred]
      linarith

#print axioms first_step
#print axioms hundred_zero
#print axioms hundred_jump

#print axioms ordered
#print axioms constant_case
#print axioms exact_count

end Instance
end FirstJump.Bags
end
