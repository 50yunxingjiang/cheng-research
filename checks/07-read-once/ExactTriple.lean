import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- RecallCore
noncomputable section
open Finset
open scoped Classical
namespace Recall

abbrev Tape (n : ℕ) := Fin n → Fin n

def mark (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem mark_yes {p : Prop} (h : p) : mark p = 1 := by simp [mark,h]
@[simp] theorem mark_no {p : Prop} (h : ¬p) : mark p = 0 := by simp [mark,h]
theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> simp
theorem mark_le_one (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> simp

def credit {n : ℕ} {σ : Type} (b : ℕ) (g : Tape n → σ) (z : σ) (i y : Fin n) : ℝ :=
  ∑ x : Tape n, mark (g x = z) * ((b : ℝ) * mark (x i = y) - 1)

structure Pick (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  ij : i < j
  jk : j < k

def good {n : ℕ} (out : Tape n → Pick n) (x : Tape n) : Prop :=
  x (out x).i = x (out x).j ∧ x (out x).j = x (out x).k

end Recall
end

-- CutModel
noncomputable section
open Finset
open scoped Classical
namespace Recall

/-- A read schedule already ordered from left to right.
    The configuration at a cut suffices, together with the unread suffix, to recover the output. -/
structure Cuts {n : ℕ} {σ : Type} (Q : Finset (Fin n))
    (g : Fin n → Tape n → σ) (out : Tape n → Pick n) : Prop where
  down : ∀ i j, i < j → j ∈ Q → i ∈ Q
  memory : ∀ j ∈ Q, ∀ x y : Tape n, (∀ i, i < j → x i = y i) → g j x = g j y
  future : ∀ j ∈ Q, ∀ x y : Tape n, g j x = g j y →
    (∀ i, ¬i < j → x i = y i) → out x = out y
  terminal : ∀ x y : Tape n, (∀ i ∈ Q, x i = y i) → out x = out y

end Recall
end

-- Split
noncomputable section
open Finset
open scoped Classical
namespace Recall

theorem separate {n : ℕ} [NeZero n] (D : Fin n → Prop) (u v : Tape n → ℝ)
    (hu : ∀ x y : Tape n, (∀ i, D i → x i = y i) → u x = u y)
    (hv : ∀ x y : Tape n, (∀ i, ¬ D i → x i = y i) → v x = v y) :
    (Fintype.card (Tape n) : ℝ) * (∑ x : Tape n, u x * v x) =
      (∑ x : Tape n, u x) * (∑ x : Tape n, v x) := by
  -- Exchange the coordinates outside D between two tapes.
  let flip : Tape n × Tape n → Tape n × Tape n := fun p =>
    (fun i => if D i then p.1 i else p.2 i, fun i => if D i then p.2 i else p.1 i)
  have hinv : Function.Involutive flip := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases h : D i <;> simp [flip, h]
  calc
    _ = ∑ p : Tape n × Tape n, u p.1 * v p.1 := by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum]
    _ = ∑ p : Tape n × Tape n, u p.1 * v p.2 := by
      apply Fintype.sum_equiv (hinv.toPerm flip)
      intro p
      change u p.1 * v p.1 = u (flip p).1 * v (flip p).2
      exact congrArg₂ (· * ·) (hu _ _ fun i hi => by simp [flip, hi])
        (hv _ _ fun i hi => by simp [flip, hi])
    _ = _ := by rw [Fintype.sum_prod_type, sum_mul_sum]

theorem oneCoord {n : ℕ} [NeZero n] (i y : Fin n) :
    (n : ℝ) * (∑ x : Tape n, mark (x i = y)) = (Fintype.card (Tape n) : ℝ) := by
  calc
    _ = ∑ _z : Fin n, ∑ x : Tape n, mark (x i = y) := by simp
    _ = ∑ z : Fin n, ∑ x : Tape n, mark (x i = z) := by
      refine sum_congr rfl fun z _ => ?_
      apply Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr (Equiv.swap y z))
      intro x
      change mark (x i = y) = mark (Equiv.swap y z (x i) = z)
      apply congrArg mark
      exact propext (by simpa using ((Equiv.swap y z).apply_eq_iff_eq (x := x i) (y := y)).symm)
    _ = _ := by
      rw [sum_comm]
      have h (x : Tape n) : (∑ z : Fin n, mark (x i = z)) = 1 := by
        rw [sum_eq_single (x i)]
        · simp
        · intro z _ hz
          exact mark_no (Ne.symm hz)
        · simp
      simp [h]

end Recall
end

-- LogBudget
noncomputable section
open Finset
open scoped Classical
namespace Recall
namespace Sharp

variable {n : ℕ} {σ : Type}

def balance (b : ℝ) (g : Tape n → σ) (z : σ) (i y : Fin n) : ℝ :=
  ∑ x : Tape n, mark (g x = z) * (b * mark (x i = y) - 1)

def bet (b : ℝ) (g : Tape n → σ) (z : σ) (i y : Fin n) : ℝ :=
  mark (0 < balance b g z i y)

def weight (b : ℝ) (g : Tape n → σ) (z : σ) (x : Tape n) : ℝ :=
  ∑ i, (b * bet b g z i (x i) - ∑ y, bet b g z i y)

private theorem expand [Fintype σ] (b : ℝ) (g : Tape n → σ) :
    (∑ z : σ, ∑ i, ∑ y, max (balance b g z i y) 0) =
      ∑ x, weight b g (g x) x := by
  have select (z : σ) (i y : Fin n) : max (balance b g z i y) 0 =
      ∑ x : Tape n, mark (g x = z) * (bet b g z i y * (b * mark (x i = y) - 1)) := by
    by_cases he : 0 < balance b g z i y
    · rw [max_eq_left he.le]
      have ht : bet b g z i y = 1 := mark_yes he
      simp [ht, balance]
    · rw [max_eq_right (le_of_not_gt he)]
      have ht : bet b g z i y = 0 := mark_no he
      simp [ht]
  have row (z : σ) (i : Fin n) (x : Tape n) :
      (∑ y, bet b g z i y * (b * mark (x i = y) - 1)) =
      b * bet b g z i (x i) - ∑ y, bet b g z i y := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    congr 1
    rw [Fintype.sum_eq_single (x i)]
    · simp [mul_comm]
    · intro y hy
      simp [Ne.symm hy]
  have sum_z (z : σ) : (∑ i, ∑ y, max (balance b g z i y) 0) =
      ∑ x, mark (g x = z) * weight b g z x := by
    simp_rw [select]
    conv_lhs =>
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [←mul_sum,row,weight]
  simp_rw [sum_z]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (g x)]
  · simp
  · intro z hz
    simp [Ne.symm hz]

/-- The exponential normalization holds even when many values use the same address. -/
private theorem rowBound {r b : ℝ} (h : Real.exp (r*b) ≤ 1+n*r)
    (a : Fin n → ℝ) (ha : ∀ y, a y = 0 ∨ a y = 1) :
    (∑ y, Real.exp (r * (b * a y - ∑ v, a v))) ≤ n := by
  let d := ∑ v, a v
  have first : (∑ y, Real.exp (r * (b*a y))) ≤ (n : ℝ) * Real.exp (r*d) := by
    calc
      _ ≤ ∑ y, (1+(n:ℝ)*r*a y) := by
        refine sum_le_sum fun y _ => ?_
        rcases ha y with e|e
        · simp [e]
        · simpa only [e,mul_one] using h
      _ = (n:ℝ)*((r*d)+1) := by
        rw [sum_add_distrib,←mul_sum]
        simp [d]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)
  simp_rw [mul_sub,Real.exp_sub]
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr first

private theorem moment {b r : ℝ} (h : Real.exp (r*b) ≤ 1+(n : ℝ)*r)
    (g : Tape n → σ) (z : σ) :
    ∑ x, Real.exp (r * weight b g z x) ≤ (Fintype.card (Tape n) : ℝ) := by
  let a := bet b g z
  have allowed (i y : Fin n) : a i y = 0 ∨ a i y = 1 := by
    unfold a bet mark
    split <;> simp
  let row (i y : Fin n) := Real.exp (r * (b * a i y - ∑ v, a i v))
  calc
    _ = ∏ i, ∑ y, row i y := by
      rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin n) row]
      simp only [weight,mul_sum,Real.exp_sum,row,a]
    _ ≤ ∏ _i : Fin n, (n : ℝ) := by
      refine prod_le_prod (fun i _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (fun i _ => rowBound h (a i) (allowed i))
    _ = _ := by simp [Tape]

/-- A state with W possible values can select at most ln(W)/r units of
    positive conditional credit. -/
theorem budget [Fintype σ] [Nonempty σ] (g : Tape n → σ) {b r : ℝ} (hr : 0 < r)
    (h : Real.exp (r*b) ≤ 1+(n : ℝ)*r) :
    (∑ z : σ, ∑ i, ∑ y, max (balance b g z i y) 0) ≤
      (Real.log (Fintype.card σ) / r) * Fintype.card (Tape n) := by
  let w : ℝ := Fintype.card σ
  have hw : 0 < w := by unfold w; positivity
  have upper : ∑ x, Real.exp (r * weight b g (g x) x - Real.log w) ≤
      (Fintype.card (Tape n) : ℝ) := by
    simp_rw [Real.exp_sub,Real.exp_log hw]
    simp only [div_eq_mul_inv,←sum_mul]
    rw [←div_eq_mul_inv,div_le_iff₀ hw]
    calc
      _ ≤ ∑ x : Tape n, ∑ z : σ, Real.exp (r * weight b g z x) := by
        apply sum_le_sum
        exact fun x _ => single_le_sum (f := fun z => Real.exp (r * weight b g z x)) (fun _ _ => (Real.exp_pos _).le) (mem_univ (g x))
      _ ≤ _ := by
        rw [sum_comm]
        calc
          _ ≤ ∑ _z : σ, (Fintype.card (Tape n) : ℝ) :=
            sum_le_sum fun z _ => moment h g z
          _ = _ := by simp [w,mul_comm]
  rw [expand,div_mul_eq_mul_div,le_div_iff₀ hr]
  have lower := (sum_le_sum (s := (univ : Finset (Tape n)))
    (fun x _ => Real.add_one_le_exp (r * weight b g (g x) x - Real.log w))).trans upper
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at lower
  change (∑ x, weight b g (g x) x) * r ≤ Real.log w * _
  linarith

end Sharp
end Recall
end

-- LogAssembly
noncomputable section
open Finset
open scoped Classical
namespace Recall
namespace Sharp

section

variable {n : ℕ} [NeZero n] {σ : Type}

theorem space_pos : 0 < (Fintype.card (Tape n) : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := Tape n))

theorem twoCoord {i j : Fin n} (h : i ≠ j) (y z : Fin n) :
    (n : ℝ)^2 * (∑ x : Tape n, mark (x i = y) * mark (x j = z)) =
      Fintype.card (Tape n) := by
  have h₀ := separate (fun a => a = i) (fun x => mark (x i = y)) (fun x => mark (x j = z))
    (fun x w e => by simp only [e i rfl]) (fun x w e => by simp only [e j (Ne.symm h)])
  apply mul_left_cancel₀ (space_pos (n := n)).ne'
  calc
    _ = ((n : ℝ) * (∑ x : Tape n, mark (x i = y))) *
        ((n : ℝ) * (∑ x : Tape n, mark (x j = z))) := by
      rw [← mul_left_comm, h₀]
      ring
    _ = _ := by rw [oneCoord, oneCoord]

/-- A suffix event indicating that a fixed prefix state would give this output. -/
def route (g : Tape n → σ) (out : Tape n → Pick n)
    (z : σ) (i j k : Fin n) (x : Tape n) : Prop :=
  ∃ w : Tape n, g w = z ∧ (∀ a, ¬a < j → w a = x a) ∧
    (out w).i = i ∧ (out w).j = j ∧ (out w).k = k

omit [NeZero n] in
theorem route_agree (g : Tape n → σ) (out : Tape n → Pick n)
    (z : σ) (i j k : Fin n) {x y : Tape n} (e : ∀ a, ¬a < j → x a = y a) :
    route g out z i j k x = route g out z i j k y := by
  apply propext
  constructor
  · rintro ⟨w,hw,ht,ho⟩
    exact ⟨w,hw,fun a ha => (ht a ha).trans (e a ha),ho⟩
  · rintro ⟨w,hw,ht,ho⟩
    exact ⟨w,hw,fun a ha => (ht a ha).trans (e a ha).symm,ho⟩

omit [NeZero n] in
theorem route_actual {Q : Finset (Fin n)} {g : Fin n → Tape n → σ}
    {out : Tape n → Pick n} (h : Cuts Q g out) {j : Fin n} (hj : j ∈ Q)
    (i k : Fin n) (x : Tape n) :
    route (g j) out (g j x) i j k x ↔
    (out x).i = i ∧ (out x).j = j ∧ (out x).k = k := by
  constructor
  · rintro ⟨w,hw,ht,ho⟩
    rwa [h.future j hj w x hw ht] at ho
  · intro e
    exact ⟨x,rfl,fun _ _ => rfl,e⟩

def ticket (b : ℝ) (g : Tape n → σ) (out : Tape n → Pick n)
    (z : σ) (i j k y : Fin n) (x : Tape n) : ℝ :=
  (mark (g x = z) * (b * mark (x i = y) - 1)) *
    mark (i < j ∧ route g out z i j k x ∧ x j = y ∧ x k = y)

/-- The entire suffix, including the output, can only restrict a two-coordinate event. -/
theorem ticket_cost {Q : Finset (Fin n)} {g : Fin n → Tape n → σ} {out : Tape n → Pick n}
    (h : Cuts Q g out) (b : ℝ) (z : σ) (i j k y : Fin n) (hj : j ∈ Q) (hjk : j < k) :
    (n : ℝ)^2 * (∑ x : Tape n, ticket b (g j) out z i j k y x)
      ≤ max (balance b (g j) z i y) 0 := by
  by_cases hi : i < j
  · let u := fun x : Tape n => mark (g j x = z) * (b * mark (x i = y) - 1)
    let v := fun x : Tape n => mark (i < j ∧ route (g j) out z i j k x ∧ x j = y ∧ x k = y)
    have sp := separate (fun a => a < j) u v
      (fun x w e => by unfold u; rw [h.memory j hj x w e,e i hi])
      (fun x w e => by
        unfold v
        rw [route_agree _ _ _ _ _ _ e, e j (lt_irrefl _), e k (not_lt_of_ge hjk.le)])
    have vv : (n : ℝ)^2 * (∑ x, v x) ≤ Fintype.card (Tape n) := by
      rw [← twoCoord hjk.ne y y]
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sq_nonneg _)
      intro x _
      by_cases q : x j = y <;> by_cases r : x k = y <;> simp [v,mark,q,r]
      split <;> simp
    change (n : ℝ)^2 * (∑ x, u x * v x) ≤ max (∑ x, u x) 0
    apply le_of_mul_le_mul_left _ (space_pos (n := n))
    rw [mul_left_comm, sp, mul_left_comm]
    have nv : 0 ≤ (n : ℝ)^2 * ∑ x, v x :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => mark_nonneg _)
    calc
      _ ≤ max (∑ x, u x) 0 * ((n : ℝ)^2 * ∑ x, v x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) nv
      _ ≤ _ := by
        rw [mul_comm (Fintype.card (Tape n) : ℝ)]
        exact mul_le_mul_of_nonneg_left vv (le_max_right _ _)
  · simp [ticket, hi]


end

section

variable {n : ℕ} {σ : Type}
variable {Q : Finset (Fin n)} {g : Fin n → Tape n → σ} {out : Tape n → Pick n}

def invoice (b : ℝ) (out : Tape n → Pick n) (j k : Fin n) (x : Tape n) : ℝ :=
   mark ((out x).j = j ∧ (out x).k = k) * (b * mark (good out x) - 1)

theorem bill_one (b : ℝ) (out : Tape n → Pick n) (x : Tape n) :
    (∑ j, ∑ k, invoice b out j k x) = b * mark (good out x) - 1 := by
  rw [Fintype.sum_eq_single (out x).j]
  · rw [Fintype.sum_eq_single (out x).k]
    · simp [invoice]
    · intro k hk
      simp [invoice, Ne.symm hk]
  · intro j hj
    simp [invoice, Ne.symm hj]

theorem bill_reduce [Fintype σ] (h : Cuts Q g out) (b : ℝ) {j : Fin n} (hj : j ∈ Q)
    (k : Fin n) (x : Tape n) :
    invoice b out j k x ≤
      ∑ z : σ, ∑ i, ∑ y, ticket b (g j) out z i j k y x := by
  rw [Fintype.sum_eq_single (g j x)]
  · rw [Fintype.sum_eq_single (out x).i]
    · rw [Fintype.sum_eq_single (x j)]
      · by_cases hj' : (out x).j = j
        · by_cases hk' : (out x).k = k
          · have hij : (out x).i < j := hj' ▸ (out x).ij
            by_cases he : x j = x k
            · simp [invoice, ticket, route_actual h hj, good,hj',hk',hij,he]
            · simp [invoice, ticket, route_actual h hj, good,hj',hk',hij,he,Ne.symm he]
          · simp [invoice,ticket,route_actual h hj, hk']
        · simp [invoice,ticket,route_actual h hj, hj']
      · intro y hy
        simp [ticket,Ne.symm hy]
    · intro i hi
      simp [ticket,route_actual h hj,Ne.symm hi]
  · intro z hz
    simp [ticket,Ne.symm hz]

/-- The two last positions are fixed. The first is selected by the reader after seeing the suffix. -/
theorem bill_pair [NeZero n] [Fintype σ] [Nonempty σ] (h : Cuts Q g out)
    {b r : ℝ} (hr : 0 < r) (hx : Real.exp (r * b) ≤ 1 + (n : ℝ) * r)
    {j k : Fin n} (hj : j ∈ Q) (hjk : j < k) :
    (n : ℝ)^2 * (∑ x, invoice b out j k x) ≤
      (Real.log (Fintype.card σ) / r) * (Fintype.card (Tape n) : ℝ) := by
  calc
    _ ≤ (n : ℝ)^2 * (∑ x : Tape n, ∑ z : σ, ∑ i, ∑ y, ticket b (g j) out z i j k y x) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => bill_reduce h b hj k x) (sq_nonneg _)
    _ = ∑ z : σ, ∑ i, ∑ y, (n : ℝ)^2 * (∑ x, ticket b (g j) out z i j k y x) := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm,mul_sum]
    _ ≤ ∑ z : σ, ∑ i, ∑ y, max (balance b (g j) z i y) 0 :=
      sum_le_sum fun z _ => sum_le_sum fun i _ => sum_le_sum fun y _ => ticket_cost h b z i j k y hj hjk
    _ ≤ _ := budget (g j) hr hx


end

section
variable {n : ℕ} {σ : Type} {Q : Finset (Fin n)}
         {g : Fin n → Tape n → σ} {out : Tape n → Pick n}

theorem bad_order {j k : Fin n} (hjk : ¬ j < k) (b : ℝ)
    (out : Tape n → Pick n) (x : Tape n) : invoice b out j k x = 0 := by
  have h : ¬ ((out x).j = j ∧ (out x).k = k) := by
    rintro ⟨rfl,rfl⟩
    exact hjk (out x).jk
  simp [invoice,h]

theorem no_good_guess [NeZero n] {b : ℝ} (hb : b ≤ n) (k y : Fin n)
    (u : Tape n → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hne : ∀ x w : Tape n, (∀ a, a ≠ k → x a = w a) → u x = u w) :
    (∑ x : Tape n, u x * (b * mark (x k = y) - 1)) ≤ 0 := by
  let v := fun x : Tape n => b * mark (x k = y) - 1
  have hv : ∑ x, v x ≤ 0 := by
    unfold v
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_nonpos]
    rw [← oneCoord k y]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
      (sum_nonneg fun _ _ => mark_nonneg _)
  have hp := separate (fun a => a ≠ k) u v hne
    (fun x w e => by unfold v; rw [e k (not_not.mpr rfl)])
  change (∑ x, u x * v x) ≤ (0 : ℝ)
  apply le_of_mul_le_mul_left _ (space_pos (n := n))
  rw [hp,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sum_nonneg fun _ _ => hu _) hv

/-- Guessing an unexamined final coordinate contributes no positive credit. -/
theorem bill_unread [NeZero n] {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ n) (h : Cuts Q g out)
    {j k : Fin n} (hjk : j < k) (hk : k ∉ Q) :
    (∑ x, invoice b out j k x) ≤ 0 := by
  let u := fun (y : Fin n) (x : Tape n) => mark ((out x).j = j ∧ (out x).k = k ∧ x j = y)
  calc
    _ ≤ ∑ x : Tape n, ∑ y : Fin n, u y x * (b*mark (x k = y) - 1) := by
      refine sum_le_sum fun x _ => ?_
      rw [Fintype.sum_eq_single (x j)]
      · by_cases a : (out x).j = j
        · by_cases a' : (out x).k = k
          · have side : mark (good out x) ≤ mark (x k = x j) := by
              by_cases hg : good out x
              · have ht : x k = x j := by rw [←a,←a']; exact hg.2.symm
                simp [hg,ht]
              · rw [mark_no hg]
                exact mark_nonneg _
            simp only [invoice,u, a,a', and_self, mark_yes,one_mul]
            exact sub_le_sub_right (mul_le_mul_of_nonneg_left side hb0) _
          · simp [invoice,u,a']
        · simp [invoice,u,a]
      · intro y hy
        simp [u,Ne.symm hy]
    _ ≤ 0 := by
      rw [sum_comm]
      apply sum_nonpos
      intro y _
      apply no_good_guess hb k y (u y) (fun _ => mark_nonneg _)
      intro x w rel
      have h0 : out x = out w := h.terminal x w fun i hi =>
        rel i (fun e => hk (e ▸ hi))
      unfold u
      rw [h0,rel j hjk.ne]


end

section

variable {n : ℕ} [NeZero n] {σ : Type}
         {Q : Finset (Fin n)} {g : Fin n → Tape n → σ} {out : Tape n → Pick n}

theorem match_three {i j k : Fin n} (h : i < j) (e : j < k) :
    (n : ℝ)^2 * (∑ x : Tape n, mark (x i = x j ∧ x j = x k)) =
      (Fintype.card (Tape n) : ℝ) := by
  have three (y : Fin n) : (n : ℝ) * ((n : ℝ)^2 * (∑ x : Tape n,
      mark (x i = y) * (mark (x j = y) * mark (x k = y)))) = Fintype.card (Tape n) := by
    have sep := separate (fun l => l = i) (fun x => mark (x i = y))
      (fun x => mark (x j = y) * mark (x k = y))
      (fun x w t => by simp only [t i rfl])
      (fun x w t => by simp only [t j (Ne.symm h.ne), t k (Ne.symm (h.trans e).ne)])
    apply mul_left_cancel₀ (space_pos (n := n)).ne'
    calc
      _ = ((n : ℝ) * ∑ x : Tape n, mark (x i = y)) *
          ((n : ℝ)^2 * ∑ x : Tape n, mark (x j = y) * mark (x k = y)) := by
        rw [mul_left_comm (Fintype.card (Tape n) : ℝ),mul_left_comm (Fintype.card (Tape n) : ℝ),sep]
        ring
      _ = _ := by rw [oneCoord,twoCoord e.ne]
  have collapse (x : Tape n) : mark (x i = x j ∧ x j = x k) =
      ∑ y, mark (x i = y) * (mark (x j = y) * mark (x k = y)) := by
    rw [Fintype.sum_eq_single (x j)]
    · by_cases v : x k = x j
      · simp [v]
      · simp [v,Ne.symm v]
    · intro l hl
      simp [Ne.symm hl]
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne n))
  simp_rw [collapse]
  rw [sum_comm,mul_sum,mul_sum]
  simp_rw [three]
  simp

theorem triple_bound {b j k : Fin n} (e : j < k) :
    (n : ℝ)^2 * (∑ x : Tape n, mark (b < j ∧ x b = x j ∧ x j = x k)) ≤
      (Fintype.card (Tape n) : ℝ) := by
  by_cases h : b < j
  · simp only [h,true_and]
    exact (match_three h e).le
  · simp [h]

theorem simple_pair (h : Cuts Q g out)
    {j k : Fin n} (hj : j ∈ Q) (hjk : j < k) :
    (n : ℝ) * (∑ x, invoice n out j k x) ≤
      (Q.card : ℝ) * (Fintype.card (Tape n) : ℝ) := by
  let u (x : Tape n) (i : Fin n) := mark (i < j ∧ x i = x j ∧ x j = x k)
  have pointwise (x : Tape n) :
      invoice n out j k x ≤ (n : ℝ) * ∑ i ∈ Q, u x i := by
    have nn (i : Fin n) (_ : i ∈ Q) : 0 ≤ u x i := mark_nonneg _
    by_cases he : (out x).j = j ∧ (out x).k = k
    · rw [invoice,mark_yes he,one_mul]
      have main : mark (good out x) ≤ ∑ i ∈ Q, u x i := by
        have ij : (out x).i < j := he.1 ▸ (out x).ij
        have hi := h.down (out x).i j ij hj
        have h₀ : u x (out x).i = mark (good out x) := by
          simp [u,good,he.1,he.2,ij]
        rw [←h₀]
        exact single_le_sum nn hi
      exact le_trans (sub_le_self _ zero_le_one)
        (mul_le_mul_of_nonneg_left main (Nat.cast_nonneg _))
    · rw [invoice,mark_no he,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg nn)
  calc
    _ ≤ (n : ℝ) * (∑ x, (n : ℝ) * ∑ i ∈ Q, u x i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => pointwise x) (Nat.cast_nonneg _)
    _ = ∑ i ∈ Q, (n : ℝ)^2 * ∑ x, u x i := by
      rw [←mul_sum, ←mul_assoc, ←sq, sum_comm,mul_sum]
    _ ≤ ∑ _i ∈ Q, (Fintype.card (Tape n) : ℝ) :=
      sum_le_sum fun _ _ => triple_bound hjk
    _ = _ := by simp


end

section
variable {n : ℕ} [NeZero n] {σ : Type} {Q : Finset (Fin n)}
         {g : Fin n → Tape n → σ} {out : Tape n → Pick n}

omit [NeZero n] in
theorem sum_mark (Q : Finset (Fin n)) : (∑ i, mark (i ∈ Q)) = (Q.card : ℝ) := by
  classical
  calc
    _ = ∑ i ∈ Q, mark (i ∈ Q) := by
      symm
      exact sum_subset (subset_univ Q) (fun _ _ h => mark_no h)
    _ = ∑ _i ∈ Q, (1 : ℝ) := sum_congr rfl (fun _ h => mark_yes h)
    _ = _ := by simp

/-- Charge each terminal observation to its two largest addresses. -/
theorem combine (h : Cuts Q g out) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ n)
    {r B : ℝ} (hr : 0 ≤ r) (bound : ∀ j k : Fin n, j ∈ Q → j < k →
      r * (∑ x, invoice b out j k x) ≤ B) :
    2*r*(b * (∑ x, mark (good out x)) - Fintype.card (Tape n))
      ≤ ((Q.card : ℝ)^2 - Q.card)*B := by
  let v (j k : Fin n) := r * ∑ x, invoice b out j k x
  let top (j k : Fin n) := mark (j ∈ Q) * mark (k ∈ Q) * B
  have trivial (j k : Fin n) (bad : ¬j < k) : v j k = 0 := by simp [v,bad_order bad]
  have one (j k : Fin n) (lt : j < k) : v j k ≤ top j k := by
    by_cases mem : k ∈ Q
    · have hj := h.down j k lt mem
      simpa [v,top,mem,hj] using bound j k hj lt
    · simp only [top,mark_no mem,mul_zero,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr (bill_unread hb0 hb h lt mem)
  have step (j k : Fin n) :
      v j k + v k j ≤ top j k - mark (j ∈ Q) * mark (j = k) * B := by
    rcases lt_trichotomy j k with leq|eq|geq
    · simpa [trivial k j (not_lt_of_ge leq.le),leq.ne] using one j k leq
    · subst k
      by_cases mem : j ∈ Q <;> simp [trivial j j (lt_irrefl _),top,mem]
    · have transposed : top k j = top j k := by unfold top; rw [mul_comm (mark (k ∈ Q))]
      rw [trivial j k (not_lt_of_ge geq.le),zero_add,mark_no (Ne.symm geq.ne),mul_zero,zero_mul,sub_zero,←transposed]
      exact one k j geq
  have total : (∑ j, ∑ k, v j k) =
      r * (b * (∑ x, mark (good out x)) - Fintype.card (Tape n)) := by
    unfold v
    simp only [← mul_sum]
    conv_lhs =>
      enter [2,2,j]
      rw [sum_comm]
    rw [sum_comm]
    simp only [bill_one,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
  calc
    _ = ∑ j, ∑ k, (v j k + v k j) := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun j k => v k j)]
      rw [total]
      ring
    _ ≤ ∑ j, ∑ k, (top j k - mark (j ∈ Q) * mark (j = k) * B) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => step j k
    _ = _ := by
      have e (j : Fin n) : (∑ k, mark (j = k)) = 1 := by
        rw [Fintype.sum_eq_single j]
        · simp
        · intro k ne; exact mark_no (Ne.symm ne)
      simp only [top,sum_sub_distrib,←sum_mul,←mul_sum,sum_mark,e,mul_one]
      ring


end

end Sharp
end Recall
end

-- Schedule
noncomputable section
open Finset
open scoped Classical
namespace Recall

/-- A deterministic algorithm with a fixed, nonrepeating sequence of T reads.
    The output addresses may be unordered or repeated. -/
structure Schedule (n T : ℕ) (σ : Type) where
  seq : Fin T → Fin n
  inj : Function.Injective seq
  init : σ
  step : Fin T → σ → Fin n → σ
  readout : σ → Fin n × Fin n × Fin n

variable {n T : ℕ} {σ : Type}

namespace Schedule

variable (s : Schedule n T σ)

/-- State after t reads, held fixed after the last read. -/
def state (x : Tape n) : ℕ → σ
  | 0 => s.init
  | t + 1 => if h : t < T then
      s.step ⟨t,h⟩ (state x t) (x (s.seq ⟨t,h⟩))
    else state x t

def result (x : Tape n) := s.readout (s.state x T)

def success (x : Tape n) : Prop :=
  let (a,b,c) := s.result x
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ x a = x b ∧ x b = x c

/-- Equal states at a and equal observations in [a,b) imply equal states at b. -/
private theorem state_eq {x y : Tape n} {a b : ℕ} (hab : a ≤ b)
    (ha : s.state x a = s.state y a)
    (hxy : ∀ t : Fin T, a ≤ t.val → t.val < b → x (s.seq t) = y (s.seq t)) :
    s.state x b = s.state y b := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ b hab ih =>
    have hb := ih fun t hat htb => hxy t hat (Nat.lt_succ_of_lt htb)
    rw [state, state, hb]
    split
    · next h => rw [hxy ⟨b,h⟩ hab (Nat.lt_succ_self b)]
    · rfl

end Schedule

/-- Complete an equivalence on subsets to a permutation by matching the complements. -/
private theorem extend_equiv {p q : Fin n → Prop}
    (e : {i // p i} ≃ {i // q i}) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : {i // p i}, π i = (e i).val := by
  obtain ⟨f⟩ := Fintype.card_eq.mp
    (Fintype.card_compl_eq_card_compl p q (Fintype.card_congr e))
  refine ⟨Equiv.subtypeCongr e f, ?_⟩
  intro i
  simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [Equiv.sumCompl_apply_symm_of_pos p _ i.property, Sum.map_inl, Equiv.sumCompl_apply_inl]

private theorem extend_seq (s : Schedule n T σ) (h : T ≤ n) :
    ∃ π : Equiv.Perm (Fin n), ∀ t : Fin T, π (Fin.castLE h t) = s.seq t := by
  let e := Equiv.ofInjective (Fin.castLEEmb h) (Fin.castLEEmb h).injective
  let f := Equiv.ofInjective s.seq s.inj
  obtain ⟨π, hπ⟩ := extend_equiv (e.symm.trans f)
  refine ⟨π, fun t => ?_⟩
  have ht := hπ (e t)
  rw [Equiv.trans_apply, Equiv.symm_apply_apply] at ht
  exact ht

/-- Sort distinct addresses. Repeated addresses already lose and can be
    replaced by any legal triple without decreasing the success count. -/
private theorem sorted_exists (hn : 3 ≤ n) (a b c : Fin n) :
    ∃ p : Pick n, ∀ x : Tape n, a ≠ b → b ≠ c → a ≠ c → x a = x b → x b = x c →
      x p.i = x p.j ∧ x p.j = x p.k := by
  let fallback : Pick n := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
    by exact Nat.zero_lt_succ _, by exact Nat.lt_succ_self _⟩
  by_cases hab : a = b
  · exact ⟨fallback, fun _ h => (h hab).elim⟩
  by_cases hbc : b = c
  · exact ⟨fallback, fun _ _ h => (h hbc).elim⟩
  by_cases hac : a = c
  · exact ⟨fallback, fun _ _ _ h => (h hac).elim⟩
  rcases lt_or_gt_of_ne hab with ab | ba
  · rcases lt_or_gt_of_ne hbc with bc | cb
    · exact ⟨⟨a,b,c,ab,bc⟩, fun _ _ _ _ u v => ⟨u,v⟩⟩
    rcases lt_or_gt_of_ne hac with ac | ca
    · exact ⟨⟨a,c,b,ac,cb⟩, fun _ _ _ _ u v => ⟨u.trans v,v.symm⟩⟩
    · exact ⟨⟨c,a,b,ca,ab⟩, fun _ _ _ _ u v => ⟨(u.trans v).symm,u⟩⟩
  · rcases lt_or_gt_of_ne hac with ac | ca
    · exact ⟨⟨b,a,c,ba,ac⟩, fun _ _ _ _ u v => ⟨u.symm,u.trans v⟩⟩
    rcases lt_or_gt_of_ne hbc with bc | cb
    · exact ⟨⟨b,c,a,bc,ca⟩, fun _ _ _ _ u v => ⟨v,(u.trans v).symm⟩⟩
    · exact ⟨⟨c,b,a,cb,ba⟩, fun _ _ _ _ u v => ⟨v.symm,u.symm⟩⟩

/-- Renumber the tape so the t-th read has address t. Relabelling the domain
    preserves the uniform count, and sorting the outputs preserves every win. -/
theorem normalize (hn : 3 ≤ n) (s : Schedule n T σ) :
    ∃ (Q : Finset (Fin n)) (g : Fin n → Tape n → σ) (out : Tape n → Pick n),
      #Q = T ∧ Cuts Q g out ∧
      (∑ x : Tape n, mark (s.success x)) ≤ ∑ x : Tape n, mark (good out x) := by
  have hT : T ≤ n := by simpa using Fintype.card_le_of_injective s.seq s.inj
  obtain ⟨π,hπ⟩ := extend_seq s hT
  let E : Tape n ≃ Tape n := π.arrowCongr (Equiv.refl _)
  have obs (x : Tape n) (t : Fin T) : E x (s.seq t) = x (Fin.castLE hT t) := by
    change x (π.symm (s.seq t)) = _
    rw [← hπ t, π.symm_apply_apply]
  let Q := univ.map (Fin.castLEEmb hT)
  have memQ (i : Fin n) : i ∈ Q ↔ i.val < T := by
    constructor
    · intro hi
      obtain ⟨t,_,rfl⟩ := mem_map.mp hi
      exact t.isLt
    · intro hi
      exact mem_map.mpr ⟨⟨i.val,hi⟩, mem_univ _, rfl⟩
  let g : Fin n → Tape n → σ := fun j x => s.state (E x) j.val
  let sort := fun a b c => Classical.choose (sorted_exists hn a b c)
  let decode : Fin n × Fin n × Fin n → Pick n := fun r =>
    sort (π.symm r.1) (π.symm r.2.1) (π.symm r.2.2)
  let out : Tape n → Pick n := fun x => decode (s.result (E x))
  have finish {x y : Tape n} (h : s.state (E x) T = s.state (E y) T) : out x = out y :=
    congrArg (fun z => decode (s.readout z)) h
  refine ⟨Q,g,out,by simp [Q],?_,?_⟩
  · constructor
    · intro i j hij hj
      exact (memQ i).mpr (lt_trans (Fin.lt_def.mp hij) ((memQ j).mp hj))
    · intro j _ x y hxy
      apply s.state_eq (Nat.zero_le j.val) (by rfl)
      intro t _ ht
      rw [obs,obs]
      exact hxy _ ht
    · intro j hj x y hstate hxy
      apply finish
      apply s.state_eq (le_of_lt ((memQ j).mp hj)) hstate
      intro t ht _
      rw [obs,obs]
      exact hxy _ (not_lt_of_ge ht)
    · intro x y hxy
      apply finish
      apply s.state_eq (Nat.zero_le T) (by rfl)
      intro t _ ht
      rw [obs,obs]
      exact hxy _ ((memQ _).mpr ht)
  · rw [← E.sum_comp (fun x => mark (s.success x))]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : s.success (E x)
    · have hgood : good out x := by
        let r := s.result (E x)
        obtain ⟨hab,hbc,hac,u,v⟩ := hx
        exact Classical.choose_spec
          (sorted_exists hn (π.symm r.1) (π.symm r.2.1) (π.symm r.2.2))
          x (π.symm.injective.ne hab) (π.symm.injective.ne hbc) (π.symm.injective.ne hac) u v
      rw [mark_yes hgood]
      exact mark_le_one _
    · rw [mark_no hx]
      exact mark_nonneg _

end Recall
end

-- Exact
noncomputable section
open Finset
open scoped Classical
namespace Recall
namespace Sharp

variable {n T : ℕ} {σ : Type} [Fintype σ]

omit [Fintype σ] in
def probability (s : Schedule n T σ) : ℝ :=
  (∑ x : Tape n, mark (s.success x)) / Fintype.card (Tape n)

/-- Both estimates concern the actual probability, including guesses. -/
def Law (n T W : ℕ) (p : ℝ) : Prop :=
  (∀ a : ℝ, 0 < a → 2*(n : ℝ)^2 * (a*p - (Real.exp a - 1)/n) ≤
    ((T : ℝ)^2-T) * Real.log W) ∧
  (2*(n : ℝ)*((n : ℝ)*p-1) ≤ ((T : ℝ)^2-T)*T)
omit [Fintype σ] in
private theorem lift_rate [NeZero n] {r M a : ℝ} (s : Schedule n T σ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (out : Tape n → Pick n)
    (w : (∑ x, mark (s.success x)) ≤ ∑ x, mark (good out x))
    (h : r * (a * (∑ x, mark (good out x)) - Fintype.card (Tape n)) ≤
      M * Fintype.card (Tape n)) :
    r * (a * probability s - 1) ≤ M := by
  apply le_of_mul_le_mul_right _ (space_pos (n := n))
  have den := space_pos (n := n)
  unfold probability
  rw [mul_assoc, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ den.ne']
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left w ha) _) hr).trans h

theorem law (hn : 3 ≤ n) (s : Schedule n T σ) :
    Law n T (Fintype.card σ) (probability s) := by
  letI : NeZero n := ⟨by omega⟩
  letI : Nonempty σ := ⟨s.init⟩
  obtain ⟨Q,g,out,hQ,hCuts,hwin⟩ := normalize hn s
  constructor
  · intro a ha
    let r := (Real.exp a - 1)/(n : ℝ)
    have nn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have lo : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
    have hr : 0 < r := div_pos lo nn
    let b := a/r
    have hb0 : 0 < b := div_pos ha hr
    have hb : b ≤ (n : ℝ) := by
      apply (div_le_iff₀ hr).mpr
      dsimp [r]
      rw [mul_div_cancel₀ _ nn.ne']
      linarith [Real.add_one_le_exp a]
    have hx : Real.exp (r*b) ≤ 1 + (n : ℝ)*r := by
      unfold b
      rw [mul_div_cancel₀ _ hr.ne']
      dsimp [r]
      rw [mul_div_cancel₀ _ nn.ne']
      linarith
    have p := combine hCuts hb0.le hb (sq_nonneg (n : ℝ))
      (fun j k hj hjk => bill_pair hCuts hr hx (k:=k) hj hjk)
    rw [hQ, ←mul_assoc] at p
    have q := lift_rate s (mul_nonneg (by norm_num) (sq_nonneg (n : ℝ))) hb0.le out hwin p
    have v := mul_le_mul_of_nonneg_right q hr.le
    rw [mul_assoc ((T : ℝ)^2-T), div_mul_cancel₀ _ hr.ne'] at v
    have eq : 2*(n : ℝ)^2*(a*probability s-r) =
        2*(n : ℝ)^2*(b*probability s-1)*r := by
      unfold b
      field_simp
    exact eq.trans_le v
  · have q := combine hCuts (Nat.cast_nonneg n) (le_refl (n : ℝ))
      (Nat.cast_nonneg n) (fun _ _ hj hjk => simple_pair hCuts hj hjk)
    rw [hQ,←mul_assoc] at q
    exact lift_rate s (by positivity) (Nat.cast_nonneg _) out hwin q

theorem mixture {Ω : Type} [Fintype Ω] (hn : 3 ≤ n)
    (s : Ω → Schedule n T σ) (p : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (ht : (∑ w, p w) = 1) :
    Law n T (Fintype.card σ) (∑ w, p w * probability (s w)) := by
  have pull (r a b M : ℝ) (h : ∀ w, r*(a*probability (s w)-b) ≤ M) :
      r * (a * (∑ w, p w * probability (s w)) - b) ≤ M := by
    calc
      _ = ∑ w, p w * (r * (a * probability (s w) - b)) := by
        conv_rhs =>
          enter [2,w]
          rw [show p w * (r * (a * probability (s w) - b)) =
            (r*a)*(p w * probability (s w)) - r*b*p w by ring]
        rw [sum_sub_distrib,←mul_sum,←mul_sum,ht]
        ring
      _ ≤ ∑ w, p w * M := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (h w) (hp w)
      _ = _ := by rw [←sum_mul,ht,one_mul]
  exact ⟨fun a ha => pull _ _ _ _ (fun w => (law hn (s w)).1 a ha),
         pull _ _ _ _ (fun w => (law hn (s w)).2)⟩

theorem half_of_law {W : ℕ} {p : ℝ} (hn : 3 ≤ n) (h : Law n T W p) (q : 1/2 ≤ p) :
    ((Real.log n - 2)*(n : ℝ)^2 + 2*n ≤ ((T : ℝ)^2-T)*Real.log W) ∧
    (((n : ℝ)-2)*n ≤ ((T : ℝ)^2-T)*T) := by
  have nn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have np : (0 : ℝ) < n := by linarith
  have ll := Real.log_pos nn
  constructor
  · have z := h.1 (Real.log n) ll
    rw [Real.exp_log np] at z
    refine le_trans ?_ z
    have hc : ((Real.log n - 2)*(n : ℝ)^2 + 2*n) =
        2*(n:ℝ)^2*(Real.log n*(1/2)-((n:ℝ)-1)/n) := by
      field_simp
      ring
    rw [hc]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left q ll.le) _) (by positivity)
  · refine le_trans ?_ h.2
    have hp : 0 ≤ (n : ℝ)^2 * (p-1/2) := mul_nonneg (by positivity) (sub_nonneg.mpr q)
    linarith

theorem half (hn : 3 ≤ n) (s : Schedule n T σ) (q : 1/2 ≤ probability s) :
    ((Real.log n - 2)*(n : ℝ)^2+2*n ≤ ((T : ℝ)^2-T)*Real.log (Fintype.card σ)) ∧
    (((n : ℝ)-2)*n ≤ ((T : ℝ)^2-T)*T) := half_of_law hn (law hn s) q

/-- Constant-factor form of the two lower bounds, for natural logarithms. -/
theorem tradeoff {W : ℕ} {p : ℝ} (hn : 4 ≤ n) (hl : 4 ≤ Real.log n)
    (hw : 1 ≤ W) (h : Law n T W p) (q : 1/2 ≤ p) :
    (n : ℝ)^2 * Real.log n ≤ 2 * (T : ℝ)^2 * Real.log W ∧
    (n : ℝ)^2 ≤ 2 * (T : ℝ)^3 := by
  obtain ⟨h₁,h₂⟩ := half_of_law (by omega) h q
  have hw' : 0 ≤ Real.log W := Real.log_nonneg (by exact_mod_cast hw)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (n : ℝ)),
      mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) hw']
  · linarith [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n),sq_nonneg (T : ℝ)]

theorem tradeoff_schedule (hn : 4 ≤ n) (hl : 4 ≤ Real.log n) (s : Schedule n T σ)
    (q : 1/2 ≤ probability s) :
    (n : ℝ)^2 * Real.log n ≤ 2 * (T : ℝ)^2 * Real.log (Fintype.card σ) ∧
    (n : ℝ)^2 ≤ 2 * (T : ℝ)^3 := by
  letI : Nonempty σ := ⟨s.init⟩
  exact tradeoff hn hl Fintype.card_pos (law (by omega) s) q

#print axioms tradeoff_schedule
#print axioms law
#print axioms mixture
#print axioms half
end Sharp
end Recall
end

#check Recall.Sharp.half
#print Recall.Schedule.success
