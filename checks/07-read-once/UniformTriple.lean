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

-- Credit
noncomputable section
open Finset
open scoped Classical
namespace Recall

variable {n : ℕ} {σ : Type}

private def choiceBit (b : ℕ) (g : Tape n → σ) (z : σ) (i y : Fin n) : ℕ :=
  if 0 < credit b g z i y then 1 else 0

private def gain (b : ℕ) (a : Fin n → Fin n → ℕ) (x : Tape n) : ℕ :=
  ∑ i, b * a i (x i)

private def cost (a : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ y, a i y

private theorem row_credit (b : ℕ) (a : Fin n → ℕ) (t : Fin n) :
    (∑ y, (a y : ℝ) * ((b : ℝ) * mark (t = y) - 1)) =
      ↑(b * a t) - (↑(∑ y, a y) : ℝ) := by
  simp only [mul_sub, mul_one, sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
  congr 1
  simp [mark, mul_ite, mul_comm]

-- Select the positive entries before exchanging the order of summation.
private theorem positive_credit (b : ℕ) (g : Tape n → σ) (z : σ) :
    (∑ i, ∑ y, max (credit b g z i y) 0) =
    ∑ x : Tape n, mark (g x = z) *
      ((gain b (choiceBit b g z) x : ℝ) - (cost (choiceBit b g z) : ℝ)) := by
  let a := choiceBit b g z
  have h (i y : Fin n) : max (credit b g z i y) 0 =
      ∑ x : Tape n, mark (g x = z) * (↑(a i y) * ((b : ℝ) * mark (x i = y) - 1)) := by
    by_cases he : 0 < credit b g z i y
    · rw [max_eq_left he.le]
      have ha : a i y = 1 := if_pos he
      simp [ha, credit]
    · rw [max_eq_right (le_of_not_gt he)]
      have ha : a i y = 0 := if_neg he
      simp [ha]
  simp_rw [h]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [← mul_sum, row_credit, sum_sub_distrib, gain, cost, Nat.cast_sum, Nat.cast_mul, a]

private theorem row_bound {b : ℕ} (hb : 2 ^ b ≤ n) (a : Fin n → ℕ)
    (ha : ∀ y, a y = 0 ∨ a y = 1) :
    (∑ y, 2 ^ (b * a y)) ≤ n * 2 ^ (∑ y, a y) := by
  calc
    _ ≤ ∑ y, (1 + n * a y) := by
      apply sum_le_sum
      intro y _
      rcases ha y with h | h
      · simp [h]
      · simp only [h, mul_one]
        exact hb.trans (Nat.le_add_left _ _)
    _ = n * ((∑ y, a y) + 1) := by
      rw [sum_add_distrib, ← mul_sum, Nat.mul_add, Nat.mul_one]
      simp [add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self

-- The exponential weight of a tape factors over its coordinates.
private theorem moment {b : ℕ} (hb : 2 ^ b ≤ n) (g : Tape n → σ) (z : σ) :
    (∑ x : Tape n, (2 : ℝ) ^ gain b (choiceBit b g z) x) ≤
      (Fintype.card (Tape n) : ℝ) * 2 ^ cost (choiceBit b g z) := by
  let a := choiceBit b g z
  have h : (∑ x : Tape n, (2 : ℕ) ^ gain b a x) ≤
      Fintype.card (Tape n) * 2 ^ cost a := by
    calc
      _ = ∏ i, ∑ y, 2 ^ (b * a i y) := by
        rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin n) (fun i y => 2 ^ (b * a i y))]
        simp only [prod_pow_eq_pow_sum, gain]
      _ ≤ ∏ i, n * 2 ^ (∑ y, a i y) := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        apply row_bound hb
        intro y
        unfold a choiceBit
        split <;> simp
      _ = _ := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const]
        simp [cost, Tape]
  exact_mod_cast h

private theorem excess (p q S : ℕ) :
    (p : ℝ) - q ≤ (S : ℝ) + (2 : ℝ) ^ p / 2 ^ (q + S) := by
  by_cases h : q + S ≤ p
  · have he : (2 : ℝ) ^ p / 2 ^ (q + S) = 2 ^ (p - (q + S)) := by
      apply (div_eq_iff (by positivity : (2 : ℝ) ^ (q + S) ≠ 0)).2
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [he]
    have hl : (↑(p - (q + S)) : ℝ) ≤ (2 : ℝ) ^ (p - (q + S)) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := p - (q + S))).le
    rw [Nat.cast_sub h, Nat.cast_add] at hl
    linarith
  · have hl : (p : ℝ) ≤ q + (S : ℝ) := by exact_mod_cast (le_of_not_ge h)
    exact (sub_le_iff_le_add'.mpr hl).trans (le_add_of_nonneg_right (by positivity))

private theorem sum_bound {b : ℕ} (hb : 2 ^ b ≤ n) (g : Tape n → σ) (S : ℕ) (z : σ) :
    (∑ x : Tape n, (2 : ℝ) ^ gain b (choiceBit b g z) x / 2 ^ (cost (choiceBit b g z) + S))
      ≤ (Fintype.card (Tape n) : ℝ) / 2 ^ S := by
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [pow_add, mul_inv_rev, mul_comm ((2 ^ S : ℝ)⁻¹), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact moment hb g z

theorem budget {n b S : ℕ} [NeZero n] {σ : Type} [Fintype σ] (g : Tape n → σ)
    (hb : 2^b ≤ n) (hw : Fintype.card σ ≤ 2^S) :
    (∑ z : σ, ∑ i : Fin n, ∑ y : Fin n, max (credit b g z i y) 0) ≤
      ((S : ℝ) + 1) * (Fintype.card (Tape n) : ℝ) := by
  let a := choiceBit b g
  let w (z : σ) (x : Tape n) := (2 : ℝ) ^ gain b (a z) x / 2 ^ (cost (a z) + S)
  have hw' : (Fintype.card σ : ℝ) ≤ 2 ^ S := by exact_mod_cast hw
  have total : (∑ z : σ, ∑ x : Tape n, w z x) ≤ (Fintype.card (Tape n) : ℝ) := by
    calc
      _ ≤ ∑ _z : σ, (Fintype.card (Tape n) : ℝ) / 2 ^ S :=
        sum_le_sum fun z _ => sum_bound hb g S z
      _ = (Fintype.card σ : ℝ) * ((Fintype.card (Tape n) : ℝ) / 2 ^ S) := by simp
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_left hw' (by positivity)
  simp_rw [positive_credit]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : Tape n, ((S : ℝ) + ∑ z : σ, w z x) := by
      apply sum_le_sum
      intro x _
      simp only [mark, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      refine (excess _ _ S).trans (add_le_add_left ?_ _)
      exact single_le_sum (f := fun z => w z x) (fun _ _ => by unfold w; positivity)
        (mem_univ (g x))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul]
      linarith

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

-- Cylinders
noncomputable section
open Finset
open scoped Classical
namespace Recall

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

def ticket (b : ℕ) (g : Tape n → σ) (out : Tape n → Pick n)
    (z : σ) (i j k y : Fin n) (x : Tape n) : ℝ :=
  (mark (g x = z) * ((b : ℝ) * mark (x i = y) - 1)) *
    mark (i < j ∧ route g out z i j k x ∧ x j = y ∧ x k = y)

/-- The entire suffix, including the output, can only restrict a two-coordinate event. -/
theorem ticket_cost {Q : Finset (Fin n)} {g : Fin n → Tape n → σ} {out : Tape n → Pick n}
    (h : Cuts Q g out) (b : ℕ) (z : σ) (i j k y : Fin n) (hj : j ∈ Q) (hjk : j < k) :
    (n : ℝ)^2 * (∑ x : Tape n, ticket b (g j) out z i j k y x)
      ≤ max (credit b (g j) z i y) 0 := by
  by_cases hi : i < j
  · let u := fun x : Tape n => mark (g j x = z) * ((b : ℝ) * mark (x i = y) - 1)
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

end Recall
end

-- Pair
noncomputable section
open Finset
open scoped Classical
namespace Recall

variable {n : ℕ} {σ : Type}
variable {Q : Finset (Fin n)} {g : Fin n → Tape n → σ} {out : Tape n → Pick n}

def invoice (b : ℕ) (out : Tape n → Pick n) (j k : Fin n) (x : Tape n) : ℝ :=
   mark ((out x).j = j ∧ (out x).k = k) * ((b : ℝ) * mark (good out x) - 1)

theorem bill_one (b : ℕ) (out : Tape n → Pick n) (x : Tape n) :
    (∑ j, ∑ k, invoice b out j k x) = (b : ℝ) * mark (good out x) - 1 := by
  rw [Fintype.sum_eq_single (out x).j]
  · rw [Fintype.sum_eq_single (out x).k]
    · simp [invoice]
    · intro k hk
      simp [invoice, Ne.symm hk]
  · intro j hj
    simp [invoice, Ne.symm hj]

theorem bill_reduce [Fintype σ] (h : Cuts Q g out) (b : ℕ) {j : Fin n} (hj : j ∈ Q)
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
theorem bill_pair [NeZero n] [Fintype σ] (h : Cuts Q g out)
    {b S : ℕ} (hb : 2^b ≤ n) (hw : Fintype.card σ ≤ 2^S)
    {j k : Fin n} (hj : j ∈ Q) (hjk : j < k) :
    (n : ℝ)^2 * (∑ x, invoice b out j k x) ≤
      ((S : ℝ) + 1) * (Fintype.card (Tape n) : ℝ) := by
  calc
    _ ≤ (n : ℝ)^2 * (∑ x : Tape n, ∑ z : σ, ∑ i, ∑ y, ticket b (g j) out z i j k y x) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => bill_reduce h b hj k x) (sq_nonneg _)
    _ = ∑ z : σ, ∑ i, ∑ y, (n : ℝ)^2 * (∑ x, ticket b (g j) out z i j k y x) := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm,mul_sum]
    _ ≤ ∑ z : σ, ∑ i, ∑ y, max (credit b (g j) z i y) 0 :=
      sum_le_sum fun z _ => sum_le_sum fun i _ => sum_le_sum fun y _ => ticket_cost h b z i j k y hj hjk
    _ ≤ _ := budget (g j) hb hw

end Recall
end

-- Unread
noncomputable section
open Finset
open scoped Classical
namespace Recall
variable {n : ℕ} {σ : Type} {Q : Finset (Fin n)}
         {g : Fin n → Tape n → σ} {out : Tape n → Pick n}

theorem bad_order {j k : Fin n} (hjk : ¬ j < k) (b : ℕ)
    (out : Tape n → Pick n) (x : Tape n) : invoice b out j k x = 0 := by
  have h : ¬ ((out x).j = j ∧ (out x).k = k) := by
    rintro ⟨rfl,rfl⟩
    exact hjk (out x).jk
  simp [invoice,h]

theorem no_good_guess [NeZero n] {b : ℕ} (hb : b ≤ n) (k y : Fin n)
    (u : Tape n → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hne : ∀ x w : Tape n, (∀ a, a ≠ k → x a = w a) → u x = u w) :
    (∑ x : Tape n, u x * ((b : ℝ) * mark (x k = y) - 1)) ≤ 0 := by
  let v := fun x : Tape n => (b : ℝ) * mark (x k = y) - 1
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
theorem bill_unread [NeZero n] {b : ℕ} (hb : b ≤ n) (h : Cuts Q g out)
    {j k : Fin n} (hjk : j < k) (hk : k ∉ Q) :
    (∑ x, invoice b out j k x) ≤ 0 := by
  let u := fun (y : Fin n) (x : Tape n) => mark ((out x).j = j ∧ (out x).k = k ∧ x j = y)
  calc
    _ ≤ ∑ x : Tape n, ∑ y : Fin n, u y x * ((b : ℝ)*mark (x k = y) - 1) := by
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
            exact sub_le_sub_right (mul_le_mul_of_nonneg_left side (Nat.cast_nonneg _)) _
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

end Recall
end

-- Birthday
noncomputable section
open Finset
open scoped Classical
namespace Recall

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

end Recall
end

-- Bounds
noncomputable section
open Finset
open scoped Classical

namespace Recall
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
theorem combine (h : Cuts Q g out) {b : ℕ} (hb : b ≤ n)
    {r B : ℝ} (hr : 0 ≤ r) (bound : ∀ j k : Fin n, j ∈ Q → j < k →
      r * (∑ x, invoice b out j k x) ≤ B) :
    2*r*((b : ℝ) * (∑ x, mark (good out x)) - Fintype.card (Tape n))
      ≤ ((Q.card : ℝ)^2 - Q.card)*B := by
  let v (j k : Fin n) := r * ∑ x, invoice b out j k x
  let top (j k : Fin n) := mark (j ∈ Q) * mark (k ∈ Q) * B
  have trivial (j k : Fin n) (bad : ¬j < k) : v j k = 0 := by simp [v,bad_order bad]
  have one (j k : Fin n) (lt : j < k) : v j k ≤ top j k := by
    by_cases mem : k ∈ Q
    · have hj := h.down j k lt mem
      simpa [v,top,mem,hj] using bound j k hj lt
    · simp only [top,mark_no mem,mul_zero,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr (bill_unread hb h lt mem)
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
      r * ((b : ℝ) * (∑ x, mark (good out x)) - Fintype.card (Tape n)) := by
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

theorem full_cut_bound [Fintype σ] (h : Cuts Q g out)
    {b S : ℕ} (hb : 2^b ≤ n) (hw : Fintype.card σ ≤ 2^S) :
    2*(n : ℝ)^2*((b : ℝ) * (∑ x, mark (good out x)) - Fintype.card (Tape n)) ≤
      ((Q.card : ℝ)^2-Q.card)*(((S : ℝ)+1)*Fintype.card (Tape n)) :=
  combine h ((Nat.lt_two_pow_self (n := b)).le.trans hb)
    (sq_nonneg _) (fun _ _ hj hjk => bill_pair h hb hw hj hjk)

theorem birthday_cut_bound (h : Cuts Q g out) :
    2*(n : ℝ)*((n : ℝ) * (∑ x, mark (good out x)) - Fintype.card (Tape n)) ≤
      ((Q.card : ℝ)^2-Q.card)*((Q.card : ℝ)*Fintype.card (Tape n)) :=
  combine h (le_refl n) (Nat.cast_nonneg _) (fun _ _ hj hjk => simple_pair h hj hjk)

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

-- Main
noncomputable section
open Finset
open scoped Classical
namespace Recall

variable {n T b S : ℕ} {σ : Type} [Fintype σ]

/-- Uniform input probability. No restriction that the reported addresses have been read. -/
def probability (s : Schedule n T σ) : ℝ :=
  (∑ x : Tape n, mark (s.success x)) / Fintype.card (Tape n)

def RateBounds (n T b S : ℕ) (p : ℝ) : Prop :=
  2*(n : ℝ)^2*((b : ℝ)*p-1) ≤ ((T : ℝ)^2-T)*((S : ℝ)+1) ∧
  2*(n : ℝ)*((n : ℝ)*p-1) ≤ ((T : ℝ)^2-T)*T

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

theorem finite_bound (hn : 3 ≤ n) (s : Schedule n T σ)
    (hb : 2^b ≤ n) (hw : Fintype.card σ ≤ 2^S) :
    RateBounds n T b S (probability s) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨Q,g,out,hQ,hCuts,hwin⟩ := normalize hn s
  have h₁ := full_cut_bound hCuts hb hw
  have h₂ := birthday_cut_bound hCuts
  rw [hQ,←mul_assoc] at h₁
  rw [hQ,←mul_assoc] at h₂
  exact ⟨lift_rate s (by positivity) (by positivity) out hwin h₁,
         lift_rate s (by positivity) (by positivity) out hwin h₂⟩

/-- A finite mixture of deterministic schedules and transition programs. -/
theorem randomized_bound {Ω : Type} [Fintype Ω] (hn : 3 ≤ n)
    (s : Ω → Schedule n T σ) (p : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (ht : (∑ w, p w) = 1)
    (hb : 2^b ≤ n) (hw : Fintype.card σ ≤ 2^S) :
    RateBounds n T b S (∑ w, p w * probability (s w)) := by
  have pull (r a M : ℝ) (h : ∀ w, r * (a*probability (s w)-1) ≤ M) :
      r * (a * (∑ w, p w * probability (s w)) - 1) ≤ M := by
    calc
      _ = ∑ w, p w * (r * (a * probability (s w) - 1)) := by
        conv_rhs =>
          enter [2,w]
          rw [show p w * (r * (a * probability (s w) - 1)) =
            (r*a)*(p w * probability (s w)) - r*p w by ring]
        rw [sum_sub_distrib,←mul_sum,←mul_sum,ht]
        ring
      _ ≤ ∑ w, p w * M := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (h w) (hp w)
      _ = _ := by rw [←sum_mul,ht,one_mul]
  exact ⟨pull _ _ _ (fun w => (finite_bound hn (s w) hb hw).1),
         pull _ _ _ (fun w => (finite_bound hn (s w) hb hw).2)⟩

theorem rate_half {p : ℝ} (h : RateBounds n T b S p) (q : 1/2 ≤ p) :
    ((b : ℝ)-2)*n^2 ≤ ((T : ℝ)^2-T)*(S+1) ∧
    ((n : ℝ)-2)*n ≤ ((T : ℝ)^2-T)*T := by
  constructor
  · refine le_trans ?_ h.1
    have hp : 0 ≤ ((n : ℝ)^2*b) * (p-1/2) := mul_nonneg (by positivity) (sub_nonneg.mpr q)
    linarith
  · refine le_trans ?_ h.2
    have hp : 0 ≤ (n : ℝ)^2 * (p-1/2) := mul_nonneg (by positivity) (sub_nonneg.mpr q)
    linarith

theorem half_bound (hn : 3 ≤ n) (s : Schedule n T σ)
    (hb : 2^b ≤ n) (hw : Fintype.card σ ≤ 2^S) (q : 1/2 ≤ probability s) :
    ((b : ℝ)-2)*n^2 ≤ ((T : ℝ)^2-T)*(S+1) ∧
    ((n : ℝ)-2)*n ≤ ((T : ℝ)^2-T)*T :=
  rate_half (finite_bound hn s hb hw) q

#print axioms finite_bound
#print axioms randomized_bound
#print axioms half_bound

end Recall
end

#check Recall.half_bound
#print Recall.Schedule.success
