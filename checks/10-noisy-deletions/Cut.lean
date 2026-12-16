import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# A separating encoder for the first jump

The input is a sorted table of n+k clipped and translated old observations.
A deletion history is a split into a sorted table of n surviving values and
a sorted table of k missing values. The split is expressed by equality of
counts below **every** real threshold, retaining multiplicity. Ranks start
at 1. Values outside the specified rank interval are never constrained.

For two possible histories, a one-sided bound of λ on matched surviving
values suffices. If one missing rank increases by more than nλ+ε, their old
tables get different codes. Thus for two-sided matching the diameter at each
missing rank is at most nλ+ε per code. A constructive decoder is
verified below for sorted survivor upper bounds. The proofs concern the
normalized model and leave the physical reduction and matching lower bound
to separate arguments.
-/

noncomputable section
namespace FirstJump

/-- ε is the extra permitted diameter, λ is survivor tolerance, and
A is the old range left after subtracting nλ. -/
structure Scale where
  eps : ℝ
  gap : ℝ
  A : ℝ
  eps_pos : 0 < eps
  eps_lt : eps < A
  A_le : A ≤ gap + eps

namespace Scale

variable (p : Scale)

def b : ℕ := ⌈p.A / p.eps⌉₊ - 1
def t : ℝ := p.b * p.eps
def cut (i : ℕ) : ℝ := i * p.gap + p.t
def P (n : ℕ) : ℝ := n * p.gap + p.eps
def M (n : ℕ) : ℝ := n * p.gap + p.A

theorem gap_pos : 0 < p.gap := by linarith [p.eps_lt, p.A_le]

theorem ceil_eq : (p.b : ℝ) + 1 = (⌈p.A / p.eps⌉₊ : ℝ) := by
  have hc := Nat.ceil_pos.mpr (div_pos (p.eps_pos.trans p.eps_lt) p.eps_pos)
  have he : p.b + 1 = ⌈p.A / p.eps⌉₊ := Nat.sub_add_cancel hc
  exact_mod_cast he

theorem w_le_t : p.A - p.eps ≤ p.t := by
  have h := Nat.le_ceil (p.A / p.eps)
  rw [← p.ceil_eq, div_le_iff₀ p.eps_pos] at h
  unfold t
  linarith

theorem t_lt_A : p.t < p.A := by
  have h := Nat.ceil_lt_add_one
    (div_pos (p.eps_pos.trans p.eps_lt) p.eps_pos).le
  rw [← p.ceil_eq] at h
  exact (lt_div_iff₀ p.eps_pos).mp (lt_of_add_lt_add_right h)

theorem b_pos : 0 < p.b := by
  have ht := p.w_le_t
  by_contra! hb
  simp [t, Nat.eq_zero_of_le_zero hb] at ht
  linarith [p.eps_lt]

theorem cut_step (i : ℕ) : p.cut (i+1) = p.cut i + p.gap := by
  unfold cut
  push_cast
  ring

theorem cut_low (i : ℕ) : p.A - p.eps ≤ p.cut i :=
  p.w_le_t.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg i) p.gap_pos.le))

theorem cut_high {i n : ℕ} (h : i < n) : p.cut i < p.P n := by
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hmul := mul_le_mul_of_nonneg_right hi p.gap_pos.le
  unfold cut P
  linarith [p.A_le, p.t_lt_A]

end Scale

/-- Only real entries indexed from 1 through m participate. -/
structure Table (m : ℕ) where
  val : ℕ → ℝ
  ordered : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ m → val i ≤ val j

variable {m n k : ℕ}

namespace Table

variable (x : Table m)

def below (a : ℝ) : ℕ := ((Finset.range m).filter fun i => x.val (i+1) < a).card

theorem below_le (a : ℝ) : x.below a ≤ m := by
  unfold below
  simpa only [Finset.card_range] using
    Finset.card_le_card (Finset.filter_subset (fun i => x.val (i+1) < a) (Finset.range m))

theorem rank {i : ℕ} {a : ℝ} (hi : 1 ≤ i) (him : i ≤ m) :
    i ≤ x.below a ↔ x.val i < a := by
  constructor
  · intro hc
    by_contra! hx
    have hs : ((Finset.range m).filter fun j => x.val (j+1) < a) ⊆
        Finset.range (i-1) := by
      intro j hj
      obtain ⟨hj, hlt⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_range.mp hj
      apply Finset.mem_range.mpr
      by_contra! hji
      exact (not_lt_of_ge (hx.trans (x.ordered hi (by omega) hjm))) hlt
    have hu : x.below a ≤ i-1 := by
      simpa only [Finset.card_range, below] using Finset.card_le_card hs
    omega
  · intro hx
    have hs : Finset.range i ⊆ ((Finset.range m).filter fun j => x.val (j+1) < a) := by
      intro j hj
      have hji := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (x.ordered (Nat.succ_pos j) hji him).trans_lt hx⟩
    simpa only [Finset.card_range, below] using Finset.card_le_card hs

/-- The old observation domain, after clipping. -/
def InRange (M : ℝ) : Prop := ∀ i, 1 ≤ i → i ≤ m → 0 ≤ x.val i ∧ x.val i ≤ M

end Table

/-- The old table is the multiset union of the two sorted sublists. -/
structure History (n k : ℕ) (x : Table (n+k)) where
  lost : Table k
  kept : Table n
  split : ∀ a, x.below a = lost.below a + kept.below a

variable {x y : Table (n+k)}

namespace History

variable (hx : History n k x) (hy : History n k y)

/-- One direction of the matched-survivor condition. -/
def Matches (gap : ℝ) : Prop := ∀ i, 1 ≤ i → i ≤ n → hx.kept.val i ≤ hy.kept.val i + gap

theorem kept_shift {g : ℝ} (h : hx.Matches hy g) (a : ℝ) :
    hy.kept.below a ≤ hx.kept.below (a + g) := by
  by_cases he : hy.kept.below a = 0
  · simp [he]
  have hu := hy.kept.below_le a
  have hl : 1 ≤ hy.kept.below a := by omega
  exact (hx.kept.rank hl hu).mpr ((h _ hl hu).trans_lt
    (add_lt_add_right ((hy.kept.rank hl hu).mp le_rfl) g))

/-- One extra missing item below the shifted threshold pays for the extra rank. -/
theorem shift {g a : ℝ} {j : ℕ} (h : hx.Matches hy g)
    (hj : 1 ≤ j) (hjk : j ≤ k)
    (hl : hx.lost.val j < a + g) (hr : a ≤ hy.lost.val j) :
    y.below a + 1 ≤ x.below (a + g) := by
  have hl' := (hx.lost.rank hj hjk).mpr hl
  have hr' := mt (hy.lost.rank hj hjk).mp (not_lt.mpr hr)
  rw [hx.split, hy.split]
  have hs := hx.kept_shift hy h a
  omega

theorem left_rank {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    x.val j ≤ hx.lost.val j := by
  by_contra! h
  have hc := (hx.lost.rank hj hjk).mpr h
  have h' : j ≤ x.below (x.val j) := by rw [hx.split]; omega
  exact lt_irrefl _ ((x.rank hj (by omega)).mp h')

theorem right_rank {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    hx.lost.val j ≤ x.val (j+n) := by
  by_contra! h
  have hc := (x.rank (by omega : 1 ≤ j+n) (by omega)).mpr h
  rw [hx.split] at hc
  have hu := hx.kept.below_le (hx.lost.val j)
  exact lt_irrefl _ ((hx.lost.rank hj hjk).mp (by omega : j ≤ hx.lost.below (hx.lost.val j)))

end History

namespace Encoder

variable (p : Scale)

/-- At each cut, subtract the number of steps and clip to [0,k]. -/
def c (n k : ℕ) (x : Table (n+k)) (i : ℕ) : ℕ := min k (x.below (p.cut i) - i)
def L (n k : ℕ) (x : Table (n+k)) : ℕ := c p n k x 0

theorem L_le (x : Table (n+k)) : L p n k x ≤ k := min_le_left _ _

/-- n+1 is the sentinel for no drop, also written d = ∞ in the note. -/
private theorem drop_exists (x : Table (n+k)) :
    ∃ i, n < i ∨ c p n k x i < L p n k x := ⟨n+1, Or.inl (by omega)⟩

def d (n k : ℕ) (x : Table (n+k)) : ℕ := Nat.find (drop_exists p x)

theorem d_pos (x : Table (n+k)) : 1 ≤ d p n k x := by
  have h : n < d p n k x ∨ c p n k x (d p n k x) < L p n k x :=
    Nat.find_spec (drop_exists p x)
  by_contra! he
  rw [show d p n k x = 0 by omega] at h
  unfold L at h
  omega

theorem d_le (x : Table (n+k)) : d p n k x ≤ n+1 :=
  Nat.find_min' (drop_exists p x) (Or.inl (by omega))

theorem before_drop (x : Table (n+k)) {i : ℕ} (hi : i < d p n k x) :
    L p n k x ≤ c p n k x i := by
  have h := Nat.find_min (drop_exists p x) hi
  exact le_of_not_gt fun he => h (Or.inr he)

theorem at_drop (x : Table (n+k)) (hi : d p n k x ≤ n) :
    c p n k x (d p n k x) < L p n k x :=
  (Nat.find_spec (drop_exists p x)).resolve_left (not_lt.mpr hi)

theorem low_rank (x : Table (n+k)) (hl : 1 ≤ L p n k x)
    (hd : d p n k x = n+1) {i : ℕ} (hi : i ≤ n) :
    x.val (L p n k x + i) < p.cut i := by
  have hc := before_drop p x (show i < d p n k x by omega)
  have hL := L_le p x
  unfold c at hc
  exact (x.rank (by omega) (by omega)).mp (by omega)

end Encoder

open Encoder

/-- An oriented pair requiring distinct codes. j is a missing rank, not an
original table position. The encoder cannot use either history. -/
structure Conflict (p : Scale) (hx : History n k x) (hy : History n k y) (j : ℕ) : Prop where
  x_range : x.InRange (p.M n)
  y_range : y.InRange (p.M n)
  matched : hx.Matches hy p.gap
  j_pos : 1 ≤ j
  j_le : j ≤ k
  far : hx.lost.val j + p.P n < hy.lost.val j

variable {p : Scale} {hx : History n k x} {hy : History n k y} {j : ℕ}

namespace Conflict

variable (h : Conflict p hx hy j)
include h

theorem low : hx.lost.val j < p.A - p.eps := by
  have hy' := (hy.right_rank h.j_pos h.j_le).trans
    (h.y_range _ (by have := h.j_pos; omega) (by have := h.j_le; omega)).2
  have hf := h.far
  unfold Scale.M at hy'
  unfold Scale.P at hf
  linarith

theorem high : p.P n < hy.lost.val j := by
  have hx' := (h.x_range j h.j_pos (by have := h.j_le; omega)).1.trans
    (hx.left_rank h.j_pos h.j_le)
  linarith [h.far]

theorem j_le_L : j ≤ L p n k x := by
  have hcount := (hx.lost.rank h.j_pos h.j_le).mpr (h.low.trans_le (p.cut_low 0))
  unfold L c
  rw [hx.split]
  have := h.j_le
  omega

theorem shift_cut {i : ℕ} (hi : i < n) : c p n k y i ≤ c p n k x (i+1) := by
  have hl := h.low.trans_le (p.cut_low (i+1))
  rw [p.cut_step] at hl
  have hs := hx.shift hy h.matched h.j_pos h.j_le hl ((p.cut_high hi).trans h.high).le
  unfold c
  rw [p.cut_step]
  omega

/-- With equal L, a finite drop on y forces a strictly later drop on x.
If y never drops then neither does x. -/
theorem drop_order (hL : L p n k x = L p n k y) :
    d p n k y < d p n k x ∨ (d p n k y = n+1 ∧ d p n k x = n+1) := by
  have hdx := d_le p x
  have hdy := d_le p y
  by_cases hd : d p n k x ≤ n
  · left
    by_contra! he
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show d p n k x ≠ 0 by
      have := d_pos p x
      omega)
    have a := before_drop p y (show i < d p n k y by omega)
    have b := h.shift_cut (show i < n by omega)
    have c' := at_drop p x hd
    rw [hi, hL] at c'
    exact (not_lt.mpr (a.trans b)) c'
  · omega

/-- The two filters leave only the last small rank in the no-drop branch. -/
theorem last_rank (hn : 1 ≤ n) (hL : L p n k x = L p n k y)
    (hd : d p n k x = d p n k y) :
    d p n k x = n+1 ∧ d p n k y = n+1 ∧ j = L p n k x := by
  have horder := h.drop_order hL
  have hx' : d p n k x = n+1 := by omega
  have hy' : d p n k y = n+1 := by omega
  refine ⟨hx', hy', ?_⟩
  have hle := h.j_le_L
  have hj := h.j_pos
  by_contra! hne
  have hu := L_le p y
  have hcut := low_rank p y (by omega) hy' (show n-1 ≤ n by omega)
  have hr := hy.right_rank hj h.j_le
  have hi : j+n ≤ L p n k y + (n-1) := by omega
  have hbound := hr.trans (y.ordered (by omega) hi (by omega))
  exact (not_lt.mpr hbound) (hcut.trans ((p.cut_high (by omega : n-1 < n)).trans h.high))

/-- A displaced rank inequality. If it failed, use the larger rank minus
λ as a strict threshold. The two range bounds put both missing values on
the requisite sides, so the shift lemma gives an impossible strict count. -/
theorem rank_step {r : ℕ} (hr : 1 ≤ r) (hrm : r < n+k) :
    x.val (r+1) ≤ y.val r + p.gap := by
  by_contra! he
  let a := x.val (r+1) - p.gap
  have hright : a ≤ hy.lost.val j := by
    have hM := (h.x_range (r+1) (by omega) hrm).2
    have hp := h.high
    unfold Scale.M at hM
    unfold Scale.P at hp
    unfold a
    linarith [p.A_le]
  have hleft : hx.lost.val j < a + p.gap := by
    have hy' := (h.y_range r hr (by omega)).1
    unfold a
    linarith [h.low, p.A_le]
  have hs := hx.shift hy h.matched h.j_pos h.j_le hleft hright
  have hyc := (y.rank hr hrm.le).mpr (show y.val r < a by unfold a; linarith)
  rw [show a + p.gap = x.val (r+1) by unfold a; ring] at hs
  exact lt_irrefl _ ((x.rank (Nat.succ_pos r) hrm).mp (by omega : r+1 ≤ x.below (x.val (r+1))))

end Conflict

namespace Encoder

/-- The natural floor already clips negative inputs to zero. -/
def T (p : Scale) (i : ℕ) (a : ℝ) : ℕ := min p.b ⌊(a - i * p.gap) / p.eps⌋₊

theorem T_lt {a : ℝ} {i : ℕ} (ha : a < p.cut i) : T p i a < p.b := by
  have hdiv : (a - i * p.gap) / p.eps < p.b :=
    (div_lt_iff₀ p.eps_pos).mpr (by unfold Scale.cut Scale.t at ha; linarith)
  exact lt_of_le_of_lt (min_le_right _ _) ((Nat.floor_lt' p.b_pos.ne').mpr hdiv)

theorem T_step {a b : ℝ} (i : ℕ) (h : a ≤ b + p.gap) :
    T p (i+1) a ≤ T p i b := by
  apply min_le_min le_rfl
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ p.eps_pos.le
  push_cast
  linarith

theorem T_ends {a b : ℝ} (ha : 0 ≤ a) (ht : a < p.cut 0)
    (hf : a + p.P n < b) : T p 0 a < T p n b := by
  have hsmall := T_lt ht
  have hfloor := Nat.floor_le (div_nonneg ha p.eps_pos.le)
  have hreal : (T p 0 a : ℝ) ≤ a / p.eps := by
    simp only [T, Nat.cast_zero, zero_mul, sub_zero]
    exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) hfloor
  have hstep : ((T p 0 a + 1 : ℕ) : ℝ) ≤ (b - n * p.gap) / p.eps := by
    rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ p.eps_pos]
    rw [le_div_iff₀ p.eps_pos] at hreal
    unfold Scale.P at hf
    linarith
  exact le_min hsmall (Nat.le_floor hstep)

def term (p : Scale) (n k : ℕ) (x : Table (n+k)) (i : ℕ) : ℕ :=
  T p i (x.val (L p n k x + i))

def stair (p : Scale) (n k : ℕ) (x : Table (n+k)) : ℕ :=
  ∑ i ∈ Finset.range (n+1), term p n k x i

theorem stair_le (hl : 1 ≤ L p n k x) (hd : d p n k x = n+1) :
    stair p n k x ≤ (n+1) * (p.b-1) := by
  calc
    stair p n k x ≤ ∑ _i ∈ Finset.range (n+1), (p.b-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlt : term p n k x i < p.b :=
        T_lt (low_rank p x hl hd (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      omega
    _ = (n+1) * (p.b-1) := by simp

theorem sum_lt {f g : ℕ → ℕ} (hstep : ∀ i, i < n → f (i+1) ≤ g i)
    (hend : f 0 < g n) :
    ∑ i ∈ Finset.range (n+1), f i < ∑ i ∈ Finset.range (n+1), g i := by
  rw [Finset.sum_range_succ' f, Finset.sum_range_succ g]
  exact Nat.add_lt_add_of_le_of_lt
    (Finset.sum_le_sum (fun i hi => hstep i (Finset.mem_range.mp hi))) hend

end Encoder

/-- All shifted summands are dominated. The end-to-end term gains at least one. -/
theorem Conflict.stair_lt (h : Conflict p hx hy j) (hn : 1 ≤ n)
    (hL : L p n k x = L p n k y) (hd : d p n k x = d p n k y) :
    stair p n k x < stair p n k y := by
  obtain ⟨hdx, _, hjx⟩ := h.last_rank hn hL hd
  have hj := h.j_pos
  have hjk := h.j_le
  apply sum_lt
  · intro i hi
    unfold term
    rw [← hL, ← Nat.add_assoc]
    exact T_step i (h.rank_step (by omega) (by omega))
  · have hx0 := low_rank p x (by omega) hdx (Nat.zero_le n)
    have hgap := (add_le_add_right (hx.left_rank hj hjk) (p.P n)).trans_lt
      (h.far.trans_le (hy.right_rank hj hjk))
    unfold term
    rw [← hL, ← hjx, Nat.add_zero]
    rw [← hjx, Nat.add_zero] at hx0
    exact T_ends (h.x_range _ hj (by omega)).1 hx0 hgap

namespace Encoder

/-- Each positive L has a block of width (n+1)b. Positions 1..n denote
finite drops. Positions n+1 onward represent no drop and a staircase sum. -/
def width (p : Scale) (n : ℕ) : ℕ := (n+1) * p.b

def position (p : Scale) (n k : ℕ) (x : Table (n+k)) : ℕ :=
  if d p n k x ≤ n then d p n k x else n+1 + stair p n k x

theorem position_pos (p : Scale) (x : Table (n+k)) : 1 ≤ position p n k x := by
  have := d_pos p x
  unfold position
  split <;> omega

theorem position_le (hl : 1 ≤ L p n k x) : position p n k x ≤ width p n := by
  have he : width p n = (n+1) * (p.b-1) + (n+1) := by
    unfold width
    conv => lhs; rw [← Nat.sub_add_cancel p.b_pos, Nat.mul_add, Nat.mul_one]
  unfold position
  split
  · omega
  · have hd := d_le p x
    have hs := stair_le hl (by omega)
    omega

def code (p : Scale) (n k : ℕ) (x : Table (n+k)) : ℕ :=
  if L p n k x = 0 then 0 else (L p n k x - 1) * width p n + position p n k x

theorem block (hl : 1 ≤ L p n k x) :
    (L p n k x - 1) * width p n < code p n k x ∧
    code p n k x ≤ L p n k x * width p n := by
  rw [code, if_neg (by omega)]
  have he : L p n k x * width p n = (L p n k x - 1) * width p n + width p n := by
    conv => lhs; rw [← Nat.sub_add_cancel hl, Nat.add_mul, Nat.one_mul]
  have hu := position_le hl
  have hd := position_pos p x
  omega

theorem code_le (p : Scale) (x : Table (n+k)) : code p n k x ≤ L p n k x * width p n := by
  by_cases hl : L p n k x = 0
  · simp [code, hl]
  exact (block (by omega : 1 ≤ L p n k x)).2

theorem code_lt_of_L_lt (hl : L p n k x < L p n k y) : code p n k x < code p n k y :=
  ((code_le p x).trans (Nat.mul_le_mul_right _ (show L p n k x ≤ L p n k y - 1 by omega))).trans_lt
    (block (by omega : 1 ≤ L p n k y)).1

theorem read_code (hl : 1 ≤ L p n k x) (he : code p n k x = code p n k y) :
    L p n k x = L p n k y ∧ d p n k x = d p n k y ∧
    (d p n k x = n+1 → stair p n k x = stair p n k y) := by
  have hL : L p n k x = L p n k y :=
    le_antisymm (le_of_not_gt (fun h => (code_lt_of_L_lt h).ne he.symm))
      (le_of_not_gt (fun h => (code_lt_of_L_lt h).ne he))
  refine ⟨hL, ?_⟩
  rw [code, code, if_neg (by omega), if_neg (by omega), hL] at he
  have hpos := Nat.add_left_cancel he
  have hx' := d_le p x
  have hy' := d_le p y
  unfold position at hpos
  split at hpos <;> split at hpos <;> omega

/-- The message is computed solely from the old table and public parameters. -/
def encode (p : Scale) (n k : ℕ) (x : Table (n+k)) : Fin (1 + k * (n+1) * p.b) :=
  ⟨code p n k x, by
    have h := (code_le p x).trans (Nat.mul_le_mul_right _ (L_le p x))
    unfold width at h
    rw [← Nat.mul_assoc] at h
    omega⟩

end Encoder

/-- Separation in the normalized model for ε < A ≤ λ + ε and n ≥ 1. -/
theorem Conflict.separates (h : Conflict p hx hy j) (hn : 1 ≤ n) :
    encode p n k x ≠ encode p n k y := by
  intro he
  have hc : code p n k x = code p n k y := congrArg Fin.val he
  obtain ⟨hL, hd, hs⟩ := read_code (h.j_pos.trans h.j_le_L) hc
  exact (h.stair_lt hn hL hd).ne (hs (h.last_rank hn hL hd).1)

/-- Equal messages give a diameter bound for each missing rank across any
two histories with matched survivors. Only the old observations are inputs
to the encoder. -/
theorem diameter (hn : 1 ≤ n) (hrx : x.InRange (p.M n)) (hry : y.InRange (p.M n))
    (he : encode p n k x = encode p n k y)
    (hs : ∀ i, 1 ≤ i → i ≤ n → |hx.kept.val i - hy.kept.val i| ≤ p.gap)
    (hj : 1 ≤ j) (hjk : j ≤ k) : |hx.lost.val j - hy.lost.val j| ≤ p.P n := by
  have hxy : hx.Matches hy p.gap := by
    intro i hi hin
    linarith [(abs_le.mp (hs i hi hin)).2]
  have hyx : hy.Matches hx p.gap := by
    intro i hi hin
    linarith [(abs_le.mp (hs i hi hin)).1]
  apply abs_le.mpr
  constructor
  · by_contra! hf
    have h : Conflict p hx hy j := ⟨hrx, hry, hxy, hj, hjk, by linarith⟩
    exact h.separates hn he
  · by_contra! hf
    have h : Conflict p hy hx j := ⟨hry, hrx, hyx, hj, hjk, by linarith⟩
    exact h.separates hn he.symm


/-! ## Explicit decoder

The auxiliary input v is a sorted list of upper bounds for the surviving
old observations. If u is the centered new list, the intended input is
v_i = min(M, u_i + λ/2). The reader takes the integer code, v, and the
missing rank j. It never takes a deletion history. All arithmetic on reals
is exact in the model. The Lean definitions use noncomputable real operations.
-/

namespace Decoder

def w (p : Scale) : ℝ := p.A - p.eps

theorem w_pos (p : Scale) : 0 < w p := sub_pos.mpr p.eps_lt

theorem w_le_gap (p : Scale) : w p ≤ p.gap := by unfold w; linarith [p.A_le]

theorem w_le_P (p : Scale) (hn : 1 ≤ n) : w p ≤ p.P n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h' := mul_le_mul_of_nonneg_right h p.gap_pos.le
  unfold Scale.P
  linarith [w_le_gap p, p.eps_pos]

/-- The quotient recovers L, with 0 reserved for the special code. -/
def readL (p : Scale) (n a : ℕ) : ℕ :=
  if a = 0 then 0 else (a-1) / width p n + 1

/-- The remainder recovers the one-based position within a positive block. -/
def readPosition (p : Scale) (n a : ℕ) : ℕ := (a-1) % width p n + 1

theorem unpack (hl : 1 ≤ L p n k x) :
    readL p n (code p n k x) = L p n k x ∧
    readPosition p n (code p n k x) = position p n k x := by
  have hpos := position_pos p x
  have hsmall : position p n k x - 1 < width p n := by
    have := position_le hl
    omega
  have hcode : code p n k x ≠ 0 := by have := (block hl).1; omega
  have he : code p n k x - 1 = (position p n k x - 1) + (L p n k x - 1) * width p n := by
    rw [code, if_neg (by omega), Nat.add_sub_assoc hpos, Nat.add_comm]
  have hw : 0 < width p n := by omega
  unfold readL readPosition
  rw [if_neg hcode, he, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hsmall,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsmall]
  omega

/-- v_i is between the old survivor and that value plus λ. -/
def Valid (p : Scale) (hx : History n k x) (v : Table n) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → hx.kept.val i ≤ v.val i ∧ v.val i ≤ hx.kept.val i + p.gap

variable {v : Table n}

def observed (p : Scale) (v : Table n) : ℕ :=
  ∑ i ∈ Finset.range n, T p (i+1) (v.val (i+1))

/-- Natural subtraction clips at zero, then min clips at w. -/
def central (p : Scale) (v : Table n) (C : ℕ) : ℝ :=
  min (w p) ((C - observed p v : ℕ) * p.eps)

/-- The finite branch compares v to the right cut. This is equivalent to
comparing the centered new readings to the midpoint (see below). -/
def origin (p : Scale) (v : Table n) (l pos j : ℕ) : ℝ :=
  if l = 0 then w p
  else if pos ≤ n then
    if j + v.below (p.cut pos) < l + pos then 0 else w p
  else if j < l then 0
  else if l < j then w p
  else central p v (pos - (n+1))

def decode (p : Scale) (v : Table n) (a j : ℕ) : ℝ :=
  origin p v (readL p n a) (readPosition p n a) j

theorem decode_eq (p : Scale) (v : Table n) (x : Table (n+k)) (j : ℕ) :
    decode p v (encode p n k x).val j = origin p v (L p n k x) (position p n k x) j := by
  change decode p v (code p n k x) j = _
  unfold decode
  by_cases hl : L p n k x = 0
  · simp [hl, code, readL, origin]
  · rw [(unpack (by omega : 1 ≤ L p n k x)).1, (unpack (by omega : 1 ≤ L p n k x)).2]

theorem origin_range (p : Scale) (v : Table n) (l pos j : ℕ) :
    0 ≤ origin p v l pos j ∧ origin p v l pos j ≤ w p := by
  have hw := (w_pos p).le
  have hc : ∀ C, 0 ≤ central p v C ∧ central p v C ≤ w p :=
    fun _ => ⟨le_min hw (mul_nonneg (Nat.cast_nonneg _) p.eps_pos.le), min_le_left _ _⟩
  unfold origin
  split_ifs <;> first | exact hc _ | exact ⟨le_rfl, hw⟩ | exact ⟨hw, le_rfl⟩

theorem lost_range (hr : x.InRange (p.M n)) (hx : History n k x)
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    0 ≤ hx.lost.val j ∧ hx.lost.val j ≤ w p + p.P n := by
  have hlo := (hr j hj (by omega)).1.trans (hx.left_rank hj hjk)
  have hhi := (hx.right_rank hj hjk).trans (hr _ (by omega) (by omega)).2
  refine ⟨hlo, ?_⟩
  unfold Scale.M at hhi
  unfold w Scale.P
  linarith

theorem after_L (hx : History n k x) (hL : L p n k x < j) (hjk : j ≤ k) :
    w p ≤ hx.lost.val j := by
  by_contra! he
  have hc := (hx.lost.rank (show 1 ≤ j by omega) hjk).mpr (he.trans_le (p.cut_low 0))
  unfold L c at hL
  rw [hx.split] at hL
  omega

theorem before_L (hx : History n k x) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hL : j < L p n k x) (hd : d p n k x = n+1) : hx.lost.val j ≤ p.P n := by
  have hl := L_le p x
  have ht := low_rank p x (by omega) hd (show n-1 ≤ n by omega)
  have hr := hx.right_rank hj (by omega)
  have hstep : x.val (j+n) ≤ x.val (L p n k x + (n-1)) :=
    x.ordered (by omega) (by omega) (by omega)
  exact (hr.trans hstep).trans (ht.trans (p.cut_high (by omega : n-1 < n))).le

/-- Adding λ/2 to a centered observation and clipping to the domain gives
the public input for all three branches. -/
def upper (p : Scale) (u : Table n) : Table n where
  val i := min (p.M n) (u.val i + p.gap / 2)
  ordered hi hij hj := min_le_min le_rfl (add_le_add_right (u.ordered hi hij hj) _)

theorem valid_upper (hr : x.InRange (p.M n)) (hx : History n k x) (u : Table n)
    (hu : ∀ i, 1 ≤ i → i ≤ n → |u.val i - hx.kept.val i| ≤ p.gap / 2) :
    Valid p hx (upper p u) := by
  intro i hi hin
  have hM : hx.kept.val i ≤ p.M n := by
    by_contra! he
    have hc := (x.rank (by omega : 1 ≤ n+k) le_rfl).mpr
      ((hr (n+k) (by omega) le_rfl).2.trans_lt he)
    rw [hx.split] at hc
    have hl := hx.lost.below_le (hx.kept.val i)
    exact lt_irrefl _ ((hx.kept.rank hi hin).mp (by omega : i ≤ hx.kept.below (hx.kept.val i)))
  obtain ⟨hl, hh⟩ := abs_le.mp (hu i hi hin)
  exact ⟨le_min hM (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- A tie at the midpoint belongs to the right side of the gap. -/
theorem midpoint (p : Scale) (u : Table n) {i : ℕ} (hi : i < n) (r : ℕ) :
    (upper p u).val r < p.cut (i+1) ↔ u.val r < (p.cut i + p.cut (i+1)) / 2 := by
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : ((i+1 : ℕ) : ℝ) ≤ n) p.gap_pos.le
  have hcut : p.cut (i+1) < p.M n := add_lt_add_of_le_of_lt hmul p.t_lt_A
  change min _ _ < p.cut (i+1) ↔ _
  rw [min_lt_iff, or_iff_right (not_lt.mpr hcut.le), p.cut_step]
  constructor <;> intro h <;> linarith

private theorem count_le {u v : Table n} {a b : ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ n → u.val i < a → v.val i < b) : u.below a ≤ v.below b := by
  by_cases he : u.below a = 0
  · simp [he]
  have hm := u.below_le a
  have hp : 1 ≤ u.below a := by omega
  exact (v.rank hp hm).mpr (h _ hp hm ((u.rank hp hm).mp le_rfl))

/-- When d = i+1 is finite, exactly L+i old items are below either cut.
Combining those counts with the two one-sided survivor comparisons gives
the reader's threshold rule directly. -/
theorem finite_cut (hv : Valid p hx v) (hl : 1 ≤ L p n k x)
    {i : ℕ} (hd : d p n k x = i+1) (hi : i < n) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (j + v.below (p.cut (i+1)) < L p n k x + (i+1) → hx.lost.val j ≤ p.P n) ∧
    (L p n k x + (i+1) ≤ j + v.below (p.cut (i+1)) → w p ≤ hx.lost.val j) := by
  have hlo := before_drop p x (show i < d p n k x by omega)
  have hhi := at_drop p x (by omega)
  rw [hd] at hhi
  unfold c at hlo hhi
  rw [hx.split] at hlo hhi
  have hle := L_le p x
  have hsurv : hx.kept.below (p.cut i) ≤ v.below (p.cut (i+1)) := by
    apply count_le
    intro r hr hrn h
    rw [p.cut_step]
    exact (hv r hr hrn).2.trans_lt (add_lt_add_right h _)
  have hsurv' : v.below (p.cut (i+1)) ≤ hx.kept.below (p.cut (i+1)) :=
    count_le fun r hr hrn h => (hv r hr hrn).1.trans_lt h
  constructor
  · intro h
    have hc : j ≤ hx.lost.below (p.cut i) := by omega
    exact (((hx.lost.rank hj hjk).mp hc).trans (p.cut_high hi)).le
  · intro h
    have hc : ¬ j ≤ hx.lost.below (p.cut (i+1)) := by omega
    exact (p.cut_low (i+1)).trans (not_lt.mp (mt (hx.lost.rank hj hjk).mpr hc))

/-- Rank bounds in the sorted union, including arbitrary ties. -/
theorem union_max (hx : History n k x) (hj : 1 ≤ j) (hjk : j ≤ k)
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    x.val (j+i) ≤ max (hx.lost.val j) (hx.kept.val i) := by
  by_contra! he
  obtain ⟨hl, hk⟩ := max_lt_iff.mp he
  have h1 := (hx.lost.rank hj hjk).mpr hl
  have h2 := (hx.kept.rank hi hin).mpr hk
  have hc : j+i ≤ x.below (x.val (j+i)) := by rw [hx.split]; omega
  exact lt_irrefl _ ((x.rank (by omega) (by omega)).mp hc)

theorem union_min (hx : History n k x) (hj : 1 ≤ j) (hjk : j ≤ k)
    {i : ℕ} (hin : i < n) :
    min (hx.lost.val j) (hx.kept.val (i+1)) ≤ x.val (j+i) := by
  by_contra! he
  have hc := (x.rank (by omega : 1 ≤ j+i) (by omega)).mpr he
  rw [hx.split] at hc
  have hl := mt (hx.lost.rank hj hjk).mp
    (not_lt.mpr (min_le_left (hx.lost.val j) (hx.kept.val (i+1))))
  have hk := mt (hx.kept.rank (Nat.succ_pos i) hin).mp
    (not_lt.mpr (min_le_right (hx.lost.val j) (hx.kept.val (i+1))))
  omega

theorem T_mono (p : Scale) (i : ℕ) : Monotone (T p i) := by
  intro a b hab
  exact min_le_min le_rfl (Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hab _) p.eps_pos.le))

theorem T_zero {a : ℝ} (ha : a < w p) (i : ℕ) : T p (i+1) a = 0 := by
  have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) p.gap_pos.le
  have h : a - ((i+1 : ℕ) : ℝ) * p.gap ≤ 0 := by
    push_cast
    linarith [w_le_gap p]
  rw [T, Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg h p.eps_pos.le), Nat.min_zero]

theorem T_full {a : ℝ} (ha : p.P n < a) {i : ℕ} (hi : i < n) : T p i a = p.b := by
  have h := (p.cut_high hi).trans ha
  have hdiv : (p.b : ℝ) ≤ (a - i * p.gap) / p.eps := by
    rw [le_div_iff₀ p.eps_pos]
    unfold Scale.cut Scale.t at h
    linarith
  exact min_eq_left (Nat.le_floor hdiv)

/-- The low missing rank pays at most its own zeroth quantized value. -/
theorem low_sum (hv : Valid p hx v) (hj : 1 ≤ j) (hL : j = L p n k x)
    (hl : hx.lost.val j < w p) :
    stair p n k x ≤ observed p v + T p 0 (hx.lost.val j) := by
  have hjk := hL.le.trans (L_le p x)
  unfold stair observed
  rw [Finset.sum_range_succ']
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hmax := union_max hx hj hjk (Nat.succ_pos i) hin
    unfold term
    rw [← hL]
    apply (T_mono p (i+1) hmax).trans
    rw [(T_mono p (i+1)).map_max, T_zero hl, Nat.zero_max]
    exact T_mono p (i+1) (hv _ (Nat.succ_pos i) hin).1
  · unfold term
    rw [← hL, Nat.add_zero]
    exact T_mono p 0 (hx.left_rank hj hjk)

/-- The high missing rank contributes at least its own final quantized value. -/
theorem high_sum (hv : Valid p hx v) (hj : 1 ≤ j) (hL : j = L p n k x)
    (hh : p.P n < hx.lost.val j) :
    observed p v + T p n (hx.lost.val j) ≤ stair p n k x := by
  have hjk := hL.le.trans (L_le p x)
  unfold stair observed
  rw [Finset.sum_range_succ]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hmin := union_min hx hj hjk hin
    unfold term
    rw [← hL]
    apply le_trans _ (T_mono p i hmin)
    rw [(T_mono p i).map_min, T_full hh hin]
    exact le_min (min_le_left _ _) (T_step i (hv _ (Nat.succ_pos i) hin).2)
  · unfold term
    rw [← hL]
    exact T_mono p n (hx.right_rank hj hjk)

theorem central_interval (hr : x.InRange (p.M n)) (hv : Valid p hx v)
    (hj : 1 ≤ j) (hL : j = L p n k x) :
    central p v (stair p n k x) ≤ hx.lost.val j ∧
    hx.lost.val j ≤ central p v (stair p n k x) + p.P n := by
  obtain ⟨hlo, hhi⟩ := lost_range hr hx hj (hL.le.trans (L_le p x))
  let q := stair p n k x - observed p v
  change min (w p) ((q : ℝ) * p.eps) ≤ _ ∧ _ ≤ min (w p) ((q : ℝ) * p.eps) + _
  constructor
  · by_cases hl : hx.lost.val j < w p
    · have hq : q ≤ T p 0 (hx.lost.val j) := Nat.sub_le_iff_le_add'.mpr (low_sum hv hj hL hl)
      have hf := Nat.floor_le (div_nonneg hlo p.eps_pos.le)
      have hu : (q : ℝ) ≤ hx.lost.val j / p.eps := by
        simp only [T, Nat.cast_zero, zero_mul, sub_zero] at hq
        exact le_trans (Nat.cast_le.mpr (hq.trans (min_le_right _ _))) hf
      exact (min_le_right _ _).trans ((le_div_iff₀ p.eps_pos).mp hu)
    · exact (min_le_left _ _).trans (not_lt.mp hl)
  · by_cases hh : p.P n < hx.lost.val j
    · have hq : T p n (hx.lost.val j) ≤ q := by
        have := high_sum hv hj hL hh
        unfold q
        omega
      rw [← min_add_add_right]
      apply le_min hhi
      by_cases hb : p.b ≤ q
      · have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb : (p.b : ℝ) ≤ q) p.eps_pos.le
        unfold w at hhi
        have := p.w_le_t
        unfold Scale.t at this
        linarith
      · have hfloor : ⌊(hx.lost.val j - n * p.gap) / p.eps⌋₊ ≤ q := by
          unfold T at hq
          omega
        have hfrac := (Nat.lt_floor_add_one ((hx.lost.val j - n * p.gap) / p.eps)).trans_le
          (add_le_add_right (Nat.cast_le.mpr hfloor) 1)
        rw [div_lt_iff₀ p.eps_pos] at hfrac
        unfold Scale.P
        linarith
    · have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) p.eps_pos.le
      exact (not_lt.mp hh).trans (le_add_of_nonneg_left (le_min (w_pos p).le hpos))

/-- Every missing rank lies in the interval returned by the decoder. -/
theorem interval (hn : 1 ≤ n) (hr : x.InRange (p.M n)) (hv : Valid p hx v)
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    let z := decode p v (encode p n k x).val j
    z ≤ hx.lost.val j ∧ hx.lost.val j ≤ z + p.P n := by
  dsimp only
  rw [decode_eq]
  obtain ⟨hlo, hhi⟩ := lost_range hr hx hj hjk
  unfold origin
  by_cases hl : L p n k x = 0
  · rw [if_pos hl]
    exact ⟨after_L hx (by omega) hjk, hhi⟩
  rw [if_neg hl, position]
  by_cases hd : d p n k x ≤ n
  · rw [if_pos hd, if_pos hd]
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show d p n k x ≠ 0 by have := d_pos p x; omega)
    rw [hi]
    have hf := finite_cut hv (by omega) hi (by omega) hj hjk
    split
    · rename_i h
      rw [zero_add]
      exact ⟨hlo, hf.1 h⟩
    · rename_i h
      exact ⟨hf.2 (not_lt.mp h), hhi⟩
  · have hd' : d p n k x = n+1 := by have := d_le p x; omega
    rw [if_neg hd, if_neg (show ¬ n+1 + stair p n k x ≤ n by omega)]
    split
    · rename_i h
      rw [zero_add]
      exact ⟨hlo, before_L hx hn hj h hd'⟩
    split
    · rename_i h
      exact ⟨after_L hx h hjk, hhi⟩
    rw [Nat.add_sub_cancel_left]
    exact central_interval hr hv hj (by omega)

/-- For fixed code and observations, the successive interval starts are
nondecreasing. This also holds for codes not attained by the encoder. -/
theorem monotone (p : Scale) (v : Table n) (a : ℕ) : Monotone (decode p v a) := by
  intro i j hij
  have h0 := (origin_range p v (readL p n a) (readPosition p n a) j).1
  have hw := (origin_range p v (readL p n a) (readPosition p n a) i).2
  unfold decode origin
  unfold origin at h0 hw
  split_ifs at * <;> first | exact le_rfl | exact h0 | exact hw | omega

/-- Full readout on the centered new observations, with both range and
coverage guaranteed for the returned interval start. -/
theorem correct (hn : 1 ≤ n) (hr : x.InRange (p.M n)) (hx : History n k x) (u : Table n)
    (hu : ∀ i, 1 ≤ i → i ≤ n → |u.val i - hx.kept.val i| ≤ p.gap / 2)
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    let z := decode p (upper p u) (encode p n k x).val j
    (0 ≤ z ∧ z ≤ w p) ∧ (z ≤ hx.lost.val j ∧ hx.lost.val j ≤ z + p.P n) := by
  exact ⟨origin_range p _ _ _ _, interval hn hr (valid_upper hr hx u hu) hj hjk⟩
end Decoder

#print axioms Conflict.last_rank
#print axioms Conflict.stair_lt
#print axioms Encoder.encode
#print axioms Conflict.separates
#print axioms diameter

#print axioms Decoder.finite_cut
#print axioms Decoder.central_interval
#print axioms Decoder.monotone
#print axioms Decoder.correct

end FirstJump
