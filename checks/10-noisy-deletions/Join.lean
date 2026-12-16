import Ladder
import Cut
import Mathlib.Data.Fintype.EquivFin

/-!
# Exact message count in the sorted, normalized model

A message depends only on the original sorted array. A deletion plan partitions
its positions into two increasing lists. For any pair of such plans on arrays
with the same message and coordinatewise survivor distances at most L, every
missing rank must have distance at most P = nL + ε. Repeated entries retain
their multiplicities. The parameter assumptions are n,k ≥ 1 and 0 < ε < A ≤ L.

We translate each concrete position partition into the threshold counts used
by the upper bound in Cut.lean. The lower bound from Ladder.lean then applies
to exactly the same coding problem. No claim about a physical observation
model or a decoder for that model is needed here.
-/

noncomputable section
namespace FirstJump.Join

open Ladder

variable {m n k : ℕ} {x : Fin m → ℝ}

/-- Use one-based ranks in Table. The values outside 1..m are immaterial. -/
def table (hx : Monotone x) : Table m where
  val j := if h : j - 1 < m then x ⟨j - 1, h⟩ else 0
  ordered := by
    intro i j hi hij hj
    rw [dif_pos (by omega), dif_pos (by omega)]
    apply hx
    exact Nat.sub_le_sub_right hij 1

theorem table_at (hx : Monotone x) (i : Fin m) :
    (table hx).val (i.val + 1) = x i := by
  simp [table, i.isLt]

theorem table_range (hx : Monotone x) {M : ℝ} (hr : ∀ i, 0 ≤ x i ∧ x i ≤ M) :
    (table hx).InRange M := by
  intro i hi him
  let j : Fin m := ⟨i - 1, by omega⟩
  have hj : i = j.val + 1 := (Nat.sub_add_cancel hi).symm
  rw [hj, table_at]
  exact hr j

/-- Count positions, even if several entries have the same value. -/
def positions (w : Fin m → ℝ) (a : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i => w i < a

theorem mem_positions {a : ℝ} {i : Fin m} : i ∈ positions x a ↔ x i < a := by
  simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and]

theorem below_eq (hx : Monotone x) (a : ℝ) :
    (table hx).below a = (positions x a).card := by
  symm
  unfold Table.below
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      by rw [table_at]; exact mem_positions.mp hi⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    obtain ⟨hj, hv⟩ := Finset.mem_filter.mp hj
    let i : Fin m := ⟨j, Finset.mem_range.mp hj⟩
    refine ⟨i, mem_positions.mpr ?_, rfl⟩
    rw [← table_at hx i]
    exact hv

/-- A partition of positions gives the threshold identity for every a. -/
theorem partition_count (w : Fin (n + k) → ℝ) (d : Plan n k) (a : ℝ) :
    (positions w a).card =
      (positions (w ∘ d.lost) a).card + (positions (w ∘ d.keep) a).card := by
  let f : Fin k ↪ Fin (n + k) := ⟨d.lost, d.lost_inc.injective⟩
  let g : Fin n ↪ Fin (n + k) := ⟨d.keep, d.keep_inc.injective⟩
  let s := (positions (w ∘ d.lost) a).map f
  let t := (positions (w ∘ d.keep) a).map g
  have hs : positions w a = s ∪ t := by
    ext u
    simp only [s, t, Finset.mem_union, Finset.mem_map, mem_positions, Function.comp_apply]
    constructor
    · intro hu
      rcases d.covers u with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inr ⟨i, hu, rfl⟩
      · exact Or.inl ⟨j, hu, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact hj
      · exact hi
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hu
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
    exact d.disjoint i j (hi.trans hj.symm)
  rw [hs, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]

variable {w : Fin (n + k) → ℝ}

/-- A concrete plan induces a valid sorted history. -/
def history (hw : Monotone w) (d : Plan n k) : History n k (table hw) where
  lost := table (hw.comp d.lost_inc.monotone)
  kept := table (hw.comp d.keep_inc.monotone)
  split a := by
    rw [below_eq, below_eq, below_eq]
    exact partition_count w d a

theorem kept_at (hw : Monotone w) (d : Plan n k) (i : Fin n) :
    (history hw d).kept.val (i.val + 1) = w (d.keep i) :=
  table_at (hw.comp d.keep_inc.monotone) i

theorem lost_at (hw : Monotone w) (d : Plan n k) (j : Fin k) :
    (history hw d).lost.val (j.val + 1) = w (d.lost j) :=
  table_at (hw.comp d.lost_inc.monotone) j

variable (p : Params)

/-- Parameters used by the upper bound. Its hypothesis A ≤ L+ε follows from A ≤ L. -/
def scale : Scale where
  eps := p.ε
  gap := p.L
  A := p.A
  eps_pos := p.hε
  eps_lt := p.hA
  A_le := p.hL.trans (le_add_of_nonneg_right p.hε.le)

abbrev Input := Fin (p.n + p.k) → ℝ
def budget : ℕ := 1 + p.k * (p.n + 1) * p.b

/-- One code, valid for every pair of allowed old inputs and every pair of
deletion plans. In particular this includes two plans on the very same input. -/
def Valid {C : Type*} (code : Input p → C) : Prop :=
  ∀ x y, Monotone x → Monotone y →
    (∀ i, 0 ≤ x i ∧ x i ≤ p.M) → (∀ i, 0 ≤ y i ∧ y i ≤ p.M) →
    code x = code y → ∀ a b : Plan p.n p.k,
      (∀ i, |x (a.keep i) - y (b.keep i)| ≤ p.L) →
      ∀ j, |x (a.lost j) - y (b.lost j)| ≤ p.P

/-- Extend the encoder arbitrarily by zero outside the sorted domain. -/
def encode (x : Input p) : Fin (budget p) := by
  classical
  exact if hx : Monotone x then Encoder.encode (scale p) p.n p.k (table hx)
    else ⟨0, by unfold budget; omega⟩

theorem encode_sorted {x : Input p} (hx : Monotone x) :
    encode p x = Encoder.encode (scale p) p.n p.k (table hx) := by
  unfold encode
  rw [dif_pos hx]

theorem encode_valid : Valid p (encode p) := by
  intro x y hx hy hrx hry he a b hs j
  rw [encode_sorted p hx, encode_sorted p hy] at he
  have hm : ∀ i, 1 ≤ i → i ≤ p.n →
      |(history hx a).kept.val i - (history hy b).kept.val i| ≤ (scale p).gap := by
    intro i hi hin
    let r : Fin p.n := ⟨i - 1, by omega⟩
    have hi' : i = r.val + 1 := (Nat.sub_add_cancel hi).symm
    rw [hi', kept_at, kept_at]
    exact hs r
  have hd := FirstJump.diameter (p := scale p) (hx := history hx a) (hy := history hy b)
    p.hn (table_range hx hrx) (table_range hy hry) he hm (Nat.succ_pos j.val) j.isLt
  rw [lost_at, lost_at] at hd
  exact hd

/-- A valid code must separate the clashes in the staircase construction. -/
theorem necessary {C : Type*} [Fintype C] {code : Input p → C} (hv : Valid p code) :
    budget p ≤ Fintype.card C := by
  apply p.lower_bound code
  intro x y _ hx hy hrx hry hc he
  obtain ⟨a, b, hs, j, hj⟩ := hc
  exact hj.not_ge (hv x y hx hy hrx hry he a b hs j)

/-- q is an available alphabet size if a single q-symbol encoder is valid. -/
def Feasible (q : ℕ) : Prop := ∃ code : Input p → Fin q, Valid p code

/-- The normalized coding problem has a minimum. The same validity predicate
is used in both directions, with no assumption on how codes are computed. -/
theorem optimal : IsLeast {q : ℕ | Feasible p q} (1 + p.k * (p.n + 1) * p.b) := by
  refine ⟨⟨encode p, encode_valid p⟩, ?_⟩
  intro q hq
  obtain ⟨code, hv⟩ := hq
  simpa only [Fintype.card_fin] using necessary p hv

/-- Every optimal encoder uses its entire alphabet already on the staircase
family. Each symbol occurs on exactly one member of that family. -/
theorem staircase_bijective {code : Input p → Fin (budget p)} (hv : Valid p code) :
    Function.Bijective (fun i => code (p.row i)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [p.count, Fintype.card_fin]; rfl⟩
  intro i j he
  by_contra hne
  obtain ⟨a, b, hs, u, hu⟩ := p.pairwise_clash hne
  exact hu.not_ge (hv _ _ (p.row_mono i) (p.row_mono j) (p.row_bounds i) (p.row_bounds j)
    he a b hs u)

#print axioms staircase_bijective
#print axioms partition_count
#print axioms history
#print axioms encode_valid
#print axioms necessary
#print axioms optimal

end FirstJump.Join
end
