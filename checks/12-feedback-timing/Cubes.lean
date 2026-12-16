import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Simultaneous projections on the sign cube. All coordinates are in the
rotated frame. The vertex is left unscaled until the final estimate. -/
namespace Cubes

noncomputable section
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ

def vertex (x : Vec d) : Prop := ∀ i, x i = 1 ∨ x i = -1

def proj (v x : Vec d) : ℝ := ∑ j, v j * x j

private def flip (x : Vec d) (i : Fin d) : Vec d :=
  fun j => x j - if j = i then 2 * x i else 0

private theorem flip_vertex {x : Vec d} (hx : vertex x) (i : Fin d) :
    vertex (flip x i) := by
  intro j
  by_cases h : j = i
  · subst j
    rcases hx i with h | h <;> norm_num [flip, h]
  · simpa [flip, h] using hx j

private theorem proj_flip (v x : Vec d) (i : Fin d) :
    proj v (flip x i) = proj v x - 2 * v i * x i := by
  simp [proj, flip, mul_sub, Finset.sum_sub_distrib, mul_ite]
  ring

/-- The mixed difference on a square face extracts a single coefficient. -/
theorem mixed {v w : Vec d}
    (h : ∀ x, vertex x → proj v x * proj w x = 0)
    {i j : Fin d} (hij : i ≠ j) : v i * w j + v j * w i = 0 := by
  have h0 : vertex (1 : Vec d) := fun _ => Or.inl rfl
  have hi := h _ (flip_vertex h0 i)
  have hj := h _ (flip_vertex h0 j)
  have hij' := h _ (flip_vertex (flip_vertex h0 i) j)
  simp only [proj_flip, flip, if_neg (Ne.symm hij), sub_zero, Pi.one_apply,
    mul_one] at hi hj hij'
  linear_combination (hij' - hi - hj + h _ h0) / 4

private theorem proportional {v w : Vec d} (i j : Fin d)
    (h : ∀ x, vertex x → proj v x * proj w x = 0) :
    v i * w j = (if j = i then v i else -v j) * w i := by
  by_cases hji : j = i
  · simp [hji]
  · rw [if_neg hji, neg_mul]
    exact eq_neg_of_add_eq_zero_left (mixed h (Ne.symm hji))

/-- A nonzero two-by-two minor expresses independence of the two test vectors. -/
theorem simultaneous {v w₁ w₂ : Vec d} (hv : v ≠ 0)
    (hw : ∃ j k, w₁ j * w₂ k ≠ w₂ j * w₁ k) :
    ∃ x, vertex x ∧ proj v x ≠ 0 ∧ (proj w₁ x ≠ 0 ∨ proj w₂ x ≠ 0) := by
  by_contra h
  have vanish (x : Vec d) (hx : vertex x) :
      proj v x * proj w₁ x = 0 ∧ proj v x * proj w₂ x = 0 := by
    by_cases hz : proj v x = 0
    · simp [hz]
    · have hn : ¬ (proj w₁ x ≠ 0 ∨ proj w₂ x ≠ 0) := fun ht => h ⟨x, hx, hz, ht⟩
      rw [not_or, not_not, not_not] at hn
      simp [hn.1, hn.2]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  have h₁ j := proportional (v := v) (w := w₁) i j (fun x hx => (vanish x hx).1)
  have h₂ j := proportional (v := v) (w := w₂) i j (fun x hx => (vanish x hx).2)
  obtain ⟨j, k, hjk⟩ := hw
  apply hjk
  apply mul_left_cancel₀ (mul_ne_zero hi hi)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (v i) (v i) (w₂ j), h₁ j, h₂ k, h₂ j, h₁ k]
  ring

#print axioms mixed
#print axioms simultaneous

private theorem unit_bound {v : Vec d} (hv : proj v v = 1) (i : Fin d) : |v i| ≤ 1 := by
  have h : v i * v i ≤ proj v v :=
    Finset.single_le_sum (f := fun j => v j * v j)
      (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  rw [hv] at h
  nlinarith [sq_abs (v i)]

/-- Align each sign with its coordinate. The unscaled projection is at least one. -/
theorem aligned {v : Vec d} (hv : proj v v = 1) :
    ∃ x, vertex x ∧ 1 ≤ proj v x := by
  let x : Vec d := fun i => if 0 ≤ v i then 1 else -1
  refine ⟨x, ?_, ?_⟩
  · intro i
    dsimp [x]
    split <;> simp
  · calc
      1 = proj v v := hv.symm
      _ ≤ proj v x := by
        apply Finset.sum_le_sum
        intro i _
        have hh := mul_le_mul_of_nonneg_left (unit_bound hv i) (abs_nonneg (v i))
        rw [abs_mul_abs_self, mul_one] at hh
        dsimp [x]
        split
        · next h => simpa [abs_of_nonneg h] using hh
        · next h => simpa [abs_of_neg (lt_of_not_ge h)] using hh

theorem single_normalized (hd : 0 < d) {v : Vec d} (hv : proj v v = 1) :
    ∃ x, vertex x ∧ 1 / Real.sqrt d ≤ |proj v x| / Real.sqrt d := by
  obtain ⟨x, hx, hvx⟩ := aligned hv
  exact ⟨x, hx, div_le_div_of_nonneg_right (hvx.trans (le_abs_self _))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).le⟩

#print axioms aligned
#print axioms single_normalized

private theorem unit_ne_zero {v : Vec d} (hv : proj v v = 1) : v ≠ 0 := by
  intro h
  simp [h, proj] at hv

private theorem orthogonal_minor {a b : Vec d} (ha : proj a a = 1)
    (hb : proj b b = 1) (hab : proj a b = 0) :
    ∃ j k, a j * b k ≠ b j * a k := by
  by_contra! h
  apply unit_ne_zero hb
  funext k
  have he : proj a a * b k = proj a b * a k := by
    unfold proj
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, h j k, mul_assoc]
  simpa [ha, hab] using he

private theorem continuous_proj {X : Type} [TopologicalSpace X] {u v : X → Vec d}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun p => proj (u p) (v p)) := by
  unfold proj
  apply continuous_finset_sum
  intro j _
  exact ((continuous_apply j).comp hu).mul ((continuous_apply j).comp hv)

private abbrev Triple (d : ℕ) := Vec d × Vec d × Vec d

private def frames (d : ℕ) : Set (Triple d) :=
  {p | proj p.1 p.1 = 1 ∧ proj p.2.1 p.2.1 = 1 ∧
    proj p.2.2 p.2.2 = 1 ∧ proj p.2.1 p.2.2 = 0}

private theorem compact_frames (d : ℕ) : IsCompact (frames d) := by
  have hu : Continuous (fun p : Triple d => p.1) := continuous_fst
  have ha : Continuous (fun p : Triple d => p.2.1) := continuous_snd.fst
  have hb : Continuous (fun p : Triple d => p.2.2) := continuous_snd.snd
  have hc : IsClosed (frames d) :=
    (isClosed_eq (continuous_proj hu hu) continuous_const).inter
      ((isClosed_eq (continuous_proj ha ha) continuous_const).inter
        ((isClosed_eq (continuous_proj hb hb) continuous_const).inter
          (isClosed_eq (continuous_proj ha hb) continuous_const)))
  have box : IsCompact (Set.Icc (-1 : Vec d) 1) := isCompact_Icc
  have sub (u : Vec d) (h : proj u u = 1) : u ∈ Set.Icc (-1 : Vec d) 1 :=
    ⟨fun j => (abs_le.mp (unit_bound h j)).1, fun j => (abs_le.mp (unit_bound h j)).2⟩
  exact (box.prod (box.prod box)).of_isClosed_subset hc
    (fun p hp => ⟨sub _ hp.1, sub _ hp.2.1, sub _ hp.2.2.1⟩)

private def score (x : Vec d) (p : Triple d) : ℝ :=
  min |proj p.1 x| (max |proj p.2.1 x| |proj p.2.2 x|)

private theorem continuous_score (x : Vec d) : Continuous (score x) := by
  have hx : Continuous (fun _ : Triple d => x) := continuous_const
  exact (continuous_proj continuous_fst hx).abs.min
    ((continuous_proj continuous_snd.fst hx).abs.max (continuous_proj continuous_snd.snd hx).abs)

/-- Strict positive thresholds give an open cover directed by decreasing the threshold. -/
private theorem uniform_score (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ frames d, ∃ x, vertex x ∧ c < score x p := by
  let T := {c : ℝ // 0 < c}
  let U : T → Set (Triple d) := fun c => {p | ∃ x, vertex x ∧ c.val < score x p}
  have ho (c : T) : IsOpen (U c) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro p ⟨x, hx, hs⟩
    exact ⟨{q | c.val < score x q}, fun _ h => ⟨x, hx, h⟩,
      isOpen_lt continuous_const (continuous_score x), hs⟩
  have cover : frames d ⊆ ⋃ c, U c := by
    rintro p ⟨hv, ha, hb, hab⟩
    obtain ⟨x, hx, h, h'⟩ := simultaneous (unit_ne_zero hv) (orthogonal_minor ha hb hab)
    have hs : 0 < score x p := lt_min (abs_pos.mpr h)
      (h'.elim (fun h₁ => lt_max_of_lt_left (abs_pos.mpr h₁))
        (fun h₂ => lt_max_of_lt_right (abs_pos.mpr h₂)))
    exact Set.mem_iUnion.mpr ⟨⟨score x p / 2, half_pos hs⟩, x, hx, half_lt_self hs⟩
  have dir : Directed (· ⊆ ·) U := by
    intro a b
    refine ⟨⟨min a.val b.val, lt_min a.property b.property⟩, ?_, ?_⟩
    · rintro p ⟨x, hx, hs⟩
      exact ⟨x, hx, lt_of_le_of_lt (min_le_left _ _) hs⟩
    · rintro p ⟨x, hx, hs⟩
      exact ⟨x, hx, lt_of_le_of_lt (min_le_right _ _) hs⟩
  letI : Nonempty T := ⟨⟨1, one_pos⟩⟩
  obtain ⟨c, hc⟩ := (compact_frames d).elim_directed_cover U ho cover dir
  exact ⟨c.val, c.property, fun _ hp => hc hp⟩

/-- The same positive bound works for all unit directions and all orthonormal
pairs in the fixed dimension. The direction need not be orthogonal to the pair. -/
theorem uniform_normalized (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ v a b : Vec d,
      proj v v = 1 → proj a a = 1 → proj b b = 1 → proj a b = 0 →
      ∃ x, vertex x ∧ c ≤ |proj v x| / Real.sqrt d ∧
        (c ≤ |proj a x| / Real.sqrt d ∨ c ≤ |proj b x| / Real.sqrt d) := by
  obtain ⟨r, hr, h⟩ := uniform_score d
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  refine ⟨r / Real.sqrt d, div_pos hr hs, ?_⟩
  intro v a b hv ha hb hab
  obtain ⟨x, hx, hscore⟩ := h (v, a, b) ⟨hv, ha, hb, hab⟩
  have hmin := lt_min_iff.mp hscore
  refine ⟨x, hx, div_le_div_of_nonneg_right hmin.1.le hs.le, ?_⟩
  exact (lt_max_iff.mp hmin.2).imp
    (fun h₁ => div_le_div_of_nonneg_right h₁.le hs.le)
    (fun h₂ => div_le_div_of_nonneg_right h₂.le hs.le)

#print axioms uniform_normalized

end
end Cubes
