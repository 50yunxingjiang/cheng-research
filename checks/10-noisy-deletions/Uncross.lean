import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Matching observations without labels

Every occurrence uses a distinct index, including equal values. A permutation
matches indices, so sorting either table leaves multiplicities intact. The
index sets may be empty. Tolerances are closed and may differ between the
old and new sensors.

The last theorem fixes the two lists of old positions. It only removes
hidden permutations; it neither identifies the positions nor needs a proof
that they partition the old table. Such a partition can be imposed separately.
-/

namespace Uncross

variable {m n k : ℕ}

/-- The first i+1 indices cannot all map into the first i indices. -/
theorem prefix_crossing (π : Equiv.Perm (Fin m)) (i : Fin m) : ∃ j, j ≤ i ∧ i ≤ π j := by
  by_contra h
  have hs : (Finset.Iic i).map π.toEmbedding ⊂ Finset.Iic i := by
    have ht : ∀ j, j ≤ i → π j < i :=
      fun j hj => lt_of_not_ge (fun he => h ⟨j, hj, he⟩)
    constructor
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hr
      exact Finset.mem_Iic.mpr (ht j (Finset.mem_Iic.mp hj)).le
    · intro he
      obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp (he (Finset.mem_Iic.mpr le_rfl))
      exact (ht j (Finset.mem_Iic.mp hj)).ne heq
  have hc := Finset.card_lt_card hs
  rw [Finset.card_map] at hc
  exact lt_irrefl _ hc

variable {x y : Fin m → ℝ} {e : ℝ}

/-- Order statistics preserve every feasible uniform matching tolerance. -/
theorem sorted_match (hx : Monotone x) (hy : Monotone y) (π : Equiv.Perm (Fin m))
    (h : ∀ i, |x i - y (π i)| ≤ e) : ∀ i, |x i - y i| ≤ e := by
  intro i
  obtain ⟨j, hj, hπj⟩ := prefix_crossing π i
  obtain ⟨r, hr, hπr⟩ := prefix_crossing π.symm i
  have hu := (abs_le.mp (h (π.symm r))).2
  rw [π.apply_symm_apply] at hu
  exact abs_le.mpr ⟨by linarith [hx hj, hy hπj, (abs_le.mp (h j)).1],
    by linarith [hy hr, hx hπr]⟩

theorem matching_iff (hx : Monotone x) (hy : Monotone y) (e : ℝ) :
    (∃ π : Equiv.Perm (Fin m), ∀ i, |x i - y (π i)| ≤ e) ↔
    (∀ i, |x i - y i| ≤ e) := by
  constructor
  · rintro ⟨π, h⟩
    exact sorted_match hx hy π h
  · intro h
    exact ⟨Equiv.refl _, h⟩

/-- Three independent permutations compare old survivors to their true
values, old missing items to their true values, and new observations to
true survivors. In each case the identity matching is sufficient. -/
theorem three_matches_iff {o : Fin (n+k) → ℝ} {y s : Fin n → ℝ} {d : Fin k → ℝ}
    {keep : Fin n → Fin (n+k)} {lost : Fin k → Fin (n+k)}
    (ho : Monotone o) (hy : Monotone y) (hs : Monotone s) (hd : Monotone d)
    (hk : StrictMono keep) (hl : StrictMono lost) (η δ : ℝ) :
    (∃ (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)),
      (∀ i, |o (keep i) - s (π i)| ≤ η) ∧
      (∀ i, |o (lost i) - d (σ i)| ≤ η) ∧
      (∀ i, |y i - s (τ i)| ≤ δ)) ↔
    ((∀ i, |o (keep i) - s i| ≤ η) ∧
      (∀ i, |o (lost i) - d i| ≤ η) ∧
      (∀ i, |y i - s i| ≤ δ)) := by
  constructor
  · rintro ⟨π, σ, τ, h₁, h₂, h₃⟩
    exact ⟨sorted_match (ho.comp hk.monotone) hs π h₁,
      sorted_match (ho.comp hl.monotone) hd σ h₂, sorted_match hy hs τ h₃⟩
  · intro h
    exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, h⟩

#print axioms prefix_crossing
#print axioms sorted_match
#print axioms matching_iff
#print axioms three_matches_iff

end Uncross
