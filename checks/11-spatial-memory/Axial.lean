import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An axial obstruction for recovering one of two points

Work in the normalized two-point model. A reader gets a message and a
new observation y. For each old endpoint within distance one of y, the single
answer must be within 1+e of the opposite endpoint. All distances are squared
below. We use this requirement only at the two centers of a same-message pair.

The argument only uses a real vector space with a symmetric bilinear form
nonnegative on squares. In particular it applies to every real inner product
space. A concrete finite-coordinate dot product and grid are given below.
-/

noncomputable section
namespace Axial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A minimal interface for the inner product. Definiteness is unnecessary. -/
structure Form (V : Type*) [AddCommGroup V] [Module ℝ V] where
  dot : V → V → ℝ
  symm : ∀ x y, dot x y = dot y x
  add : ∀ x y z, dot (x + y) z = dot x z + dot y z
  smul : ∀ (r : ℝ) x y, dot (r • x) y = r * dot x y
  nn : ∀ x, 0 ≤ dot x x

def center (a : V) (t z : ℝ) (u : V) : V := z • a - t • u

namespace Form

variable (D : Form V)

def sq (x : V) : ℝ := D.dot x x

theorem nonneg (x : V) : 0 ≤ D.sq x := D.nn x

theorem sub (x y z : V) : D.dot (x - y) z = D.dot x z - D.dot y z := by
  apply eq_sub_of_add_eq
  rw [← D.add, sub_add_cancel]

theorem sq_add (x y : V) : D.sq (x + y) = D.sq x + D.sq y + 2 * D.dot x y := by
  unfold sq
  rw [D.add, D.symm x (x + y), D.symm y (x + y), D.add, D.add, D.symm y x]
  ring

theorem sq_sub (x y : V) : D.sq (x - y) = D.sq x + D.sq y - 2 * D.dot x y := by
  unfold sq
  rw [D.sub, D.symm x (x - y), D.symm y (x - y), D.sub, D.sub, D.symm y x]
  ring

theorem sq_smul (r : ℝ) (x : V) : D.sq (r • x) = r ^ 2 * D.sq x := by
  unfold sq
  rw [D.smul, D.symm x, D.smul]
  ring

theorem sq_flip (x y : V) : D.sq (x - y) = D.sq (y - x) := by
  rw [D.sq_sub, D.sq_sub, D.symm x y, add_comm]

theorem sq_zero : D.sq 0 = 0 := by
  have h := D.sq_smul 0 (0 : V)
  simpa using h

theorem sq_neg (x : V) : D.sq (-x) = D.sq x := by
  simpa using D.sq_smul (-1) x

theorem sq_sub_le (x y : V) : D.sq (x - y) ≤ 2 * D.sq x + 2 * D.sq y := by
  have h := D.nonneg (x + y)
  rw [D.sq_add] at h
  rw [D.sq_sub]
  linarith

/-- Complete a square directly, without division by a distance or its root. -/
theorem cross_term (t : ℝ) (v w : V) :
    t * D.dot v w ≤ 2 * D.sq v + t ^ 2 / 8 * D.sq w := by
  have h := D.nonneg (v - (t / 4) • w)
  rw [D.sq_sub, D.sq_smul, D.symm v, D.smul, D.symm w v] at h
  linarith only [h]

/-- Both implications constrain the *same* answer r to query y. -/
def Covers (e : ℝ) (c u y r : V) : Prop :=
  (D.sq (y - (c + u)) ≤ 1 → D.sq (r - (c - u)) ≤ (1 + e) ^ 2) ∧
  (D.sq (y - (c - u)) ≤ 1 → D.sq (r - (c + u)) ≤ (1 + e) ^ 2)

/-- Common answers at just the two center queries. -/
def TwoQueries (e : ℝ) (c u c' u' : V) : Prop :=
  (∃ r, D.Covers e c u c r ∧ D.Covers e c' u' c r) ∧
  (∃ r, D.Covers e c' u' c' r ∧ D.Covers e c u c' r)

variable {c c' u u' a r : V} {e t z z' : ℝ}

/-- The central query can hide either endpoint. -/
theorem at_center (he : 0 < e) (he' : e ≤ 1) (hu : D.sq u = 1)
    (h : D.Covers e c u c r) :
    D.sq (r - c) ≤ 3 * e ∧ -(3 * e / 2) ≤ D.dot (r - c) u := by
  have hp := h.1 (by rw [show c - (c + u) = -u by module, D.sq_neg, hu])
  have hm := h.2 (by rw [show c - (c - u) = u by module, hu])
  rw [show r - (c - u) = r - c + u by module, D.sq_add, hu] at hp
  rw [show r - (c + u) = r - c - u by module, D.sq_sub, hu] at hm
  have he2 := mul_le_mul_of_nonneg_left he' he.le
  constructor <;> linarith only [hp, hm, he2, D.nonneg (r - c)]

/-- For the query c use the other table if its positive endpoint may survive.
If it cannot survive, its distance already supplies the projection bound. -/
theorem projection (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t)
    (hu : D.sq u = 1) (hu' : D.sq u' = 1)
    (h : D.Covers e c u c r) (h' : D.Covers e c' u' c r) :
    t * D.dot (c - c') u' ≤ t * (D.sq (c - c') / 2) + 3 * t * e + 6 * e +
      t ^ 2 / 8 * D.sq (u - u') := by
  have hnn : 0 ≤ t * D.sq (c - c') := mul_nonneg ht.le (D.nonneg _)
  by_cases hs : D.sq (c - (c' + u')) ≤ 1
  · obtain ⟨hv, hvu⟩ := D.at_center he he' hu h
    have hfar := h'.1 hs
    rw [show r - (c' - u') = (r - c) + (c - c') + u' by module,
      D.sq_add, D.add, hu'] at hfar
    have hd : D.dot (c - c') u' ≤ 3 * e + D.dot (r - c) (u - u') := by
      rw [D.symm (r - c), D.sub u u', D.symm u, D.symm u']
      linarith only [hfar, hvu, D.nonneg ((r - c) + (c - c')),
        mul_le_mul_of_nonneg_left he' he.le]
    linarith only [mul_le_mul_of_nonneg_left hd ht.le, D.cross_term t (r - c) (u - u'),
      hv, hnn]
  · rw [show c - (c' + u') = c - c' - u' by module, D.sq_sub, hu'] at hs
    have hd : D.dot (c - c') u' ≤ D.sq (c - c') / 2 := by linarith only [hs]
    linarith only [mul_le_mul_of_nonneg_left hd ht.le, he, mul_pos ht he,
      mul_nonneg (sq_nonneg t) (D.nonneg (u - u'))]

/-- Membership in the axial family. -/
def Admissible (a : V) (t z : ℝ) (u : V) : Prop :=
  0 ≤ z ∧ z ≤ t / 2 ∧ D.sq u = 1 ∧ 1 / 2 ≤ D.dot a u

/-- Collect the scalar bounds after choosing the orientation with z ≥ z'. -/
private theorem collect {h q b f : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hh : 0 ≤ h) (hh' : h ≤ t / 2) (hq : 0 ≤ q)
    (hb : h / 2 + t * q / 2 ≤ b) (hf : f / 2 ≤ h ^ 2 + t ^ 2 * q)
    (hp : t * b ≤ t * (f / 2) + 3 * t * e + 6 * e + t ^ 2 / 8 * q) :
    3 * t * h + t ^ 2 * q ≤ (24 * t + 48) * e := by
  have hh2 := mul_le_mul_of_nonneg_left (show h ≤ 1 / 8 by linarith only [ht', hh']) hh
  have ht2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' ht.le) hq
  have haux : 3 / 8 * h + t / 4 * q ≤ b - f / 2 := by
    linarith only [hh2, ht2, hb, hf]
  linarith only [mul_le_mul_of_nonneg_left haux ht.le, hp]

theorem oriented (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (ha : D.sq a = 1) (hx : D.Admissible a t z u) (hy : D.Admissible a t z' u')
    (hzz : z' ≤ z)
    (h : ∃ r, D.Covers e (center a t z u) u (center a t z u) r ∧
      D.Covers e (center a t z' u') u' (center a t z u) r) :
    3 * t * (z - z') + t ^ 2 * D.sq (u - u') ≤ (24 * t + 48) * e := by
  obtain ⟨_, hzx, hu, _⟩ := hx
  obtain ⟨hzy, _, hu', hcap⟩ := hy
  obtain ⟨r, hr, hr'⟩ := h
  have hp := D.projection he he' ht hu hu' hr hr'
  rw [show center a t z u - center a t z' u' =
    (z - z') • a - t • (u - u') by unfold center; module] at hp
  refine collect ht ht' (sub_nonneg.mpr hzz) (by linarith only [hzx, hzy])
    (D.nonneg _) ?_ ?_ hp
  · rw [D.sub _ (t • (u - u')), D.smul, D.smul, D.sub u u', D.sq_sub, hu, hu']
    change _ ≤ _ - t * (D.dot u u' - D.sq u')
    rw [hu']
    linarith only [mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hzz)]
  · have hs := D.sq_sub_le ((z - z') • a) (t • (u - u'))
    rw [D.sq_smul, D.sq_smul, ha] at hs
    linarith only [hs]

/-- Joint restriction for arbitrary t in the range of the construction. -/
theorem axial_bound (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (ha : D.sq a = 1) (hx : D.Admissible a t z u) (hy : D.Admissible a t z' u')
    (h : D.TwoQueries e (center a t z u) u (center a t z' u') u') :
    3 * t * |z - z'| + t ^ 2 * D.sq (u - u') ≤ (24 * t + 48) * e := by
  rcases le_total z' z with hzz | hzz
  · rw [abs_of_nonneg (sub_nonneg.mpr hzz)]
    exact D.oriented he he' ht ht' ha hx hy hzz h.1
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hzz), D.sq_flip]
    exact D.oriented he he' ht ht' ha hy hx hzz h.2

/-- At t = 1/4 the two estimates follow from a single stronger inequality. -/
theorem quarter (he : 0 < e) (he' : e ≤ 1)
    (ha : D.sq a = 1) (hx : D.Admissible a (1 / 4) z u) (hy : D.Admissible a (1 / 4) z' u')
    (h : D.TwoQueries e (center a (1 / 4) z u) u (center a (1 / 4) z' u') u') :
    12 * |z - z'| + D.sq (u - u') ≤ 864 * e ∧
    |z - z'| ≤ 72 * e ∧ D.sq (u - u') ≤ 864 * e := by
  have hmain := D.axial_bound he he' (by norm_num) le_rfl ha hx hy h
  have hq := D.nonneg (u - u')
  have hz := abs_nonneg (z - z')
  constructor
  · linarith only [hmain]
  constructor <;> linarith only [hmain, hq, hz]

variable {C : Type*} {send : V → V → C} {read : C → V → V}

/-- The input to the encoder is a pair of old endpoints. No assumption that
the encoder is symmetric is needed, even if the intended data are unordered. -/
def Correct (a : V) (t e : ℝ) (send : V → V → C) (read : C → V → V) : Prop :=
  ∀ z u, D.Admissible a t z u → ∀ y,
    let c := center a t z u
    D.Covers e c u y (read (send (c - u) (c + u)) y)

theorem same_message (hc : D.Correct a t e send read)
    (hx : D.Admissible a t z u) (hy : D.Admissible a t z' u')
    (heq : send (center a t z u - u) (center a t z u + u) =
      send (center a t z' u' - u') (center a t z' u' + u')) :
    D.TwoQueries e (center a t z u) u (center a t z' u') u' := by
  have hall : ∀ y, ∃ r, D.Covers e (center a t z u) u y r ∧
      D.Covers e (center a t z' u') u' y r := by
    intro y
    refine ⟨_, hc z u hx y, ?_⟩
    rw [heq]
    exact hc z' u' hy y
  obtain ⟨r, h₁, h₂⟩ := hall (center a t z' u')
  exact ⟨hall _, r, h₂, h₁⟩

/-- Any sufficiently separated product grid is sent injectively. -/
theorem grid_injective {I J : Type*} {Z : I → ℝ} {U : J → V}
    (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (ha : D.sq a = 1) (hc : D.Correct a t e send read)
    (hg : ∀ i j, D.Admissible a t (Z i) (U j))
    (hz : ∀ i i', i ≠ i' → (24 * t + 48) * e < 3 * t * |Z i - Z i'|)
    (hu : ∀ j j', j ≠ j' → (24 * t + 48) * e < t ^ 2 * D.sq (U j - U j')) :
    Function.Injective (fun p : I × J =>
      let c := center a t (Z p.1) (U p.2)
      send (c - U p.2) (c + U p.2)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ heq
  have h := D.axial_bound he he' ht ht' ha (hg i j) (hg i' j')
    (D.same_message hc (hg i j) (hg i' j') heq)
  apply Prod.ext
  · change i = i'
    by_contra hne
    exact (hz _ _ hne).not_ge ((le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg t) (D.nonneg _))).trans h)
  · change j = j'
    by_contra hne
    exact (hu _ _ hne).not_ge ((le_add_of_nonneg_left
      (mul_nonneg (by positivity) (abs_nonneg _))).trans h)

end Form

/-! ## A concrete grid on the unit sphere -/

namespace Grid

variable {ι : Type*} [Fintype ι]

/-- Ordinary Euclidean dot product in finite coordinates. -/
def euclidean (ι : Type*) [Fintype ι] : Form (ι → ℝ) where
  dot x y := ∑ i, x i * y i
  symm x y := by simp only [mul_comm]
  add x y z := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul r x y := by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  nn x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The axial coordinate is none, and the transverse coordinates are some i. -/
def axis (ι : Type*) : Option ι → ℝ
  | none => 1
  | some _ => 0

def lift (w : ι → ℝ) : Option ι → ℝ
  | none => Real.sqrt (1 - (euclidean ι).sq w)
  | some i => w i

theorem axis_unit : (euclidean (Option ι)).sq (axis ι) = 1 := by
  change (∑ i, axis ι i * axis ι i) = 1
  rw [Fintype.sum_option]
  simp [axis]

theorem lift_cap {w : ι → ℝ} (hw : (euclidean ι).sq w ≤ 3 / 4) :
    (euclidean (Option ι)).sq (lift w) = 1 ∧
    1 / 2 ≤ (euclidean (Option ι)).dot (axis ι) (lift w) := by
  have hr := Real.sq_sqrt (show 0 ≤ 1 - (euclidean ι).sq w by linarith)
  constructor
  · change (∑ i, lift w i * lift w i) = 1
    rw [Fintype.sum_option]
    change Real.sqrt (1 - (euclidean ι).sq w) * Real.sqrt (1 - (euclidean ι).sq w) +
      (euclidean ι).sq w = 1
    rw [← pow_two, hr]
    ring
  · change 1 / 2 ≤ ∑ i, axis ι i * lift w i
    rw [Fintype.sum_option]
    simp only [axis, lift, zero_mul, one_mul, Finset.sum_const_zero, add_zero]
    have hp := Real.sqrt_nonneg (1 - (euclidean ι).sq w)
    nlinarith only [hw, hr, hp]

/-- Lifting preserves every transverse coordinate difference as a lower bound. -/
theorem coordinate_le (w w' : ι → ℝ) (i : ι) :
    (w i - w' i) ^ 2 ≤ (euclidean (Option ι)).sq (lift w - lift w') := by
  let d := lift w - lift w'
  rw [pow_two]
  exact Finset.single_le_sum (f := fun j => d j * d j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ (some i))

variable {m l : ℕ} {dz dr e t : ℝ}

def level (dz : ℝ) (i : Fin m) : ℝ := i.val * dz

def transverse (dr : ℝ) (j : ι → Fin l) : ι → ℝ := fun i => level dr (j i)

theorem level_range (hd : 0 < dz) (i : Fin m) :
    0 ≤ level dz i ∧ level dz i ≤ ((m - 1 : ℕ) : ℝ) * dz :=
  ⟨mul_nonneg (Nat.cast_nonneg _) hd.le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i.val ≤ m - 1)) hd.le⟩

theorem spacing (hd : 0 < dz) (i j : Fin m) (hne : i ≠ j) :
    dz ≤ |level dz i - level dz j| := by
  have hstep : ∀ i j : Fin m, i < j → dz ≤ level dz j - level dz i := by
    intro i j hij
    have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    unfold level
    linarith only [mul_le_mul_of_nonneg_right h hd.le]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact (hstep _ _ h).trans (le_abs_self _)
  · exact (hstep _ _ h).trans (le_abs_self _)

theorem transverse_small (hd : 0 < dr) (j : ι → Fin l) :
    (euclidean ι).sq (transverse dr j) ≤
      Fintype.card ι * (((l - 1 : ℕ) : ℝ) * dr) ^ 2 := by
  let b : ℝ := ((l - 1 : ℕ) : ℝ) * dr
  calc
    _ ≤ ∑ _i : ι, b ^ 2 := by
      change (∑ i, level dr (j i) * level dr (j i)) ≤ _
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_self_le_mul_self (level_range hd (j i)).1 (level_range hd (j i)).2
    _ = _ := by simp [b]

theorem lifted_spacing (hd : 0 < dr) {j j' : ι → Fin l} (hne : j ≠ j') :
    dr ^ 2 ≤ (euclidean (Option ι)).sq (lift (transverse dr j) - lift (transverse dr j')) := by
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ j' i := by
    by_contra h
    exact hne (funext fun i => by_contra fun hne' => h ⟨i, hne'⟩)
  have hs := pow_le_pow_left₀ hd.le (spacing hd _ _ hi) 2
  rw [sq_abs] at hs
  exact hs.trans (coordinate_le (transverse dr j) (transverse dr j') i)

variable {C : Type*} [Fintype C]
  {send : (Option ι → ℝ) → (Option ι → ℝ) → C}
  {read : C → (Option ι → ℝ) → (Option ι → ℝ)}

/-- With m axial levels and l choices per transverse coordinate, the count
is m times l to the number of transverse coordinates. The only grid
hypotheses are spacing and room for the last point. -/
theorem count (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hc : (euclidean (Option ι)).Correct (axis ι) t e send read)
    (hdz : 0 < dz) (hdr : 0 < dr)
    (hm : ((m - 1 : ℕ) : ℝ) * dz ≤ t / 2)
    (hl : Fintype.card ι * (((l - 1 : ℕ) : ℝ) * dr) ^ 2 ≤ 3 / 4)
    (hz : (24 * t + 48) * e < 3 * t * dz) (hr : (24 * t + 48) * e < t ^ 2 * dr ^ 2) :
    m * l ^ Fintype.card ι ≤ Fintype.card C := by
  classical
  let Z := level (m := m) dz
  let U := fun j : ι → Fin l => lift (transverse dr j)
  have hg : ∀ i j, (euclidean (Option ι)).Admissible (axis ι) t (Z i) (U j) := by
    intro i j
    exact ⟨(level_range hdz i).1, (level_range hdz i).2.trans hm,
      lift_cap ((transverse_small hdr j).trans hl)⟩
  have hinj := (euclidean (Option ι)).grid_injective he he' ht ht' axis_unit hc hg
    (fun i i' h => hz.trans_le (mul_le_mul_of_nonneg_left (spacing hdz i i' h) (by positivity)))
    (fun _ _ h => hr.trans_le (mul_le_mul_of_nonneg_left (lifted_spacing hdr h) (sq_nonneg t)))
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hcard

/-- The explicit spacings 80e and 32√e from the note. -/
theorem count_quarter (he : 0 < e) (he' : e ≤ 1)
    (hc : (euclidean (Option ι)).Correct (axis ι) (1 / 4) e send read)
    (hm : ((m - 1 : ℕ) : ℝ) * (80 * e) ≤ 1 / 8)
    (hl : Fintype.card ι * (((l - 1 : ℕ) : ℝ) * (32 * Real.sqrt e)) ^ 2 ≤ 3 / 4) :
    m * l ^ Fintype.card ι ≤ Fintype.card C := by
  refine count he he' (by norm_num) le_rfl hc (dz := 80 * e) (dr := 32 * Real.sqrt e)
    (by positivity) (by positivity) (by linarith only [hm]) hl ?_ ?_
  · linarith only [he]
  · rw [mul_pow, Real.sq_sqrt he.le]
    linarith only [he]

end Grid

/-! ## From measurement errors to coverage of opposite endpoints

Lengths are in units of the sum of both error radii. The true domain is
the ball of radius R about zero. Both old readings and the new reading may
be outside that domain. No decoder access to the identity of the survivor
or to the true positions is allowed.
-/

namespace Form

variable (D : Form V)
variable {C : Type*} {send : V → V → C} {read : C → V → V}
variable {R η δ e t : ℝ} {x y u a : V}

def Physical (R η δ e : ℝ) (send : V → V → C) (read : C → V → V) : Prop :=
  ∀ x₁ x₂ y s d, D.sq s ≤ R ^ 2 → D.sq d ≤ R ^ 2 → D.sq (y - s) ≤ δ ^ 2 →
    ((D.sq (x₁ - s) ≤ η ^ 2 ∧ D.sq (x₂ - d) ≤ η ^ 2) ∨
     (D.sq (x₂ - s) ≤ η ^ 2 ∧ D.sq (x₁ - d) ≤ η ^ 2)) →
    D.sq (read (send x₁ x₂) y - d) ≤ (η + 1 + e) ^ 2

private theorem cauchy_pos (hx : 0 < D.sq x) :
    D.dot x y ^ 2 ≤ D.sq x * D.sq y := by
  have h := D.nonneg ((D.dot x y) • x - (D.sq x) • y)
  rw [D.sq_sub, D.sq_smul, D.sq_smul, D.smul, D.symm x (D.sq x • y), D.smul, D.symm y x] at h
  apply le_of_mul_le_mul_left _ hx
  linarith only [h]

theorem cauchy (x y : V) : D.dot x y ^ 2 ≤ D.sq x * D.sq y := by
  rcases (D.nonneg x).eq_or_lt with hx | hx
  · rcases (D.nonneg y).eq_or_lt with hy | hy
    · have hp := D.nonneg (x + y)
      have hm := D.nonneg (x - y)
      rw [D.sq_add] at hp
      rw [D.sq_sub] at hm
      have hxy : D.dot x y = 0 := by linarith only [hp, hm, hx, hy]
      rw [hxy, ← hx]
      ring_nf
      exact le_rfl
    · rw [D.symm x y, mul_comm]
      exact D.cauchy_pos hy
  · exact D.cauchy_pos hx

theorem ball_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : D.sq x ≤ r ^ 2) (hy : D.sq y ≤ s ^ 2) : D.sq (x + y) ≤ (r + s) ^ 2 := by
  have hq := (D.cauchy x y).trans (mul_le_mul hx hy (D.nonneg y) (sq_nonneg _))
  rw [← mul_pow] at hq
  have hdot : D.dot x y ≤ r * s := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (mul_nonneg hr hs) (by decide : (2 : ℕ) ≠ 0)
    exact h'.not_ge hq
  rw [D.sq_add]
  linarith only [hdot, hx, hy]

/-- Either endpoint is at most 1+2t from zero. -/
theorem interior {z : ℝ} (ha : D.sq a = 1) (ht : 0 < t) (hg : D.Admissible a t z u) :
    D.sq (center a t z u - u) ≤ (1 + 2 * t) ^ 2 ∧
    D.sq (center a t z u + u) ≤ (1 + 2 * t) ^ 2 := by
  obtain ⟨hz, hz', hu, _⟩ := hg
  have hc : D.sq (center a t z u) ≤ (2 * t) ^ 2 := by
    unfold center
    rw [sub_eq_add_neg, two_mul]
    apply D.ball_add ht.le ht.le
    · rw [D.sq_smul, ha, mul_one]
      exact pow_le_pow_left₀ hz (by linarith only [ht, hz']) 2
    · rw [D.sq_neg, D.sq_smul, hu, mul_one]
  rw [add_comm (1 : ℝ), sub_eq_add_neg]
  constructor
  · exact D.ball_add (by positivity) zero_le_one hc (by rw [D.sq_neg, hu, one_pow])
  · exact D.ball_add (by positivity) zero_le_one hc (by rw [hu, one_pow])

theorem room (ht : 0 < t) (hη : 0 ≤ η) (hR : 1 + 2 * t + η ≤ R)
    (hx : D.sq x ≤ (1 + 2 * t) ^ 2) {d : V} (hd : D.sq (x - d) ≤ η ^ 2) :
    D.sq d ≤ R ^ 2 := by
  rw [D.sq_flip] at hd
  have h := D.ball_add (by positivity) hη hx hd
  rw [show x + (d - x) = d by module] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) hR 2)

/-- A feasible old-to-new displacement splits along its segment. -/
theorem survivor (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hγ : η + δ = 1) (hy : D.sq (y - x) ≤ 1) :
    ∃ s, (∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ s = x + α • (y - x)) ∧
      D.sq (x - s) ≤ η ^ 2 ∧ D.sq (y - s) ≤ δ ^ 2 := by
  refine ⟨x + η • (y - x), ⟨η, hη, by linarith only [hδ, hγ], rfl⟩, ?_, ?_⟩
  · rw [show x - (x + η • (y - x)) = -(η • (y - x)) by module,
      D.sq_neg, D.sq_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) hy
  · have hd : δ = 1 - η := by linarith only [hγ]
    rw [show y - (x + η • (y - x)) = δ • (y - x) by rw [hd]; module, D.sq_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) hy

/-- If an answer r covers every possible true missing value, use the point
of the uncertainty ball lying directly away from r. This gives the sharper
bound on the old reading x itself, including when η = 0. -/
theorem shrink {r : V} (he : 0 < e)
    (h : ∀ d, D.sq (x - d) ≤ η ^ 2 → D.sq (r - d) ≤ (η + 1 + e) ^ 2)
    (hη : 0 ≤ η) : D.sq (r - x) ≤ (1 + e) ^ 2 := by
  let s := Real.sqrt (D.sq (r - x))
  have hs : s ^ 2 = D.sq (r - x) := Real.sq_sqrt (D.nonneg _)
  rw [← hs]
  by_contra! hfar
  have hs' : 1 + e < s := by
    by_contra! hle
    exact hfar.not_ge (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)
  have hp : 0 < s := (by positivity : (0 : ℝ) < 1 + e).trans hs'
  let d := x - (η / s) • (r - x)
  have hd : D.sq (x - d) ≤ η ^ 2 := by
    rw [show x - d = (η / s) • (r - x) by unfold d; module,
      D.sq_smul, ← hs, ← mul_pow, div_mul_cancel₀ η hp.ne']
  have hr := h d hd
  rw [show r - d = (1 + η / s) • (r - x) by unfold d; module,
    D.sq_smul, ← hs, ← mul_pow, add_mul, one_mul, div_mul_cancel₀ η hp.ne'] at hr
  have hh : η + 1 + e < s + η := by linarith only [hs']
  exact (pow_lt_pow_left₀ hh (by positivity) (by decide : (2 : ℕ) ≠ 0)).not_ge hr

/-- Every correct physical reader covers the opposite old endpoint whenever
the proposed survivor is within distance one of the new reading. -/
theorem physical_correct (he : 0 < e) (ht : 0 < t) (ha : D.sq a = 1)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hγ : η + δ = 1) (hR : 1 + 2 * t + η ≤ R)
    (h : D.Physical R η δ e send read) : D.Correct a t e send read := by
  intro z u hg y
  let c := center a t z u
  obtain ⟨hm, hp⟩ := D.interior ha ht hg
  constructor
  · intro hy
    obtain ⟨s, _, hs, hs'⟩ := D.survivor hη hδ hγ hy
    apply D.shrink he _ hη
    intro d hd
    exact h (c - u) (c + u) y s d (D.room ht hη hR hp hs)
      (D.room ht hη hR hm hd) hs' (Or.inr ⟨hs, hd⟩)
  · intro hy
    obtain ⟨s, _, hs, hs'⟩ := D.survivor hη hδ hγ hy
    apply D.shrink he _ hη
    intro d hd
    exact h (c - u) (c + u) y s d (D.room ht hη hR hm hs)
      (D.room ht hη hR hp hd) hs' (Or.inl ⟨hs, hd⟩)

end Form

namespace Grid

variable {ι C : Type*} [Fintype ι] [Fintype C]
  {send : (Option ι → ℝ) → (Option ι → ℝ) → C}
  {read : C → (Option ι → ℝ) → (Option ι → ℝ)}
  {R η δ e t : ℝ} {m l : ℕ}

/-- The normalized physical problem with m levels and l choices per
transverse coordinate. At t = 1/4 these spacings are 80e and 32√e. -/
theorem physical_count (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hγ : η + δ = 1) (hR : 1 + 2 * t + η ≤ R)
    (h : (euclidean (Option ι)).Physical R η δ e send read)
    (hm : ((m - 1 : ℕ) : ℝ) * (20 * e / t) ≤ t / 2)
    (hl : Fintype.card ι * (((l - 1 : ℕ) : ℝ) * (8 * Real.sqrt e / t)) ^ 2 ≤ 3 / 4) :
    m * l ^ Fintype.card ι ≤ Fintype.card C := by
  have hc := (euclidean (Option ι)).physical_correct he ht axis_unit hη hδ hγ hR h
  refine count he he' ht ht' hc (by positivity) (by positivity) hm hl ?_ ?_
  · rw [mul_assoc, mul_div_cancel₀ _ ht.ne']
    linarith only [mul_le_mul_of_nonneg_right ht' he.le, he]
  · rw [← mul_pow, mul_div_cancel₀ _ ht.ne', mul_pow, Real.sq_sqrt he.le]
    linarith only [mul_le_mul_of_nonneg_right ht' he.le, he]

/-- Include the origin as well as every positive multiple of the spacing
that fits along one side of the grid. -/
def steps (width spacing : ℝ) : ℕ := ⌊width / spacing⌋₊ + 1

theorem steps_fit {w d : ℝ} (hw : 0 ≤ w) (hd : 0 < d) :
    ((steps w d - 1 : ℕ) : ℝ) * d ≤ w := by
  rw [steps, Nat.add_sub_cancel]
  exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hw hd.le))

theorem steps_fill {w d : ℝ} (hd : 0 < d) : w < (steps w d : ℝ) * d := by
  rw [steps, Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)

/-- An explicit lower bound without grid-size hypotheses. If the ambient
dimension is n+1, the right side contains e times (√e)^n, hence exponent
(n+2)/2. The positive left side is independent of e for fixed t and n.
This includes n = 0, i.e. an ambient line. -/
theorem physical_rate (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hγ : η + δ = 1) (hR : 1 + 2 * t + η ≤ R)
    (h : (euclidean (Option ι)).Physical R η δ e send read) :
    t ^ 2 / 40 * (t / (16 * (Fintype.card ι + 1 : ℝ))) ^ Fintype.card ι ≤
      Fintype.card C * e * (Real.sqrt e) ^ Fintype.card ι := by
  let n := Fintype.card ι
  let w : ℝ := 1 / (2 * ((n : ℝ) + 1))
  let m := steps (t / 2) (20 * e / t)
  let l := steps w (8 * Real.sqrt e / t)
  have hw : 0 < w := by unfold w; positivity
  have hw' : (n : ℝ) * w ^ 2 ≤ 3 / 4 := by
    unfold w
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  have hd : 0 < 8 * Real.sqrt e / t := by positivity
  have hz : 0 < 20 * e / t := by positivity
  have hl : (n : ℝ) * (((l - 1 : ℕ) : ℝ) * (8 * Real.sqrt e / t)) ^ 2 ≤ 3 / 4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (steps_fit hw.le hd) 2)
      (Nat.cast_nonneg n)).trans hw'
  have hc : m * l ^ n ≤ Fintype.card C :=
    physical_count he he' ht ht' hη hδ hγ hR h (steps_fit (by positivity) hz) hl
  have hm' : t ^ 2 / 40 ≤ (m : ℝ) * e := by
    have hz' : t / 2 < (m : ℝ) * (20 * e / t) := steps_fill hz
    rw [← mul_div_assoc, lt_div_iff₀ ht] at hz'
    linarith only [hz']
  have hl' : t / (16 * ((n : ℝ) + 1)) ≤ (l : ℝ) * Real.sqrt e := by
    have hd' : w < (l : ℝ) * (8 * Real.sqrt e / t) := steps_fill hd
    unfold w at hd'
    rw [← mul_div_assoc, lt_div_iff₀ ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hd'
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd']
  calc
    _ ≤ ((m : ℝ) * e) * ((l : ℝ) * Real.sqrt e) ^ n :=
      mul_le_mul hm' (pow_le_pow_left₀ (by positivity) hl' n) (by positivity) (by positivity)
    _ = ((m * l ^ n : ℕ) : ℝ) * e * Real.sqrt e ^ n := by
      rw [Nat.cast_mul, Nat.cast_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) he.le) (by positivity)

end Grid

#print axioms Form.axial_bound
#print axioms Form.quarter
#print axioms Form.grid_injective
#print axioms Grid.count_quarter
#print axioms Form.physical_correct
#print axioms Grid.physical_count
#print axioms Grid.physical_rate

end Axial
end
