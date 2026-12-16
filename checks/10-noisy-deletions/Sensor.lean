import Join

/-!
# Exact alphabet size for bounded errors in two rounds of measurement

The two observed lists are sorted. Readings may leave [0,B]. Real values
within the surviving and missing groups are sorted separately and lie in
[0,B]. The old list is partitioned into two increasing sublists, each
consistent with its group's true values. We do not assume that the true
values are sorted when merged in the order of the old readings.

The encoder sees only the old readings. The decoder sees its message and
the new readings. Both are deterministic functions on exact real numbers.
Sorting arbitrary records into this representation is a separate question.
-/

noncomputable section
namespace FirstJump.Sensor

structure Model where
  p : Ladder.Params
  η : ℝ
  δ : ℝ
  hη : 0 ≤ η
  hδ : 0 ≤ δ
  hL : p.L = 2 * (η + δ)

namespace Model

variable (e : Model)

def B : ℝ := e.p.M + 2 * e.η
def radius : ℝ := e.η + e.p.P / 2

abbrev Old := Fin (e.p.n + e.p.k) → ℝ
abbrev Kept := Fin e.p.n → ℝ
abbrev Lost := Fin e.p.k → ℝ

/-- An admissible history. Neither the plan nor the hidden values s and d
are provided to either the encoder or the decoder. -/
structure Possible (o : e.Old) (y s : e.Kept) (d : e.Lost) : Prop where
  old_mono : Monotone o
  new_mono : Monotone y
  kept_mono : Monotone s
  lost_mono : Monotone d
  kept_range : ∀ i, 0 ≤ s i ∧ s i ≤ e.B
  lost_range : ∀ j, 0 ≤ d j ∧ d j ≤ e.B
  match_plan : ∃ a : Ladder.Plan e.p.n e.p.k,
    (∀ i, |o (a.keep i) - s i| ≤ e.η) ∧
    (∀ j, |o (a.lost j) - d j| ≤ e.η) ∧
    (∀ i, |y i - s i| ≤ e.δ)

def Correct {C : Type*} (enc : e.Old → C) (dec : C → e.Kept → e.Lost) : Prop :=
  ∀ o y s d, e.Possible o y s d → ∀ j, |dec (enc o) y j - d j| ≤ e.radius

/-! ## Achievability -/

def clip (r : ℝ) : ℝ := min e.p.M (max 0 (r - e.η))

theorem clip_mono : Monotone e.clip := by
  intro r t h
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

theorem clip_range (r : ℝ) : 0 ≤ e.clip r ∧ e.clip r ≤ e.p.M := by
  have hm : 0 ≤ e.p.M := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) e.p.L_pos.le) (e.p.hε.trans e.p.hA).le
  exact ⟨le_min hm (le_max_left _ _), min_le_left _ _⟩

/-- The true value is in a closed interval of length 2η starting at clip r. -/
theorem clip_interval {r t : ℝ} (ht : 0 ≤ t ∧ t ≤ e.B) (hr : |r - t| ≤ e.η) :
    e.clip r ≤ t ∧ t ≤ e.clip r + 2 * e.η := by
  obtain ⟨h₀, hB⟩ := ht
  obtain ⟨hlo, hhi⟩ := abs_le.mp hr
  unfold B at hB
  unfold clip
  constructor
  · exact (min_le_right _ _).trans (max_le h₀ (by linarith))
  · rw [← min_add_add_right]
    exact le_min hB (by linarith [le_max_right (0 : ℝ) (r - e.η)])

theorem centered_gap {r y t : ℝ} (ht : 0 ≤ t ∧ t ≤ e.B)
    (hr : |r - t| ≤ e.η) (hy : |y - t| ≤ e.δ) :
    |(y - e.η) - e.clip r| ≤ e.p.L / 2 := by
  obtain ⟨ha, hb⟩ := e.clip_interval ht hr
  obtain ⟨hc, hd⟩ := abs_le.mp hy
  rw [e.hL, abs_le]
  constructor <;> linarith only [ha, hb, hc, hd]

/-- Use a constant extension for an unsorted observation, never needed
in a possible history. Subtracting η centers the new readings. -/
def readings (y : e.Kept) : Table e.p.n := by
  classical
  exact if hy : Monotone y then
    Join.table (x := fun i => y i - e.η) (fun _ _ h => sub_le_sub_right (hy h) _)
  else ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

theorem readings_at {y : e.Kept} (hy : Monotone y) (i : Fin e.p.n) :
    (e.readings y).val (i.val + 1) = y i - e.η := by
  rw [readings, dif_pos hy, Join.table_at]

def encode (o : e.Old) : Fin (Join.budget e.p) :=
  Join.encode e.p (e.clip ∘ o)

def decode (c : Fin (Join.budget e.p)) (y : e.Kept) (j : Fin e.p.k) : ℝ :=
  Decoder.decode (Join.scale e.p) (Decoder.upper (Join.scale e.p) (e.readings y))
    c.val (j.val + 1) + e.radius

theorem decode_mono (c : Fin (Join.budget e.p)) (y : e.Kept) : Monotone (e.decode c y) := by
  intro i j hij
  unfold decode
  apply add_le_add_right
  exact Decoder.monotone _ _ _ (Nat.add_le_add_right hij 1)

theorem decode_range (c : Fin (Join.budget e.p)) (y : e.Kept) (j : Fin e.p.k) :
    0 ≤ e.decode c y j ∧ e.decode c y j ≤ e.B := by
  let v := Decoder.upper (Join.scale e.p) (e.readings y)
  let z := Decoder.decode (Join.scale e.p) v c.val (j.val + 1)
  have hz : 0 ≤ z ∧ z ≤ e.p.A - e.p.ε :=
    Decoder.origin_range (Join.scale e.p) v (Decoder.readL (Join.scale e.p) e.p.n c.val)
      (Decoder.readPosition (Join.scale e.p) e.p.n c.val) (j.val + 1)
  change 0 ≤ z + e.radius ∧ z + e.radius ≤ e.B
  have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) e.p.n) e.p.L_pos.le
  unfold B radius Ladder.Params.P Ladder.Params.M
  constructor <;> linarith only [hz.1, hz.2, e.hη, e.p.hε, hmul]

theorem correct : e.Correct e.encode e.decode := by
  intro o y s d h j
  obtain ⟨a, ho, hd, hy⟩ := h.match_plan
  have hm := e.clip_mono.comp h.old_mono
  have hr : (Join.table hm).InRange ((Join.scale e.p).M e.p.n) :=
    Join.table_range hm (fun i => e.clip_range (o i))
  have hu : ∀ i, 1 ≤ i → i ≤ e.p.n →
      |(e.readings y).val i - (Join.history hm a).kept.val i| ≤ (Join.scale e.p).gap / 2 := by
    intro i hi hin
    let r : Fin e.p.n := ⟨i - 1, by omega⟩
    have hi' : i = r.val + 1 := (Nat.sub_add_cancel hi).symm
    rw [hi', e.readings_at h.new_mono, Join.kept_at]
    exact e.centered_gap (h.kept_range r) (ho r) (hy r)
  have hz := Decoder.correct (p := Join.scale e.p) e.p.hn hr (Join.history hm a)
    (e.readings y) hu (Nat.succ_pos j.val) j.isLt
  dsimp only at hz
  rw [Join.lost_at] at hz
  have hlo := hz.2.1
  have hhi := hz.2.2
  have he := e.clip_interval (h.lost_range j) (hd j)
  rw [decode, encode, Join.encode_sorted e.p hm, abs_le]
  change _ ≤ e.clip (o (a.lost j)) at hlo
  change e.clip (o (a.lost j)) ≤ _ + e.p.P at hhi
  unfold radius
  constructor <;> linarith only [hlo, hhi, he.1, he.2]

/-! ## Necessity -/

/-- Embed the normalized old input at the centers of the old error intervals. -/
def embed (x : e.Old) : e.Old := fun i => x i + e.η

/-- Choose a true survivor in the old uncertainty interval closest to y. -/
def project (x y : ℝ) : ℝ := min (x + 2 * e.η) (max x y)

theorem project_spec {x y : ℝ} (h : |y - (x + e.η)| ≤ e.η + e.δ) :
    (x ≤ e.project x y ∧ e.project x y ≤ x + 2 * e.η) ∧
    |(x + e.η) - e.project x y| ≤ e.η ∧ |y - e.project x y| ≤ e.δ := by
  have hlo : x ≤ e.project x y := le_min (by linarith [e.hη]) (le_max_left _ _)
  have hhi : e.project x y ≤ x + 2 * e.η := min_le_left _ _
  obtain ⟨ha, hb⟩ := abs_le.mp h
  have h₁ : e.project x y ≤ y + e.δ :=
    (min_le_right _ _).trans (max_le (by linarith only [ha]) (by linarith only [e.hδ]))
  have h₂ : y - e.δ ≤ e.project x y :=
    le_min (by linarith only [hb]) ((sub_le_self y e.hδ).trans (le_max_right _ _))
  exact ⟨⟨hlo, hhi⟩, abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩,
    abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩⟩

def survivors (x : e.Old) (a : Ladder.Plan e.p.n e.p.k) (y : e.Kept) : e.Kept :=
  fun i => e.project (x (a.keep i)) (y i)

/-- Every common offset τ in [0,2η] is admissible for all missing items.
We will use the two extremes on opposite sides of a comparison. -/
theorem possible_shift {x : e.Old} (hx : Monotone x)
    (hr : ∀ i, 0 ≤ x i ∧ x i ≤ e.p.M) (a : Ladder.Plan e.p.n e.p.k)
    {y : e.Kept} (hy : Monotone y) (hm : ∀ i, |y i - e.embed x (a.keep i)| ≤ e.η + e.δ)
    {τ : ℝ} (hτ : 0 ≤ τ ∧ τ ≤ 2 * e.η) :
    e.Possible (e.embed x) y (e.survivors x a y) (fun j => x (a.lost j) + τ) := by
  have hproj := fun i => e.project_spec (x := x (a.keep i)) (y := y i) (hm i)
  refine ⟨fun _ _ hij => add_le_add_right (hx hij) _, hy, ?_, ?_, ?_, ?_, ⟨a, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have h := hx (a.keep_inc.monotone hij)
    exact min_le_min (add_le_add_right h _) (max_le_max h (hy hij))
  · intro i j hij
    exact add_le_add_right (hx (a.lost_inc.monotone hij)) _
  · intro i
    have h := (hproj i).1
    exact ⟨(hr _).1.trans h.1, h.2.trans (add_le_add_right (hr _).2 _)⟩
  · intro j
    exact ⟨add_nonneg (hr _).1 hτ.1, add_le_add (hr _).2 hτ.2⟩
  · exact fun i => (hproj i).2.1
  · intro j
    unfold embed
    rw [abs_le]
    constructor <;> linarith only [hτ.1, hτ.2]
  · exact fun i => (hproj i).2.2

variable {C : Type*} {enc : e.Old → C} {dec : C → e.Kept → e.Lost}

/-- A pair of matching normalized survivor lists admits the same new readings,
namely the coordinatewise midpoints of the two old readings. On one side
take all missing values high, on the other take all low. -/
theorem one_side (h : e.Correct enc dec) {x z : e.Old} (hx : Monotone x) (hz : Monotone z)
    (hrx : ∀ i, 0 ≤ x i ∧ x i ≤ e.p.M) (hrz : ∀ i, 0 ≤ z i ∧ z i ≤ e.p.M)
    (he : enc (e.embed x) = enc (e.embed z)) (a b : Ladder.Plan e.p.n e.p.k)
    (hs : ∀ i, |x (a.keep i) - z (b.keep i)| ≤ e.p.L) (j : Fin e.p.k) :
    x (a.lost j) - z (b.lost j) ≤ e.p.P := by
  let y : e.Kept := fun i => (x (a.keep i) + z (b.keep i)) / 2 + e.η
  have hy : Monotone y := by
    intro i r hir
    exact add_le_add_right (div_le_div_of_nonneg_right
      (add_le_add (hx (a.keep_inc.monotone hir)) (hz (b.keep_inc.monotone hir)))
      (by norm_num : (0 : ℝ) ≤ 2)) _
  have hmx : ∀ i, |y i - e.embed x (a.keep i)| ≤ e.η + e.δ := by
    intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hs i)
    unfold y embed
    rw [abs_le]
    constructor <;> linarith only [hl, hu, e.hL]
  have hmz : ∀ i, |y i - e.embed z (b.keep i)| ≤ e.η + e.δ := by
    intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hs i)
    unfold y embed
    rw [abs_le]
    constructor <;> linarith only [hl, hu, e.hL]
  have hη : 0 ≤ 2 * e.η := by linarith only [e.hη]
  have h₁ := h _ _ _ _ (e.possible_shift hx hrx a hy hmx ⟨hη, le_rfl⟩) j
  have h₂ := h _ _ _ _ (e.possible_shift hz hrz b hy hmz ⟨le_rfl, hη⟩) j
  rw [he] at h₁
  unfold radius at h₁ h₂
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

theorem induced_valid (h : e.Correct enc dec) : Join.Valid e.p (enc ∘ e.embed) := by
  intro x z hx hz hrx hrz he a b hs j
  rw [abs_sub_le_iff]
  refine ⟨e.one_side h hx hz hrx hrz he a b hs j, e.one_side h hz hx hrz hrx he.symm b a ?_ j⟩
  intro i
  rw [abs_sub_comm]
  exact hs i

/-- The lower bound applies even to a decoder without a monotonicity guarantee. -/
theorem necessary [Fintype C] (h : e.Correct enc dec) :
    Join.budget e.p ≤ Fintype.card C :=
  Join.necessary e.p (e.induced_valid h)

def Feasible (q : ℕ) : Prop :=
  ∃ (send : e.Old → Fin q) (read : Fin q → e.Kept → e.Lost), e.Correct send read

/-- The smallest alphabet in the sorted physical model. -/
theorem optimal : IsLeast {q : ℕ | e.Feasible q} (1 + e.p.k * (e.p.n + 1) * e.p.b) := by
  refine ⟨⟨e.encode, e.decode, e.correct⟩, ?_⟩
  intro q hq
  obtain ⟨send, read, h⟩ := hq
  simpa only [Fintype.card_fin] using e.necessary h

#print axioms correct
#print axioms decode_mono
#print axioms decode_range
#print axioms induced_valid
#print axioms necessary
#print axioms optimal

end Model
end FirstJump.Sensor
end
