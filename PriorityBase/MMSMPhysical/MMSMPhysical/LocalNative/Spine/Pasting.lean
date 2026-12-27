import MMSMPhysical.CXCore.main

/-!
Physical patching for LA-BX06. The old solution covers each positive
join from both sides. A restarted Euclidean slice need not be Schwartz.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative
open CXCore

def tailSet (s T : ℝ) : Set ℝ := {t | 0 ≤ t ∧ (s = 0 ∨ s < t) ∧ t < T}

private theorem local_dt {s T t : ℝ} (ht : t ∈ tailSet s T)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (h : ∀ r ∈ tailSet s T, f r = g r) :
    derivWithin f (Ici 0) t = derivWithin g (Ici 0) t := by
  have he : f =ᶠ[𝓝[Ici 0] t] g := by
    rcases ht.2.1 with h0|hs
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2.2)]
        with r hr hT using h r ⟨hr, Or.inl h0, hT⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hs),
        nhdsWithin_le_nhds (Iio_mem_nhds ht.2.2)] with r hr hl hT
      exact h r ⟨hr, Or.inr hl, hT⟩
  exact he.derivWithin_eq_of_mem ht.1

structure TorusPiece {d : ℕ} (ν s T : ℝ) (u : Physical.Velocity d)
    (p : Periodic.Pressure d) : Prop where
  velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => u z.1 (Periodic.quotientPoint z.2))
    {z | z.1 ∈ tailSet s T}
  pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => p z.1 (Periodic.quotientPoint z.2))
    {z | z.1 ∈ tailSet s T}
  eqn : ∀ t ∈ tailSet s T, Periodic.EquationAt ν u p t
  div : ∀ t ∈ tailSet s T, ∀ x, Periodic.divergence (u t) x = 0
  avg : ∀ t ∈ tailSet s T, (∫ x, u t x) = 0
  gauge : ∀ t ∈ tailSet s T, (∫ x, p t x) = 0

structure WholePiece {d : ℕ} (ν s T : ℝ) (u : Euclidean.Velocity d)
    (p : Euclidean.Pressure d) : Prop where
  velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Euclidean.Space d => u z.1 z.2)
    {z | z.1 ∈ tailSet s T}
  pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Euclidean.Space d => p z.1 z.2)
    {z | z.1 ∈ tailSet s T}
  eqn : ∀ t ∈ tailSet s T, ∀ x : Euclidean.Space d,
    derivWithin (fun r : ℝ => u r x) (Ici 0) t +
      fderiv ℝ (u t) x (u t x) + Euclidean.gradient (p t) x = ν • Euclidean.laplacian (u t) x
  div : ∀ t ∈ tailSet s T, ∀ x, Euclidean.divergence (u t) x = 0
  finite : ∀ t ∈ tailSet s T, Euclidean.FiniteSlice (u t)
  moment : ∀ m : ℕ, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ tailSet s T, Euclidean.fieldMoment m (u t) ≤ K
  kinetic : ∃ B : ℝ≥0, ∀ t ∈ tailSet s T,
    (∫⁻ x : Euclidean.Space d, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤ (B : ℝ≥0∞)

def Piece : ∀ i : MMSM.Case, MMSM.RealViscosity → ℝ → ℝ →
    (ℝ → SpaceField i) → (ℝ → ScalarField i) → Prop
  | (d, .torus), ν, s, T, u, p => TorusPiece (d := d.val) ν.val s T u p
  | (d, .wholeSpace), ν, s, T, u, p => WholePiece (d := d.val) ν.val s T u p

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {a : Data i}
  {s r T : ℝ} {u v : ℝ → SpaceField i} {p q : ℝ → ScalarField i}

theorem Piece.replace (old : Piece i ν s T v q)
    (hu : ∀ t ∈ tailSet s T, u t = v t) (hp : ∀ t ∈ tailSet s T, p t = q t) :
    Piece i ν s T u p := by
  rcases i with ⟨d,o⟩
  cases o with
  | torus =>
    change TorusPiece (d := d.val) ν.val s T v q at old
    change TorusPiece (d := d.val) ν.val s T u p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply old.velocity.congr
      intro z hz
      exact congrFun (hu z.1 hz) (Periodic.quotientPoint z.2)
    · apply old.pressure.congr
      intro z hz
      exact congrFun (hp z.1 hz) (Periodic.quotientPoint z.2)
    · intro t ht x j
      have hd : derivWithin (fun r : ℝ => u r x j) (Ici 0) t =
          derivWithin (fun r : ℝ => v r x j) (Ici 0) t :=
        local_dt ht fun r hr => congrArg (fun w : Physical.Field d.val => w x j) (hu r hr)
      rw [hd, hu t ht, hp t ht]
      exact old.eqn t ht x j
    · intro t ht
      rw [hu t ht]
      exact old.div t ht
    · intro t ht
      rw [hu t ht]
      exact old.avg t ht
    · intro t ht
      rw [hp t ht]
      exact old.gauge t ht
  | wholeSpace =>
    change WholePiece (d := d.val) ν.val s T v q at old
    change WholePiece (d := d.val) ν.val s T u p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply old.velocity.congr
      intro z hz
      exact congrFun (hu z.1 hz) z.2
    · apply old.pressure.congr
      intro z hz
      exact congrFun (hp z.1 hz) z.2
    · intro t ht x
      have hd : derivWithin (fun r : ℝ => u r x) (Ici 0) t =
          derivWithin (fun r : ℝ => v r x) (Ici 0) t :=
        local_dt ht fun r hr => congrFun (hu r hr) x
      rw [hd, hu t ht, hp t ht]
      exact old.eqn t ht x
    · intro t ht
      rw [hu t ht]
      exact old.div t ht
    · intro t ht
      rw [hu t ht]
      exact old.finite t ht
    · intro m
      obtain ⟨K,hK,b⟩ := old.moment m
      refine ⟨K,hK,fun t ht => ?_⟩
      rw [hu t ht]
      exact b t ht
    · obtain ⟨B,hB⟩ := old.kinetic
      refine ⟨B,fun t ht => ?_⟩
      rw [hu t ht]
      exact hB t ht

private theorem active_iff {t H : ℝ} (h : 0 < H) :
    Euclidean.Active (ENNReal.ofReal H) t ↔ t ∈ tailSet 0 H := by
  constructor
  · intro ht
    exact ⟨ht.1, Or.inl rfl, (ENNReal.ofReal_lt_ofReal_iff h).mp ht.2⟩
  · intro ht
    exact ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff h).mpr ht.2.2⟩

theorem piece_below {H : ℝ} (hr : 0 < r) (hl : r < H)
    (sol : Solves i ν a u p H) : Piece i ν 0 r u p := by
  rcases i with ⟨d,o⟩
  cases o with
  | torus =>
    change Periodic.ClassicalOn ν.val (periodicInput (d := d.val) a) u p H at sol
    have inc (t : ℝ) (ht : t ∈ tailSet 0 r) : t ∈ Ico (0 : ℝ) H :=
      ⟨ht.1, ht.2.2.trans hl⟩
    exact ⟨sol.smooth_velocity.mono (fun z hz => ⟨inc _ hz, trivial⟩),
      sol.smooth_pressure.mono (fun z hz => ⟨inc _ hz, trivial⟩),
      fun t ht => sol.equation t (inc t ht), fun t ht => sol.solenoidal t (inc t ht),
      fun t ht => sol.mean_zero t (inc t ht), fun t ht => sol.pressure_mean_zero t (inc t ht)⟩
  | wholeSpace =>
    change Euclidean.Evolution ν.val (wholeInput (d := d.val) a) u p (ENNReal.ofReal H) at sol
    have inc (t : ℝ) (ht : t ∈ tailSet 0 r) : Euclidean.Active (ENNReal.ofReal H) t :=
      (active_iff (hr.trans hl)).mpr ⟨ht.1, Or.inl rfl, ht.2.2.trans hl⟩
    refine ⟨sol.velocity_smooth.mono (fun z hz => inc _ hz),
      sol.pressure_smooth.mono (fun z hz => inc _ hz),
      fun t ht => sol.equation t (inc t ht), fun t ht => sol.solenoidal t (inc t ht),
      fun t ht => sol.finite_slices t (inc t ht), ?_, ?_⟩
    · intro m
      obtain ⟨K,hK,b⟩ := sol.sobolev_windows m r hr.le
        ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hl)).mpr hl)
      exact ⟨K,hK,fun t ht => b t ⟨ht.1, ht.2.2.le⟩⟩
    · obtain ⟨B,hB⟩ := sol.energy_bound
      exact ⟨B,fun t ht => hB t (inc t ht)⟩

theorem Piece.launch (hT : 0 < T) (init : u 0 = initial i a)
    (arc : Piece i ν 0 T u p) : Solves i ν a u p T := by
  rcases i with ⟨d,o⟩
  cases o with
  | torus =>
    change TorusPiece (d := d.val) ν.val 0 T u p at arc
    have inc (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : t ∈ tailSet 0 T :=
      ⟨ht.1, Or.inl rfl, ht.2⟩
    exact ⟨init, arc.velocity.mono (fun z hz => inc _ hz.1),
      arc.pressure.mono (fun z hz => inc _ hz.1),
      fun t ht => arc.eqn t (inc t ht), fun t ht => arc.div t (inc t ht),
      fun t ht => arc.avg t (inc t ht), fun t ht => arc.gauge t (inc t ht)⟩
  | wholeSpace =>
    change WholePiece (d := d.val) ν.val 0 T u p at arc
    refine ⟨ENNReal.ofReal_pos.mpr hT, arc.velocity.mono (fun z hz => (active_iff hT).mp hz),
      arc.pressure.mono (fun z hz => (active_iff hT).mp hz), init,
      fun t ht => arc.div t ((active_iff hT).mp ht),
      fun t ht => arc.eqn t ((active_iff hT).mp ht),
      fun t ht => arc.finite t ((active_iff hT).mp ht), ?_, ?_⟩
    · intro m b _ h
      obtain ⟨K,hK,hb⟩ := arc.moment m
      exact ⟨K,hK,fun t ht => hb t ⟨ht.1,Or.inl rfl,
        ht.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hT).mp h)⟩⟩
    · obtain ⟨B,b⟩ := arc.kinetic
      exact ⟨B,fun t ht => b t ((active_iff hT).mp ht)⟩

private theorem join_smooth {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × D → E}
    (hs : s < r) (left : ContDiffOn ℝ ∞ f {z | z.1 ∈ tailSet 0 r})
    (right : ContDiffOn ℝ ∞ f {z | z.1 ∈ tailSet s T}) :
    ContDiffOn ℝ ∞ f {z | z.1 ∈ tailSet 0 T} := by
  intro z hz
  change z.1 ∈ tailSet 0 T at hz
  by_cases h : z.1 < r
  · apply (left z ⟨hz.1, Or.inl rfl, h⟩).mono_of_mem_nhdsWithin
    have hh : {w : ℝ × D | w.1 < r} ∈ 𝓝 z :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds h
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hh] with w hw hl
    change w.1 ∈ tailSet 0 T at hw
    exact ⟨hw.1,Or.inl rfl,hl⟩
  · have hl := hs.trans_le (le_of_not_gt h)
    apply (right z ⟨hz.1,Or.inr hl,hz.2.2⟩).mono_of_mem_nhdsWithin
    have hh : {w : ℝ × D | s < w.1} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hh] with w hw hm
    change w.1 ∈ tailSet 0 T at hw
    exact ⟨hw.1,Or.inr hm,hw.2.2⟩

private theorem join_pred (hs : s < r) {P : ℝ → Prop}
    (l : ∀ t ∈ tailSet 0 r, P t) (b : ∀ t ∈ tailSet s T, P t) :
    ∀ t ∈ tailSet 0 T, P t := by
  intro t ht
  by_cases h : t < r
  · exact l t ⟨ht.1,Or.inl rfl,h⟩
  · exact b t ⟨ht.1,Or.inr (hs.trans_le (le_of_not_gt h)),ht.2.2⟩

theorem Piece.join (hs : s < r) (left : Piece i ν 0 r u p) (right : Piece i ν s T u p) :
    Piece i ν 0 T u p := by
  rcases i with ⟨d,o⟩
  cases o with
  | torus =>
    change TorusPiece (d := d.val) ν.val 0 r u p at left
    change TorusPiece (d := d.val) ν.val s T u p at right
    exact ⟨join_smooth hs left.velocity right.velocity,
      join_smooth hs left.pressure right.pressure,
      join_pred hs left.eqn right.eqn, join_pred hs left.div right.div,
      join_pred hs left.avg right.avg, join_pred hs left.gauge right.gauge⟩
  | wholeSpace =>
    change WholePiece (d := d.val) ν.val 0 r u p at left
    change WholePiece (d := d.val) ν.val s T u p at right
    refine ⟨join_smooth hs left.velocity right.velocity,
      join_smooth hs left.pressure right.pressure,
      join_pred hs left.eqn right.eqn, join_pred hs left.div right.div,
      join_pred hs left.finite right.finite, ?_, ?_⟩
    · intro m
      obtain ⟨K,hK,b⟩ := left.moment m
      obtain ⟨L,hL,c⟩ := right.moment m
      refine ⟨max K L,max_lt hK hL,?_⟩
      refine join_pred (T := T) hs
        (P := fun t => Euclidean.fieldMoment (d := d.val) m (u t) ≤ max K L) ?_ ?_
      · exact fun t ht => (b t ht).trans (le_max_left K L)
      · exact fun t ht => (c t ht).trans (le_max_right K L)
    · obtain ⟨K,b⟩ := left.kinetic
      obtain ⟨L,c⟩ := right.kinetic
      refine ⟨max K L,?_⟩
      refine join_pred (T := T) hs
        (P := fun t => (∫⁻ x : Euclidean.Space d.val, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤
          ((max K L : ℝ≥0) : ℝ≥0∞)) ?_ ?_
      · exact fun t ht => (b t ht).trans (ENNReal.coe_le_coe.mpr (le_max_left K L))
      · exact fun t ht => (c t ht).trans (ENNReal.coe_le_coe.mpr (le_max_right K L))

theorem start_value {H : ℝ} (sol : Solves i ν a u p H) : u 0 = initial i a := by
  rcases i with ⟨d,o⟩
  cases o with
  | torus =>
    change Periodic.ClassicalOn ν.val (periodicInput (d := d.val) a) u p H at sol
    exact sol.initial
  | wholeSpace =>
    change Euclidean.Evolution ν.val (wholeInput (d := d.val) a) u p (ENNReal.ofReal H) at sol
    exact sol.initial

/-- Preserve the new fields from the actual restart time onwards.
The overlap length can be arbitrarily short. -/
theorem paste {H : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hr : r < H) (hT : 0 < T)
    (sol : Solves i ν a v q H) (arc : Piece i ν s T u p)
    (same : ∀ t ∈ Ico s r, (u t,p t) = (v t,q t)) :
    ∃ U P, Solves i ν a U P T ∧ ∀ t : ℝ, s ≤ t → U t = u t := by
  let U := fun t => if t < s then v t else u t
  let P := fun t => if t < s then q t else p t
  have before (t : ℝ) (ht : t < r) : (U t,P t) = (v t,q t) := by
    by_cases h : t < s
    · simp [U,P,h]
    · simpa only [U,P,if_neg h] using same t ⟨le_of_not_gt h,ht⟩
  have later (t : ℝ) (ht : s ≤ t) : U t = u t := if_neg (not_lt_of_ge ht)
  have tail (t : ℝ) (ht : t ∈ tailSet s T) : s ≤ t := by
    rcases ht.2.1 with h|h
    · exact h.le.trans ht.1
    · exact h.le
  have left : Piece i ν 0 r U P :=
    (piece_below (hs.trans_lt hsr) hr sol).replace
      (fun t ht => congrArg Prod.fst (before t ht.2.2))
      (fun t ht => congrArg Prod.snd (before t ht.2.2))
  have right : Piece i ν s T U P :=
    arc.replace (fun t ht => later _ (tail t ht))
      (fun t ht => if_neg (not_lt_of_ge (tail t ht)))
  have init : U 0 = initial i a :=
    (congrArg Prod.fst (before 0 (hs.trans_lt hsr))).trans (start_value sol)
  exact ⟨U,P,Piece.launch hT init (Piece.join hsr left right),later⟩

end MMSMPhysical.LocalNative
end
