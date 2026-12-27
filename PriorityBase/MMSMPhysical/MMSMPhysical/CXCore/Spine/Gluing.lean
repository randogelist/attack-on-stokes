import MMSMPhysical.CXCore.Spine.Front

/-!
P02. Construct a common representative from individual finite solutions.
The uniqueness assumption compares two normalized solutions on the same
finite horizon. Overlap, compatibility and maximality are consequences.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- The native periodic equation already fixes the mean of the pressure. -/
def Gauge : ∀ i : MMSM.Case, (ℝ → ScalarField i) → ℝ → Prop
  | (_, .torus), _, _ => True
  | (d, .wholeSpace), p, H =>
      ∀ t ∈ Ico (0 : ℝ) H, MemLp (show Euclidean.Space d.val → ℝ from p t) 2 volume

/-- Each estimate concerns only one solution on one finite interval. -/
def LocalBound : ∀ i : MMSM.Case, (ℝ → SpaceField i) → ℝ → Prop
  | (d, .torus), u, H =>
      Physical.CompactWindowBounds (fun t => Physical.charge (d := d.val) (u t))
        (ENNReal.ofReal H)
  | (d, .wholeSpace), u, H =>
      ∀ t ∈ Ico (0 : ℝ) H,
        (∫⁻ x : Euclidean.Space d.val, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤
        (∫⁻ x : Euclidean.Space d.val, ENNReal.ofReal (‖u 0 x‖ ^ 2))

/-- The existence field asks only for some positive finite time. Normalizing
a competing pressure must preserve the velocity and the entire time interval. -/
structure LocalTheory : Prop where
  exists_local : ∀ i ν a, ∃ H : ℝ, 0 < H ∧ ∃ u p, Solves i ν a u p H
  normalize : ∀ i ν a (H : ℝ), 0 < H → ∀ u p, Solves i ν a u p H →
    ∃ q, Solves i ν a u q H ∧ Gauge i q H
  unique : ∀ i ν a (H : ℝ), 0 < H → ∀ u p v q,
    Solves i ν a u p H → Gauge i p H → Solves i ν a v q H → Gauge i q H →
    ∀ t ∈ Ico (0 : ℝ) H, u t = v t ∧ p t = q t
  bound : ∀ i ν a (H : ℝ), 0 < H → ∀ u p, Solves i ν a u p H → Gauge i p H →
    LocalBound i u H

private theorem mem_interval {T t : ℝ} (hT : 0 < T)
    (ht : Euclidean.Active (ENNReal.ofReal T) t) : t ∈ Ico (0 : ℝ) T :=
  ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff hT).mp ht.2⟩

/-- Agreement on a half-open interval gives agreement of the right derivatives
even at zero. No choice of a negative-time extension enters this step. -/
private theorem time_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} {t T : ℝ} (ht : t ∈ Ico (0 : ℝ) T)
    (he : ∀ s ∈ Ico (0 : ℝ) T, u s = v s) :
    derivWithin u (Ici 0) t = derivWithin v (Ici 0) t := by
  have h : u =ᶠ[𝓝[Ici 0] t] v := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs hl
    exact he s ⟨hs, hl⟩
  exact h.derivWithin_eq_of_mem ht.1

private theorem periodic_local {d : ℕ} {ν T H : ℝ} {a : Physical.Field d}
    {u v : Physical.Velocity d} {p q : Periodic.Pressure d}
    (sol : Periodic.ClassicalOn ν a v q H) (hT : 0 < T) (hle : T ≤ H)
    (hu : ∀ t ∈ Ico (0 : ℝ) T, u t = v t) (hp : ∀ t ∈ Ico (0 : ℝ) T, p t = q t) :
    Periodic.ClassicalOn ν a u p T := by
  have inc (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : t ∈ Ico (0 : ℝ) H :=
    ⟨ht.1, ht.2.trans_le hle⟩
  refine ⟨(hu 0 ⟨le_rfl, hT⟩).trans sol.initial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply sol.smooth_velocity.congr_mono
    · intro z hz
      exact congrFun (hu z.1 hz.1) (Periodic.quotientPoint z.2)
    · intro z hz
      exact ⟨inc z.1 hz.1, hz.2⟩
  · apply sol.smooth_pressure.congr_mono
    · intro z hz
      exact congrFun (hp z.1 hz.1) (Periodic.quotientPoint z.2)
    · intro z hz
      exact ⟨inc z.1 hz.1, hz.2⟩
  · intro t ht x j
    have hd : derivWithin (fun s : ℝ => u s x j) (Ici 0) t =
        derivWithin (fun s : ℝ => v s x j) (Ici 0) t := by
      apply time_local ht
      intro s hs
      exact congrArg (fun w : Physical.Field d => w x j) (hu s hs)
    rw [hd, hu t ht, hp t ht]
    exact sol.equation t (inc t ht) x j
  · intro t ht
    rw [hu t ht]
    exact sol.solenoidal t (inc t ht)
  · intro t ht
    rw [hu t ht]
    exact sol.mean_zero t (inc t ht)
  · intro t ht
    rw [hp t ht]
    exact sol.pressure_mean_zero t (inc t ht)

private theorem whole_local {d : ℕ} {ν T H : ℝ} {a : Euclidean.Datum d}
    {u v : Euclidean.Velocity d} {p q : Euclidean.Pressure d}
    (sol : Euclidean.Evolution ν a v q (ENNReal.ofReal H)) (hT : 0 < T) (hle : T ≤ H)
    (hu : ∀ t ∈ Ico (0 : ℝ) T, u t = v t) (hp : ∀ t ∈ Ico (0 : ℝ) T, p t = q t) :
    Euclidean.Evolution ν a u p (ENNReal.ofReal T) := by
  have inc (t : ℝ) (ht : Euclidean.Active (ENNReal.ofReal T) t) :
      Euclidean.Active (ENNReal.ofReal H) t :=
    ⟨ht.1, ht.2.trans_le (ENNReal.ofReal_le_ofReal hle)⟩
  refine ⟨ENNReal.ofReal_pos.mpr hT, ?_, ?_, (hu 0 ⟨le_rfl, hT⟩).trans sol.initial,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply sol.velocity_smooth.congr_mono
    · intro z hz
      exact congrFun (hu z.1 (mem_interval hT hz)) z.2
    · intro z hz
      exact inc z.1 hz
  · apply sol.pressure_smooth.congr_mono
    · intro z hz
      exact congrFun (hp z.1 (mem_interval hT hz)) z.2
    · intro z hz
      exact inc z.1 hz
  · intro t ht
    rw [hu t (mem_interval hT ht)]
    exact sol.solenoidal t (inc t ht)
  · intro t ht x
    have hmem := mem_interval hT ht
    have hd : derivWithin (fun s : ℝ => u s x) (Ici 0) t =
        derivWithin (fun s : ℝ => v s x) (Ici 0) t := by
      apply time_local hmem
      intro s hs
      exact congrFun (hu s hs) x
    rw [hd, hu t hmem, hp t hmem]
    exact sol.equation t (inc t ht) x
  · intro t ht
    rw [hu t (mem_interval hT ht)]
    exact sol.finite_slices t (inc t ht)
  · intro m b hb hl
    obtain ⟨K, hK, bound⟩ :=
      sol.sobolev_windows m b hb (hl.trans_le (ENNReal.ofReal_le_ofReal hle))
    refine ⟨K, hK, ?_⟩
    intro t ht
    have htT : t ∈ Ico (0 : ℝ) T :=
      ⟨ht.1, ht.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hT).mp hl)⟩
    change Euclidean.fieldMoment m (u t) ≤ K
    rw [hu t htT]
    exact bound t ht
  · obtain ⟨B, bound⟩ := sol.energy_bound
    refine ⟨B, ?_⟩
    intro t ht
    rw [hu t (mem_interval hT ht)]
    exact bound t (inc t ht)

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {a : Data i} {T H : ℝ}
  {u v : ℝ → SpaceField i} {p q : ℝ → ScalarField i}

theorem solves_congr_mono (sol : Solves i ν a v q H) (hT : 0 < T) (hle : T ≤ H)
    (hu : ∀ t ∈ Ico (0 : ℝ) T, u t = v t) (hp : ∀ t ∈ Ico (0 : ℝ) T, p t = q t) :
    Solves i ν a u p T := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact periodic_local sol hT hle hu hp
  | wholeSpace => exact whole_local sol hT hle hu hp

theorem gauge_congr_mono (g : Gauge i q H) (hle : T ≤ H)
    (hp : ∀ t ∈ Ico (0 : ℝ) T, p t = q t) : Gauge i p T := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact True.intro
  | wholeSpace =>
    intro t ht
    rw [hp t ht]
    exact g t ⟨ht.1, ht.2.trans_le hle⟩

namespace LocalTheory

theorem overlap (L : LocalTheory) (hT : 0 < T) (hH : 0 < H)
    (su : Solves i ν a u p T) (gp : Gauge i p T)
    (sv : Solves i ν a v q H) (gq : Gauge i q H)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) (ht' : t < H) :
    u t = v t ∧ p t = q t := by
  have hm := lt_min hT hH
  exact L.unique i ν a (min T H) hm u p v q
    (solves_congr_mono su hm (min_le_left _ _) (fun _ _ => rfl) (fun _ _ => rfl))
    (gauge_congr_mono gp (min_le_left _ _) (fun _ _ => rfl))
    (solves_congr_mono sv hm (min_le_right _ _) (fun _ _ => rfl) (fun _ _ => rfl))
    (gauge_congr_mono gq (min_le_right _ _) (fun _ _ => rfl))
    t ⟨ht.1, lt_min ht.2 ht'⟩

theorem initial (L : LocalTheory) (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :
    Nonempty (Window i ν a) := by
  obtain ⟨H, hH, sol⟩ := L.exists_local i ν a
  exact ⟨⟨H, hH, sol⟩⟩

/-- Pick a finite interval covering the requested time if any such interval
exists. Outside the union its values are irrelevant. -/
private theorem covering (L : LocalTheory) (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data i) (t : ℝ) :
    ∃ I : Window i ν a, ∀ J : Window i ν a, t < J.val → t < I.val := by
  by_cases h : ∃ I : Window i ν a, t < I.val
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, fun _ _ => hI⟩
  · obtain ⟨I⟩ := L.initial i ν a
    exact ⟨I, fun J hJ => False.elim (h ⟨J, hJ⟩)⟩

private theorem normalized (L : LocalTheory) (I : Window i ν a) :
    ∃ z : (ℝ → SpaceField i) × (ℝ → ScalarField i),
      Solves i ν a z.1 z.2 I.val ∧ Gauge i z.2 I.val := by
  obtain ⟨v, p, sol⟩ := I.property.2
  obtain ⟨q, sq, gq⟩ := L.normalize i ν a I.val I.property.1 v p sol
  exact ⟨(v, q), sq, gq⟩

private def pick (L : LocalTheory) (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data i) (t : ℝ) : (ℝ → SpaceField i) × (ℝ → ScalarField i) :=
  Classical.choose (L.normalized (Classical.choose (L.covering i ν a t)))

def velocity (L : LocalTheory) (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i)
    (t : ℝ) : SpaceField i := (L.pick i ν a t).1 t

def pressure (L : LocalTheory) (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i)
    (t : ℝ) : ScalarField i := (L.pick i ν a t).2 t

/-- The chosen slices agree with every normalized competitor wherever it
exists. Thus the use of choice creates no joins inside a physical interval. -/
theorem agrees (L : LocalTheory) (hH : 0 < H) (sv : Solves i ν a v q H)
    (gq : Gauge i q H) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) :
    L.velocity i ν a t = v t ∧ L.pressure i ν a t = q t := by
  let I := Classical.choose (L.covering i ν a t)
  have hI : t < I.val :=
    Classical.choose_spec (L.covering i ν a t) ⟨H, hH, v, q, sv⟩ ht.2
  have hsol := Classical.choose_spec (L.normalized I)
  exact L.overlap I.property.1 hH hsol.1 hsol.2 sv gq (t := t) ⟨ht.1, hI⟩ ht.2

/-- An arbitrary native competitor has the same velocity, even if its
pressure was never normalized. -/
theorem velocity_eq (L : LocalTheory) (hH : 0 < H) (sv : Solves i ν a v q H)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) : L.velocity i ν a t = v t := by
  obtain ⟨p, sp, gp⟩ := L.normalize i ν a H hH v q sv
  exact (L.agrees hH sp gp t ht).1

theorem on_window (L : LocalTheory) (I : Window i ν a) :
    Solves i ν a (L.velocity i ν a) (L.pressure i ν a) I.val ∧
      Gauge i (L.pressure i ν a) I.val := by
  obtain ⟨z, sol, g⟩ := L.normalized I
  have eq := L.agrees I.property.1 sol g
  exact ⟨solves_congr_mono sol I.property.1 le_rfl (fun t ht => (eq t ht).1)
      (fun t ht => (eq t ht).2),
    gauge_congr_mono g le_rfl (fun t ht => (eq t ht).2)⟩

theorem bounds (L : LocalTheory) (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :
    WindowBounds i ν a (L.velocity i ν a) (L.pressure i ν a) := by
  have each (I : Window i ν a) : LocalBound i (L.velocity i ν a) I.val :=
    L.bound i ν a I.val I.property.1 _ _ (L.on_window I).1 (L.on_window I).2
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact fun I => each I
  | wholeSpace =>
    refine ⟨?_, ?_⟩
    · intro I t ht
      exact (L.on_window I).2 t (mem_interval I.property.1 ht)
    · obtain ⟨I⟩ := L.initial (d, .wholeSpace) ν a
      have sol : Euclidean.Evolution ν.val (wholeInput (d := d.val) a)
          (L.velocity (d, .wholeSpace) ν a) (L.pressure (d, .wholeSpace) ν a)
          (ENNReal.ofReal I.val) := (L.on_window I).1
      obtain ⟨B, hb⟩ := sol.energy_bound
      have hzero := hb 0 ⟨le_rfl, by rw [ENNReal.ofReal_zero]; exact sol.positive⟩
      refine ⟨B, ?_⟩
      intro J t ht
      exact le_trans (each J t (mem_interval J.property.1 ht)) hzero

/-- No input velocity or pressure has to be chosen consistently across
different horizons. The resulting family is ready for the supremum construction. -/
def windows (L : LocalTheory) : Windows where
  velocity := L.velocity
  pressure := L.pressure
  initial := L.initial
  compatible := fun _ _ _ I _ hT hle =>
    solves_congr_mono (L.on_window I).1 hT hle (fun _ _ => rfl) (fun _ _ => rfl)
  bounds := L.bounds

end LocalTheory
end MMSMPhysical.CXCore
end
