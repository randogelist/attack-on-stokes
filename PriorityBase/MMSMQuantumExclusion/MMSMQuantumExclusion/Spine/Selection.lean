import MMSMQuantumExclusion.Spine.Action

/-!
BX43. Glue the exact finite-window readouts. No measure is used in the
construction. The only required uniqueness is on overlapping time windows.
-/

noncomputable section
open MeasureTheory Set BTierLeanTreeMirror
set_option autoImplicit false

namespace MMSMQuantumExclusion

universe u v w

abbrev Time := {t : ℝ // 0 ≤ t}

def OnWindow (n : ℕ) (t : Time) : Prop := t.val ≤ ((n + 1 : ℕ) : ℝ)

theorem covered (t : Time) : ∃ n, OnWindow n t := by
  obtain ⟨n, hn⟩ := exists_nat_gt t.val
  exact ⟨n, hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))⟩

/-- Finite physical charts. Only the values of decode inside the window
are used. Representatives can differ outside the indicated time interval. -/
structure Charts {D : Type u} (U : Evolution D) where
  W : MMSM.Windows.{u,v} D
  State : Type w
  decode : ∀ n, W.Witness n → Time → State
  sound : ∀ n (z : W.Witness n), W.trace n z ∈ U.survives n
  center : ∀ n (a : D), a ∈ U.survives n → W.Witness n
  read_center : ∀ n a h, W.trace n (center n a h) = a
  overlap : ∀ m n (x : W.Witness m) (y : W.Witness n),
    W.trace m x = W.trace n y → ∀ t, OnWindow m t → OnWindow n t →
      decode m x t = decode n y t

namespace Charts

variable {D : Type u} {U : Evolution D} (C : Charts.{u,v,w} U)

/-- A global witness keeps its finite witnesses and a single decoded path. -/
structure Global where
  initial : D
  slab : ∀ n, C.W.Witness n
  trace_eq : ∀ n, C.W.trace n (slab n) = initial
  path : Time → C.State
  matches_on : ∀ n t, OnWindow n t → path t = C.decode n (slab n) t

def glue (a : D) (s : ∀ n, C.W.Witness n)
    (hs : ∀ n, C.W.trace n (s n) = a) : C.Global where
  initial := a
  slab := s
  trace_eq := hs
  path := fun t => C.decode (Classical.choose (covered t)) (s (Classical.choose (covered t))) t
  matches_on := by
    intro n t ht
    let k := Classical.choose (covered t)
    exact C.overlap k n (s k) (s n) ((hs k).trans (hs n).symm) t
      (Classical.choose_spec (covered t)) ht

theorem path_unique (x y : C.Global) (he : x.initial = y.initial) :
    x.path = y.path := by
  funext t
  obtain ⟨n, hn⟩ := covered t
  rw [x.matches_on n t hn, y.matches_on n t hn]
  exact C.overlap n n _ _ ((x.trace_eq n).trans (he.trans (y.trace_eq n).symm)) t hn hn

def model : MMSM.Model.{u, max u v w} D where
  Witness := C.Global
  trace := fun x => x.initial
  regular := U.regular

def liftRegular (a : D) (ha : a ∈ U.regular) : C.Global :=
  C.glue a (fun n => C.center n a ((U.regular_iff_windows a).mp ha n))
    (fun n => C.read_center n a ((U.regular_iff_windows a).mp ha n))

theorem read_lift (a : D) (ha : a ∈ U.regular) :
    C.model.trace (C.liftRegular a ha) = a := rfl

theorem finite_image (n : ℕ) : C.W.admitted n = U.survives n := by
  ext a
  change (∃ z, C.W.trace n z = a) ↔ _
  constructor
  · rintro ⟨z, rfl⟩
    exact C.sound n z
  · intro ha
    exact ⟨C.center n a ha, C.read_center n a ha⟩

theorem readout_sound : C.model.admitted ⊆ U.regular := by
  intro a ha
  change ∃ z : C.Global, z.initial = a at ha
  obtain ⟨z, rfl⟩ := ha
  apply (U.regular_iff_windows z.initial).mpr
  intro n
  rw [← z.trace_eq n]
  exact C.sound n (z.slab n)

theorem image : C.model.admitted = U.regular := by
  apply Set.Subset.antisymm C.readout_sound
  intro a ha
  exact ⟨C.liftRegular a ha, C.read_lift a ha⟩

theorem realizes : C.W.Realizes C.model := by
  change C.model.admitted = C.W.allAdmitted
  rw [C.image]
  ext a
  rw [U.regular_iff_windows a, C.W.mem_allAdmitted_iff a]
  exact forall_congr' fun n => by rw [C.finite_image n]

theorem empty_gap : C.model.regular \ C.model.admitted = ∅ := by
  change U.regular \ C.model.admitted = ∅
  rw [C.image, Set.sdiff_self]

theorem measurable_image [MeasurableSpace D]
    (h : ∀ n, MeasurableSet (U.survives n)) : MeasurableSet C.model.admitted := by
  have he : U.regular = ⋂ n, U.survives n := by
    ext a
    rw [Set.mem_iInter, U.regular_iff_windows a]
  rw [C.image, he]
  exact MeasurableSet.iInter h

end Charts
end MMSMQuantumExclusion
end
