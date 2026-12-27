import MMSMPhysical.Spine.Flow
import MMSMPhysical.Spine.Quadratic

/-! MM05–06. The graph lives on one finite Stokes window. Analytic inputs
are the coordinates, inverse differential, encoding of a smooth prefix and
extension of a graph hit. Openness, uniqueness and the original readout
are consequences. -/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion Set
set_option autoImplicit false

namespace MMSMPhysical

structure WindowSpace where
  X : Type
  [add : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [complete : CompleteSpace X]

attribute [instance] WindowSpace.add WindowSpace.space WindowSpace.complete

/-- BX25. E is the Stokes lift of the datum, Q is the bilinear response.
L v is the invertible differential of x ↦ x - Q x x at v. -/
structure Stokes (i : MMSM.Case) where
  B : WindowSpace
  E : Data i →L[ℝ] B.X
  Q : B.X →L[ℝ] B.X →L[ℝ] B.X
  L : B.X → (B.X ≃L[ℝ] B.X)
  linearization : ∀ v w, L v w = w - (Q v w + Q w v)
  read : B.X → Time → SpaceField i × ScalarField i

namespace Stokes

variable {i : MMSM.Case} (S : Stokes i)

def residual (x : S.B.X) : S.B.X := x - S.Q x x

def Hit (a : Data i) (x : S.B.X) : Prop := S.residual x = S.E a

theorem unique {a : Data i} {x y : S.B.X} (hx : S.Hit a x) (hy : S.Hit a y) :
    x = y := by
  unfold Hit at hx hy
  exact quadratic_injective S.Q S.L S.linearization (hx.trans hy.symm)

theorem open_range : IsOpen (range S.residual) := by
  have ho : IsOpenMap S.residual := quadratic_isOpenMap S.Q S.L S.linearization
  rw [← Set.image_univ]
  exact ho _ isOpen_univ

def correction (a : Data i) (v : S.B.X) : S.B.X :=
  (S.L v).symm (S.E a - S.residual v)

def gauge (a : Data i) (v : S.B.X) : ℝ :=
  4 * (‖(S.L v).symm.toContinuousLinearMap‖ * ‖S.Q‖) * ‖S.correction a v‖

theorem zero_correction {a : Data i} {v : S.B.X} (h : S.Hit a v) :
    S.correction a v = 0 := by
  unfold Hit at h
  rw [correction, h, sub_self, map_zero]

theorem strict {a : Data i} {v : S.B.X} (h : S.Hit a v) : S.gauge a v < 1 := by
  rw [gauge, S.zero_correction h, norm_zero, mul_zero]
  exact zero_lt_one

end Stokes

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {F : Flow i ν}

/-- The two physical obligations at a single window. The forward
direction asks for an independent solution on a longer interval.
The reverse direction encodes just the already existing smooth prefix. -/
def CalibratesGraph (F : Flow i ν) (n : ℕ) (S : Stokes i) : Prop :=
  (∀ a x, S.Hit a x → ExtendsPast i ν n a) ∧
  (∀ a, a ∈ F.evolution.survives n →
    ∃ x, S.Hit a x ∧ ∀ t, OnWindow n t → S.read x t = F.state a t)

structure Graphs (F : Flow i ν) where
  slab : ℕ → Stokes i
  calibration : ∀ n, CalibratesGraph F n (slab n)

namespace Graphs

variable (G : Graphs F)

def M4 : Prop :=
  ∀ n, CalibratesGraph F n (G.slab n)

def M3 : Prop :=
  ∀ n a x, (G.slab n).Hit a x →
    a ∈ F.evolution.survives n ∧
    ∀ t, OnWindow n t → (G.slab n).read x t = F.state a t

/-- Maximality gives strict survival. The midpoint identity then forces
the readout of ANY hit to be the native velocity and pressure. -/
theorem readout (h : G.M4) : G.M3 := by
  intro n a x hx
  have ha := F.extended_survives ((h n).1 a x hx)
  obtain ⟨y, hy, hread⟩ := (h n).2 a ha
  have he := (G.slab n).unique hx hy
  subst x
  exact ⟨ha, hread⟩

theorem m3_evidence : G.M3 := G.readout G.calibration

theorem survives_eq (n : ℕ) :
    F.evolution.survives n = (G.slab n).E ⁻¹' range (G.slab n).residual := by
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, _⟩ := (G.calibration n).2 a ha
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact (G.m3_evidence n a x hx).1

include G

theorem open_survival (n : ℕ) : IsOpen (F.evolution.survives n) := by
  rw [G.survives_eq n]
  exact (G.slab n).open_range.preimage (G.slab n).E.continuous

theorem measurable_survival (n : ℕ) : MeasurableSet (F.evolution.survives n) :=
  (G.open_survival n).measurableSet

end Graphs
end MMSMPhysical
end
