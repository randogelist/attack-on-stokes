import Spine.Bridges.RetardedResponse
namespace AttackOnStokes.Bridges.NormalizedResponse

open MeasureTheory Set FourierTrace StokesSpectrum GraphData RetardedResponse
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

def symmetrize {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] V) :=
  (1/2:ℝ) • (B+B.flip)

theorem symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] V) (x y : V) :
    symmetrize B x y = symmetrize B y x := by
  change (1/2:ℝ) • (B x y+B y x)=(1/2:ℝ) • (B y x+B x y)
  rw [add_comm (B x y)]

def scale (ν : ℝ) := (Real.sqrt ν)⁻¹
def kappa (ν D c : ℝ) := D * scale ν * c^2
def gain (κ R : ℝ) := 2*∑ j ∈ Finset.range (TimePartition.cells κ R+1), (1+4*κ*R)^j

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
variable {b : Bool} {T ν c : ℝ} {hT : 0 < T} {hν : 0 < ν}
variable (Q : Bounded M b hT hν c) (hc : 0 ≤ c) (B : H M →L[ℝ] H M →L[ℝ] H M)

/-- Actual unweighted forcing, bilinear in the physical graph coordinates. -/
def force : Data M T →L[ℝ] Data M T →L[ℝ] F M T :=
  let E := embedding M Q hc
  (B.holderL (volume.restrict (Icc 0 T)) 4 4 2).bilinearComp E E

theorem force_ae (u v : Data M T) :
    (force M Q hc B u v : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)] fun t =>
      B (mid M (b:=b) (hT:=hT) (hν:=hν) u t) (mid M (b:=b) (hT:=hT) (hν:=hν) v t) := by
  let E := embedding M Q hc
  filter_upwards [B.coeFn_holder (r:=2) (E u) (E v),embedding_ae M Q hc u,embedding_ae M Q hc v] with t hp hu hv
  exact hp.trans (congrArg₂ (fun x y : H M => B x y) hu hv)

theorem force_symm (hs : ∀ x y, B x y=B y x) (u v : Data M T) : force M Q hc B u v = force M Q hc B v u := by
  apply Lp.ext
  filter_upwards [force_ae M Q hc B u v,force_ae M Q hc B v u] with t h1 h2
  exact h1.trans ((hs _ _).trans h2.symm)

private theorem pair_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r a : ℝ) (f : Y) : WithLp.toLp 2 ((0:X),(r*a) • f) = r • WithLp.toLp 2 ((0:X),a • f) :=
  WithLp.ofLp_injective 2 (congrArg₂ Prod.mk (smul_zero r).symm (mul_smul r a f))

theorem response_smul (a r : ℝ) (u v : Data M T) :
    response M Q hc B (r*a) u v = r • response M Q hc B a u v := pair_smul (X:=H M) r a (force M Q hc B u v)

abbrev duhamel := response M Q hc B (-scale ν)
abbrev signedStokes := response M Q hc B (scale ν)
abbrev K := response M Q hc B (2*(-scale ν))
def linear (u : Data M T) := ContinuousLinearMap.id ℝ (Data M T) - K M Q hc B u

theorem sign (u v : Data M T) : duhamel M Q hc B u v = -signedStokes M Q hc B u v := by
  simpa only [neg_one_mul,neg_one_smul] using response_smul M Q hc B (scale ν) (-1) u v

theorem linear_eq (u v : Data M T) : linear M Q hc B u v = v - (2:ℝ) • duhamel M Q hc B u v := by
  exact congrArg (fun z : Data M T => v-z) (response_smul M Q hc B (-scale ν) 2 u v)

variable {D : ℝ} (hB : spatialNorm B ≤ D)
include hB

theorem duhamel_bound (u v : Data M T) : ‖duhamel M Q hc B u v‖ ≤ kappa ν D c * ‖u‖ * ‖v‖ := by
  have H := RetardedResponse.global M Q hc B (-scale ν) u v
  have hn : ‖-scale ν‖ = scale ν := (norm_neg _).trans (Real.norm_of_nonneg (show 0 ≤ scale ν from inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have L := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (Real.sqrt_nonneg ν))
  apply H.trans
  rw [hn]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (L.trans_eq (mul_comm _ _)) (sq_nonneg c)) (norm_nonneg u)) (norm_nonneg v)

private theorem existInv (u : Data M T) {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖≤R) :
    ∃ V : Data M T →L[ℝ] Data M T, (∀ x, linear M Q hc B u (V x)=x) ∧ (∀ x, V (linear M Q hc B u x)=x) ∧
      ‖V‖ ≤ gain (kappa ν D c) R := by
  have hscale : 0 ≤ scale ν := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hk : (‖(2:ℝ)*(-scale ν)‖*D)*c^2 = 2*kappa ν D c := by
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),norm_neg,Real.norm_of_nonneg hscale]
    unfold kappa; ring
  exact RetardedResponse.inverse_le M Q hc B (2*(-scale ν)) hB hk hR u hu

/-- A single inverse at each u; its definition is independent of the graph
ball subsequently used to bound it. -/
def inv (u : Data M T) : Data M T →L[ℝ] Data M T := (existInv M Q hc B hB u (norm_nonneg u) le_rfl).choose

theorem inverse_laws (u v : Data M T) : linear M Q hc B u (inv M Q hc B hB u v)=v ∧ inv M Q hc B hB u (linear M Q hc B u v)=v :=
  ⟨(existInv M Q hc B hB u (norm_nonneg u) le_rfl).choose_spec.1 v,
    (existInv M Q hc B hB u (norm_nonneg u) le_rfl).choose_spec.2.1 v⟩

theorem ball_bound {R : ℝ} (hR : 0 ≤ R) (u : Data M T) (hu : ‖u‖≤R) : ‖inv M Q hc B hB u‖ ≤ gain (kappa ν D c) R := by
  obtain ⟨V,hr,_,h⟩ := existInv M Q hc B hB u hR hu
  have eq : inv M Q hc B hB u=V := by
    ext x
    exact (congrArg (inv M Q hc B hB u) (hr x).symm).trans (inverse_laws M Q hc B hB u (V x)).2
  exact (congrArg norm eq).le.trans h

#print axioms force
#print axioms inverse_laws
#print axioms ball_bound
end
end AttackOnStokes.Bridges.NormalizedResponse
