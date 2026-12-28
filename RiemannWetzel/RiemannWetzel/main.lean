import RiemannWetzel.Spine.Support
import RiemannWetzel.Spine.Resolvent
import RiemannWetzel.Spine.Replacement
import RiemannWetzel.Spine.XiExpansion
import RiemannWetzel.Spine.LocalJet

/-!
Riemann–Wetzel. Unconditional construction candidate, PreLean r1.
The r6 implications below are reused. The new proofs at the end instantiate
them with one and the same spectrum. Native verification is pending.
-/
noncomputable section
namespace RiemannWetzel
open Set
set_option autoImplicit false

def RW00 : Prop := CH ↔ RIEMANN_WETZEL_HYPOTHESIS

theorem riemann_wetzel_of_ch {D : Spectrum} (hx : D.XiExpansion)
    (hm : D.HasMasks univ) (hc : CH) : RIEMANN_WETZEL_HYPOTHESIS :=
  (bx12 hx (Spectrum.localBlock_of_masks hm)).mp hc

/-- Conditional reduction. The construction is supplied by the final section. -/
theorem ch_iff_riemann_wetzel {D : Spectrum} (hx : D.XiExpansion)
    (hm : D.HasMasks univ) : CH ↔ RIEMANN_WETZEL_HYPOTHESIS :=
  ⟨riemann_wetzel_of_ch hx hm, ch_of_riemann_wetzel⟩

theorem rw00_of_construction (h : ∃ D : Spectrum, D.XiExpansion ∧ D.HasMasks univ) :
    RW00 := by
  obtain ⟨D,hx,hm⟩ := h
  exact ch_iff_riemann_wetzel hx hm

theorem bx17_criterion {D : Spectrum} (hx : D.XiExpansion) (hm : D.HasMasks univ)
    (hp : BX17Input) : CH ↔ Wetzel ResolventClass :=
  (ch_iff_riemann_wetzel hx hm).trans (bx17_wetzel hp)

/-- One family, one exceptional set per point and countably many finite jets.
At the very same point there are uncountably many full Taylor sequences. -/
theorem bx18 {D : Spectrum} (hx : D.XiExpansion) (hm : D.HasMasks univ)
    (hc : CH) :
    ∃ S : Set Fn, ¬ S.Countable ∧ (∀ f ∈ S, Admissible f) ∧ PC S ∧ Jets S ∧
      ∀ z : ℂ, (∀ d : ℕ,
        ((fun f : Fn => fun i : Fin (d+1) => iteratedDeriv i.val f z) '' S).Countable) ∧
        ¬ ((fun f : Fn => fun k : ℕ => iteratedDeriv k f z) '' S).Countable := by
  obtain ⟨S,hu,hs,hpc,hj⟩ := jets_of_ch xi_ray_growth hx (Spectrum.localBlock_of_masks hm) hc
  have he : ∀ f ∈ S, Differentiable ℂ f := fun f hf => (hs f hf).1.entire
  refine ⟨S,hu,fun f hf => (hs f hf).1,hpc,hj,?_⟩
  intro z
  exact ⟨bx18_finite hj z, fun h => hu ((bx18_full he z).mp h)⟩

/-- Both requirements for BX12 hold for a single enumerated ξ divisor. -/
theorem xiExpansion_localBlock :
    ∃ D : Spectrum, D.XiExpansion ∧ LocalBlock (D.allowed univ) D.curve := by
  obtain ⟨D,hx⟩ := XiZeros.exists_xiExpansion
  exact ⟨D, hx, Spectrum.localBlock_univ hx⟩

/-- The mask version also supplies the hypotheses of the original r6 interface. -/
theorem xiExpansion_hasMasks :
    ∃ D : Spectrum, D.XiExpansion ∧ D.HasMasks univ := by
  obtain ⟨D,hx⟩ := XiZeros.exists_xiExpansion
  exact ⟨D, hx, Spectrum.hasMasks_univ hx⟩

theorem ch_iff_riemann_wetzel_unconditional : CH ↔ RIEMANN_WETZEL_HYPOTHESIS := by
  obtain ⟨D,hx,hb⟩ := xiExpansion_localBlock
  exact bx12 hx hb

theorem rw00_unconditional : RW00 :=
  rw00_of_construction xiExpansion_hasMasks

theorem bx18_of_ch (hc : CH) :
    ∃ S : Set Fn, ¬ S.Countable ∧ (∀ f ∈ S, Admissible f) ∧ PC S ∧ Jets S ∧
      ∀ z : ℂ, (∀ d : ℕ,
        ((fun f : Fn => fun i : Fin (d+1) => iteratedDeriv i.val f z) '' S).Countable) ∧
        ¬ ((fun f : Fn => fun k : ℕ => iteratedDeriv k f z) '' S).Countable := by
  obtain ⟨D,hx,hm⟩ := xiExpansion_hasMasks
  exact bx18 hx hm hc

end RiemannWetzel
end
