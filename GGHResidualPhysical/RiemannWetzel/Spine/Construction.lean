import RiemannWetzel.Spine.Cardinal
import RiemannWetzel.Spine.Growth
import RiemannWetzel.Spine.Identify
import RiemannWetzel.Spine.Multiplicity
import RiemannWetzel.Spine.Choices
import RiemannWetzel.Spine.Mask

/-!
BX01–12. A product family under explicit analytic inputs.
The root uses a single support. Support classification is a separate application.
-/
noncomputable section
namespace RiemannWetzel
open Set
set_option autoImplicit false

theorem bx01 :
    Differentiable ℂ xi ∧ RealEven xi ∧ (∀ x : ℝ, 0 < (xi (x : ℂ)).re) ∧
      (∀ s : ℂ, xi s = 0 → 0 < s.re ∧ s.re < 1) ∧ FiniteBands xi ∧ OrderOne xi :=
  ⟨xi_differentiable, xi_realEven, xi_real_pos, fun _ h => xi_zero_strip h,
    xi_finiteBands, Spectrum.xi_orderOne xi_ray_growth⟩

theorem bx02 {ι : Type*} {f : Fn} {w : ι → ℂ} {k : ℕ} {C : ℂ}
    (hc : Differentiable ℂ f) (hn : f ≠ 0) (he : RealEven f)
    (hf : AffinePairedExpansion f w k C) (z : ℂ) :
    f (half + z) = C * z ^ (2 * k) * pairedFactors w z :=
  centered_product hc.continuous hn he.1 hf z

namespace Spectrum
variable {D : Spectrum} {b : Config} {U : Set ℝ}

theorem bx04 (hb : D.Box b) :
    Differentiable ℂ (D.curve b) ∧ D.curve b ≠ 0 ∧ RealEven (D.curve b) ∧
      OnLine (D.curve b) ∧ FiniteBands (D.curve b) ∧ D.Reads (D.curve b) b :=
  ⟨D.bx04_entire hb, D.bx04_nonzero hb, D.bx04_symmetry hb,
    D.bx04_line hb, D.bx04_bands hb, curve_reads hb⟩

theorem admissible (hg : XiRayGrowth) (hx : D.XiExpansion) (hb : D.Box b) :
    Admissible (D.curve b) := by
  obtain ⟨hd,hn,hs,hl,hf,hr⟩ := bx04 hb
  have hnrm := bx06 hx hb
  exact ⟨hd, hn, curve_orderOne hb hg hnrm, hs, hl, hf, bx05 (bx03 hx) hb hr, hnrm⟩

theorem confined (hg : XiRayGrowth) (hx : D.XiExpansion) (hb : D.allowed U b) :
    Confined U (D.curve b) :=
  ⟨admissible hg hx (allowed_box hb),
    fun _ ht hout => confined_counts (bx03 hx) hb (curve_reads (allowed_box hb)) ht hout⟩

theorem ref_exact (hg : XiRayGrowth) (hx : D.XiExpansion) : Exact D.ref :=
  ⟨admissible hg hx D.base_box, ref_counts (bx03 hx) (curve_reads D.base_box)⟩

theorem many (hg : XiRayGrowth) (hx : D.XiExpansion) (hu : (J U).Nonempty) :
    ∃ F : ℝ → Fn, Function.Injective F ∧ ∀ t, Confined U (F t) := by
  obtain ⟨_,tag,ht,_⟩ := free_coordinate (bx03 hx) hu
  choose B hB htag using ht
  refine ⟨fun t => D.curve (B t), ?_, fun t => confined hg hx (hB t)⟩
  intro t u he
  exact (htag t).symm.trans ((congrArg tag he).trans (htag u))

theorem rich_confined (hg : XiRayGrowth) (hx : D.XiExpansion) (hu : (J U).Nonempty)
    (hb : LocalBlock (D.allowed U) D.curve) : Rich (Confined U) :=
  bx09 (block_data (bx03 hx) hu hb) (fun _ h => confined hg hx h)

def Blocks (D : Spectrum) : Prop :=
  ∀ U : Set ℝ, (D.active U).Infinite → LocalBlock (D.allowed U) D.curve

theorem jet_family (hg : XiRayGrowth) (hx : D.XiExpansion) (hb : D.Blocks)
    (hc : CH) (hu : (J U).Infinite) : RWjet U :=
  bx10 (rich_confined hg hx hu.nonempty (hb U (active_inf (bx03 hx) hu))) hc

end Spectrum

/-- This implication has no assumptions about a zero table, interpolation or growth. -/
theorem ch_of_riemann_wetzel (h : RIEMANN_WETZEL_HYPOTHESIS) : CH :=
  bx11 (P := Admissible) (fun _ hf => hf.entire) h

/-- The extra jet conclusion is retained for BX18. -/
theorem jets_of_ch {D : Spectrum} (hg : XiRayGrowth) (hx : D.XiExpansion)
    (hb : LocalBlock (D.allowed univ) D.curve) (hc : CH) : RWjet univ :=
  bx10 (Spectrum.rich_confined hg hx
    (Spectrum.all_heights_infinite (Spectrum.bx03 hx)).nonempty hb) hc

theorem bx12 {D : Spectrum} (hx : D.XiExpansion)
    (hb : LocalBlock (D.allowed univ) D.curve) : CH ↔ RIEMANN_WETZEL_HYPOTHESIS :=
  ⟨fun hc => rw_univ.mp (jet_to_wetzel (jets_of_ch xi_ray_growth hx hb hc)),
    ch_of_riemann_wetzel⟩

end RiemannWetzel
end
