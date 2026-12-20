import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Formula

/-!
# WX-05. Transport the disk identity through a signed product

Clear every denominator first. A local identity of the two entire
products then identifies their orders at every point. Subtraction is
performed on summable families indexed by the same complex points.
No estimate on an inverse factor near a zero is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

namespace FullFormula

variable {f g : ℂ → ℂ}

theorem finite_order (hf : Differentiable ℂ f) (hn : f (evaluation 0) ≠ 0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  have ht : analyticOrderAt f (evaluation 0) ≠ ⊤ := by
    rw [(hf.analyticAt _).analyticOrderAt_eq_zero.mpr hn]
    simp
  exact ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ z) ht

theorem weights_mul (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hn : f (evaluation 0) ≠ 0) (hm : g (evaluation 0) ≠ 0) (j : ℕ) :
    orderWeight (f*g) j = fun z => orderWeight f j z + orderWeight g j z := by
  funext z
  simp only [orderWeight, analyticOrderNatAt_mul (hf.analyticAt z) (hg.analyticAt z)
    (finite_order hf hn z) (finite_order hg hm z), Nat.cast_add, add_mul]

theorem full_mul (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (j : ℕ)
    (hn : f (evaluation j) ≠ 0) (hm : g (evaluation j) ≠ 0) :
    fullAt (f*g) j = fullAt f j + fullAt g j := by
  exact congrArg Complex.re (logDeriv_mul (f := f) (g := g) (evaluation j) hn hm (hf _) (hg _))

theorem of_const {c : ℂ} (hc : c ≠ 0) : FullFormula (fun _ => c) := by
  refine ⟨differentiable_const _, fun _ => hc, fun j => ?_⟩
  have hz (z : ℂ) : analyticOrderAt (fun _ : ℂ => c) z = 0 :=
    (analyticAt_const (𝕜 := ℂ)).analyticOrderAt_eq_zero.mpr hc
  have he : orderWeight (fun _ => c) j = fun _ => 0 := by
    funext z
    simp [orderWeight, analyticOrderNatAt, hz]
  rw [he, fullAt, logDeriv_const]
  exact hasSum_zero

theorem mul (hf : FullFormula f) (hg : FullFormula g) : FullFormula (f*g) := by
  refine ⟨hf.diff.mul hg.diff, fun j => mul_ne_zero (hf.away j) (hg.away j), fun j => ?_⟩
  rw [weights_mul hf.diff hg.diff (hf.away 0) (hg.away 0),
    full_mul hf.diff hg.diff j (hf.away j) (hg.away j)]
  exact (hf.sums j).add (hg.sums j)

theorem product {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (h : ∀ i ∈ S, FullFormula (F i)) : FullFormula (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact of_const one_ne_zero
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem cancel (hf : Differentiable ℂ f) (hn : ∀ j, f (evaluation j) ≠ 0)
    (hg : FullFormula g) (hp : FullFormula (f*g)) : FullFormula f := by
  refine ⟨hf, hn, fun j => ?_⟩
  simpa only [weights_mul hf hg.diff (hn 0) (hg.away 0),
    full_mul hf hg.diff j (hn j) (hg.away j), add_sub_cancel_right] using
    (hp.sums j).sub (hg.sums j)

end FullFormula

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

/-- Repeated labels may be used for repeated factors on either side. -/
theorem diskLimit_of_signed {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (F : ι → ℂ → ℂ) (G : κ → ℂ → ℂ)
    (hf : ∀ i ∈ S, FullFormula (F i)) (hg : ∀ i ∈ T, FullFormula (G i))
    {c p : ℂ} (hc : c ≠ 0)
    (h : ∀ᶠ z in 𝓝 p, C.J z * (∏ i ∈ T, G i z) = c * (∏ i ∈ S, F i z)) :
    C.DiskLimit := by
  have h₁ := FullFormula.product S F hf
  have h₂ := FullFormula.product T G hg
  have h₃ := (FullFormula.of_const hc).mul h₁
  have hd := C.diff.mul h₂.diff
  have he : C.J * (∏ i ∈ T, G i) = (fun _ => c) * (∏ i ∈ S, F i) := by
    have hl : AnalyticOnNhd ℂ (C.J * (∏ i ∈ T, G i)) Set.univ :=
      fun z _ => hd.analyticAt z
    refine hl.eq_of_eventuallyEq (fun z _ => h₃.diff.analyticAt z) (z₀ := p) ?_
    filter_upwards [h] with z hz
    simpa only [Pi.mul_apply, Finset.prod_apply] using hz
  apply C.formula_iff.mp
  apply FullFormula.cancel C.diff C.anchor_ne_zero h₂
  rw [he]
  exact h₃

end Completion

end Secondgen.Admission.OddURH.WX05

end
