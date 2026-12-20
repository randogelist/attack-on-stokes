import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPrimitive
import Mathlib.Algebra.Star.BigOperators

/-!
# Products of completed objects and their multiplicities

The union is an equality of predicates. The product function also
retains the multiplicity contributed by every occurrence of a factor.
The empty list gives the constant one and no marks.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Completed

variable {n : ℕ} {Z : Fin n → ℂ → Prop} {Y : ℂ → Prop}
    (A : ∀ i, Completed (Z i)) (marks : ∀ s, Y s ↔ ∃ i, Z i s)

def prod : Completed Y where
  value := fun s => ∏ i, (A i).value s
  entire := fun s => (Finset.analyticAt_fun_prod (f := fun i => (A i).value)
    Finset.univ (fun i _ => (A i).entire.analyticAt s)).differentiableAt
  factor := fun s => ∏ i, (A i).factor s
  unit := fun s hs => Finset.prod_ne_zero_iff.mpr (fun i _ => (A i).unit s hs)
  finitePart := fun s => ∏ i, (A i).finitePart s
  coeff := ∑ i, (A i).coeff
  support := by
    intro k hk
    by_contra hn
    apply hk
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      by_contra h
      exact hn ((A i).support k h)
  expansion := WX03.EulerLog.prod (u := fun i => (A i).coeff)
    (v := fun i => (A i).finitePart) (fun i => (A i).expansion)
  product := by
    intro s hs
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (A i).product s hs
  equation := by
    choose ε hε he using fun i => (A i).equation
    refine ⟨∏ i, ε i, ?_, fun s => ?_⟩
    · rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => hε i
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => he i s
  marks := by
    intro s
    rw [marks s, Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, ((A i).marks s).mp hi⟩,
      fun ⟨i, _, hi⟩ => ⟨i, ((A i).marks s).mpr hi⟩⟩

theorem prod_order (h : ∀ i, Envelope (A i).value) : (prod A marks).OrderBound :=
  Envelope.order _ (Envelope.prod Finset.univ (fun i => (A i).value) h)

theorem prod_centered :
    (prod A marks).completion.H = ∏ i, (A i).completion.H := by
  funext z
  rw [Finset.prod_apply]
  change (∏ i, (A i).value (1/2+z)) / (∏ i, (A i).value 3) =
    ∏ i, (A i).value (1/2+z) / (A i).value 3
  rw [Finset.prod_div_distrib]

private theorem order_prod (S : Finset (Fin n)) (z : ℂ) :
    analyticOrderNatAt (∏ i ∈ S, (A i).completion.H) z =
      ∑ i ∈ S, analyticOrderNatAt (A i).completion.H z := by
  have hd (T : Finset (Fin n)) : Differentiable ℂ (∏ i ∈ T, (A i).completion.H) := by
    have hu : (∏ i ∈ T, (A i).completion.H) = fun w => ∏ i ∈ T, (A i).completion.H w :=
      by funext w; rw [Finset.prod_apply]
    rw [hu]
    exact fun w => (Finset.analyticAt_fun_prod (f := fun i => (A i).completion.H)
      T (fun i _ => (A i).completion.entire.analyticAt w)).differentiableAt
  have hfin (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : f (5/2) ≠ 0) :
      analyticOrderAt f z ≠ ⊤ := by
    intro h
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt).mp h
    exact hn (congrFun he _)
  induction S using Finset.induction_on with
  | empty =>
    have h : analyticOrderAt (1 : ℂ → ℂ) z = 0 :=
      (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := z)).analyticOrderAt_eq_zero.mpr one_ne_zero
    simp [analyticOrderNatAt, h]
  | @insert i S hi ih =>
    have hn : (∏ k ∈ S, (A k).completion.H) (5/2) ≠ 0 := by
      rw [Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => (A k).completion.anchor_ne
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      analyticOrderNatAt_mul ((A i).completion.entire.analyticAt z) ((hd S).analyticAt z)
        (hfin _ (A i).completion.entire (A i).completion.anchor_ne) (hfin _ (hd S) hn), ih]

theorem prod_multiplicity (z : ℂ) :
    analyticOrderNatAt (prod A marks).completion.H z =
      ∑ i, analyticOrderNatAt (A i).completion.H z := by
  rw [prod_centered, order_prod]

theorem prod_atom (z : ℂ) :
    (prod A marks).completion.divisor {(z.re, z.im)} =
      ∑ i, (A i).completion.divisor {(z.re, z.im)} := by
  simp only [Completion.singleton, prod_multiplicity, Nat.cast_sum]

end Completed

end Secondgen.Admission.OddURH.GrandReadout

end
