import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandProducts

/-!
# Additivity of the two independently defined readings

Sum over the ambient plane to compare factors whose distinct-root
index types differ. This also handles a common root of several factors.
Agreement with the sum of the factor statistics is an ordered limit
statement. It does not assert equality of the finite polynomials.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter LanglandsAssembly LanglandsAssembly.PLSIAxiomatic
open scoped Topology

theorem Reads.sum {n : ℕ} {P : Fin n → ℕ → TestFunction → ℝ} {a : Fin n → ℕ → ℝ}
    (h : ∀ i, Reads (P i) (a i)) :
    Reads (fun X u => ∑ i, P i X u) (fun j => ∑ i, a i j) := by
  intro j
  choose v hv hl using fun i => h i j
  refine ⟨fun N => ∑ i, v i N, fun N => ?_, ?_⟩
  · exact tendsto_finsetSum Finset.univ (fun i _ => hv i N)
  · exact tendsto_finsetSum Finset.univ (fun i _ => hl i)

namespace Completion

variable {Z : ℂ → Prop} (D : Completion Z)

/-- A zero-free point has weight zero for every test. -/
theorem plane_iff (W : ℂ → ℝ) (r : ℝ) :
    HasSum (fun z => (analyticOrderNatAt D.H z : ℝ) * W z) r ↔
      HasSum (fun i : D.Root => (D.mass i : ℝ) * W i.val) r := by
  let S := {z : ℂ | D.H z = 0}
  have hs : Function.support (fun z => (analyticOrderNatAt D.H z : ℝ) * W z) ⊆ S := by
    intro z hz
    change (analyticOrderNatAt D.H z : ℝ) * W z ≠ 0 at hz
    change D.H z = 0
    apply apply_eq_zero_of_analyticOrderNatAt_ne_zero
    intro h
    exact hz (by rw [h, Nat.cast_zero, zero_mul])
  exact (hasSum_subtype_iff_of_support_subset hs).symm

end Completion

namespace Completed

variable {n : ℕ} {Z : Fin n → ℂ → Prop} {Y : ℂ → Prop}
    (A : ∀ i, Completed (Z i)) (marks : ∀ s, Y s ↔ ∃ i, Z i s)

theorem prod_sum (W : ℂ → ℝ) (r : Fin n → ℝ)
    (h : ∀ i, HasSum (fun k : (A i).completion.Root =>
      ((A i).completion.mass k : ℝ) * W k.val) (r i)) :
    HasSum (fun k : (prod A marks).completion.Root =>
      ((prod A marks).completion.mass k : ℝ) * W k.val) (∑ i, r i) := by
  apply ((prod A marks).completion.plane_iff W _).mp
  have hh (i : Fin n) : HasSum
      (fun z => (analyticOrderNatAt (A i).completion.H z : ℝ) * W z) (r i) :=
    ((A i).completion.plane_iff W _).mpr (h i)
  simp only [prod_multiplicity, Nat.cast_sum, Finset.sum_mul]
  exact hasSum_sum (s := Finset.univ)
    (f := fun i z => (analyticOrderNatAt (A i).completion.H z : ℝ) * W z)
    (a := r) fun i _ => hh i

variable (h : ∀ i, Envelope (A i).value)

include h

theorem prod_slope (j : ℕ) : (prod A marks).slope j = ∑ i, (A i).slope j := by
  have hp := ((prod A marks).readings (prod_order A marks h)).1 j
  rw [(prod A marks).full_eq] at hp
  apply hp.unique
  refine prod_sum A marks (fun z => (oddAnchor j - z.re) /
    ((oddAnchor j - z.re)^2 + z.im^2)) (fun i => (A i).slope j) ?_
  intro i
  have hi := ((A i).readings (Envelope.order _ (h i))).1 j
  rw [(A i).full_eq] at hi
  exact hi

theorem prod_critical (j : ℕ) :
    (∑' k, (prod A marks).completion.critical j k) =
      ∑ i, ∑' k, (A i).completion.critical j k := by
  let W := fun z : ℂ => if z.re = 0 then criticalResolventWeight (oddAnchor j) z.im else 0
  have hi (i : Fin n) := ((A i).completion.critical_summable
    ((A i).readings (Envelope.order _ (h i))).1 j).hasSum
  have hs := prod_sum A marks W (fun i => ∑' k, (A i).completion.critical j k)
    (fun i => (hi i).congr_fun (fun k => by
      simp only [W, mul_ite, mul_zero, Completion.critical, Completion.onAxis]))
  simpa only [W, mul_ite, mul_zero, Completion.critical, Completion.onAxis] using hs.tsum_eq

theorem prod_arithmetic (j : ℕ) :
    arithmetic (prod A marks).data.stat j = ∑ i, arithmetic (A i).data.stat j := by
  rw [((prod A marks).statistic_reads (prod_order A marks h)).eq]
  change (∑' k, (prod A marks).completion.critical j k) = _
  rw [prod_critical A marks h j]
  exact Finset.sum_congr rfl fun i _ =>
    (congrFun ((A i).statistic_reads (Envelope.order _ (h i))).eq j).symm

theorem prod_match {P : Fin n → ℕ → TestFunction → ℝ}
    (hp : ∀ i, OrderedMatch (P i) (A i).data.stat) :
    OrderedMatch (fun X u => ∑ i, P i X u) (prod A marks).data.stat := by
  apply ((prod A marks).match_iff (prod_order A marks h)).mpr
  have he : (fun j => ∑' k, (prod A marks).completion.critical j k) =
      fun j => ∑ i, ∑' k, (A i).completion.critical j k := funext (prod_critical A marks h)
  rw [he]
  exact Reads.sum (P := P) (a := fun i j => ∑' k, (A i).completion.critical j k)
    (fun i => ((A i).match_iff (Envelope.order _ (h i))).mp (hp i))

end Completed

end Secondgen.Admission.OddURH.GrandReadout

end
