import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Symmetry

/-!
# WX-05. Remove all marked zeros of a finite disk

At a removed point the quotient is filled by the analytic unit in the
local factorization. The resulting function is entire. The construction
removes each distinct point once, with its full order.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

theorem extract_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} {n : ℕ}
    (ho : analyticOrderAt f a = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧
      ∀ z, f z = (z - a)^n * g z := by
  obtain ⟨u, hu, hne, h⟩ := (hf.analyticAt a).analyticOrderAt_eq_natCast.mp ho
  simp only [smul_eq_mul] at h
  let g (z : ℂ) := if z = a then u a else f z / (z - a)^n
  have he : u =ᶠ[𝓝 a] g := by
    filter_upwards [h] with z hz
    by_cases ha : z = a
    · simp [g, ha]
    · unfold g
      rw [if_neg ha, hz, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr ha))]
  refine ⟨g, ?_, by simpa [g] using hne, ?_⟩
  · intro z
    by_cases ha : z = a
    · subst z
      exact (hu.congr he).differentiableAt
    have hd : DifferentiableAt ℂ (fun w : ℂ => (w - a)^n) z := by fun_prop
    have hq := (hf z).div hd (pow_ne_zero n (sub_ne_zero.mpr ha))
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ha] with w hw
    exact if_neg hw
  · intro z
    by_cases ha : z = a
    · subst z
      rw [← he.eq_of_nhds]
      exact h.self_of_nhds
    · unfold g
      rw [if_neg ha, mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr ha))]

variable {H : StripLFamily} {m : H.Object}

def rootProduct (S : Finset (Mark H m)) (z : ℂ) : ℂ :=
  ∏ s ∈ S, (z - s.val) ^ multiplicity H m s

theorem rootProduct_diff (S : Finset (Mark H m)) : Differentiable ℂ (rootProduct S) := by
  intro z
  unfold rootProduct
  exact DifferentiableAt.fun_finsetProd fun s _ => by fun_prop

theorem rootProduct_ne {S : Finset (Mark H m)} {z : ℂ}
    (h : ∀ s ∈ S, z ≠ s.val) : rootProduct S z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun s hs => pow_ne_zero _ (sub_ne_zero.mpr (h s hs))

namespace Completion

variable (C : Completion H m)

theorem order_eq (s : Mark H m) :
    analyticOrderAt C.J s.val = (multiplicity H m s : ℕ∞) := by
  have hn := C.anchor_ne_zero 0
  have ht : analyticOrderAt C.J (shift (oddAnchor 0 : ℂ)) ≠ ⊤ := by
    rw [(C.diff.analyticAt _).analyticOrderAt_eq_zero.mpr hn]
    simp
  have h := C.entire.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ s.val) ht
  rw [← C.identify.order s, Nat.cast_analyticOrderNatAt h]

theorem extract_roots (S : Finset (Mark H m)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z, C.J z = rootProduct S z * g z) ∧ ∀ s ∈ S, g s.val ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨C.J, C.diff, by simp [rootProduct], by simp⟩
  | @insert s S hs ih =>
    obtain ⟨f, hf, he, hn⟩ := ih
    have hp : rootProduct S s.val ≠ 0 := by
      refine rootProduct_ne fun w hw heq => hs ?_
      exact (Subtype.ext heq : s = w).symm ▸ hw
    have ho : analyticOrderAt f s.val = (multiplicity H m s : ℕ∞) := by
      have hh := C.order_eq s
      have hprod := (rootProduct_diff S).analyticAt s.val
      have heq : C.J = rootProduct S * f := funext he
      rwa [heq, analyticOrderAt_mul hprod (hf.analyticAt _),
        hprod.analyticOrderAt_eq_zero.mpr hp, zero_add] at hh
    obtain ⟨g, hg, hgs, hg'⟩ := extract_one hf ho
    refine ⟨g, hg, ?_, ?_⟩
    · intro z
      rw [he z, hg' z]
      simp only [rootProduct, Finset.prod_insert hs]
      ring
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hgs
      · intro hz
        exact hn w hw (by rw [hg' w.val, hz, mul_zero])

theorem extract_disk (R : ℝ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z, C.J z = rootProduct (C.disk R) z * g z) ∧
      ∀ z, dist z ((1 : ℂ)/2) ≤ R → g z ≠ 0 := by
  obtain ⟨g, hg, he, hn⟩ := C.extract_roots (C.disk R)
  refine ⟨g, hg, he, fun z hz hzero => ?_⟩
  have hj : C.J z = 0 := by rw [he z, hzero, mul_zero]
  let w : Mark H m := ⟨z, (C.zero_iff z).mp hj⟩
  exact hn w ((C.mem_disk R w).mpr hz) hzero

end Completion

end Secondgen.Admission.OddURH.WX05

end
