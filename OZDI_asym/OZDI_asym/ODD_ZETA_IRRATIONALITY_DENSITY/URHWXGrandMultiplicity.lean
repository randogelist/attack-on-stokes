import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandDivision
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting all roots in an isolating disk

Induct on the order of the limiting zero. At each step one moving
linear factor contributes a singleton to the multiset. The quotient
may still vanish at the same point.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

namespace Disk

private theorem labels_sum {m : ℕ} (u : Fin m → ℂ) :
    (Finset.univ : Finset (Fin m)).val.map u = ∑ k, ({u k} : Multiset ℂ) := by
  rw [Finset.sum_eq_multiset_sum]
  simpa only [Multiset.map_map, Function.comp_def] using
    (Multiset.sum_map_singleton ((Finset.univ : Finset (Fin m)).val.map u)).symm

private theorem labels_succ {m : ℕ} (u : Fin (m+1) → ℂ) :
    (Finset.univ : Finset (Fin (m+1))).val.map u =
      u 0 ::ₘ (Finset.univ : Finset (Fin m)).val.map (fun k => u k.succ) := by
  rw [labels_sum, Fin.sum_univ_succ, labels_sum, Multiset.singleton_add]

/-- Every label tends to the center. For all sufficiently large n, these
labels give exactly the polynomial roots in the disk, with repetitions. -/
theorem multiplicity {P : ℕ → Polynomial ℂ} {g : ℂ → ℂ} {z : ℂ} {r : ℝ} (m : ℕ)
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (closedBall z r))
    (hne : ∀ w ∈ closedBall z r, g w ≠ 0)
    (hp : ∀ᶠ n in atTop, P n ≠ 0)
    (hu : TendstoUniformlyOn (fun n w => (P n).eval w)
      (fun w => (w-z)^m * g w) atTop (closedBall z r)) :
    ∃ b : Fin m → ℕ → ℂ, (∀ k, Tendsto (b k) atTop (𝓝 z)) ∧
      ∀ᶠ n in atTop, (P n).roots.filter (fun w => ‖w-z‖ ≤ r) =
        (Finset.univ : Finset (Fin m)).val.map (fun k => b k n) := by
  induction m generalizing P with
  | zero =>
    simp only [pow_zero, one_mul] at hu
    refine ⟨fun _ _ => z, fun _ => tendsto_const_nhds, ?_⟩
    filter_upwards [nonvanishing (isCompact_closedBall z r) hg.continuousOn hne hu] with n hn
    rw [labels_sum, Finset.sum_of_isEmpty]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := Multiset.mem_filter.mp hw
    exact hn w (mem_closedBall_iff_norm.mpr hw₂) (Polynomial.isRoot_of_mem_roots hw₁).eq_zero
  | succ m ih =>
    let f := fun w => (w-z)^m * g w
    have hd : DifferentiableOn ℂ f (closedBall z r) :=
      ((differentiableOn_id.sub_const z).pow m).mul hg
    have hu' : TendstoUniformlyOn (fun n w => (P n).eval w)
        (fun w => (w-z) * f w) atTop (closedBall z r) := by
      apply hu.congr_right
      intro w _
      change (w-z)^(m+1) * g w = (w-z) * ((w-z)^m * g w)
      rw [pow_succ', mul_assoc]
    have hd' : DifferentiableOn ℂ (fun w => (w-z) * f w) (closedBall z r) :=
      (differentiableOn_id.sub_const z).mul hd
    have hn' : ∀ w ∈ closedBall z r, w ≠ z → (w-z) * f w ≠ 0 := by
      intro w hw hwz
      have h := sub_ne_zero.mpr hwz
      exact mul_ne_zero h (mul_ne_zero (pow_ne_zero _ h) (hne w hw))
    obtain ⟨a, ha, he⟩ := branch hr hd'.continuousOn (by simp) hn' hu'
    let Q := fun n => P n /ₘ (Polynomial.X - Polynomial.C (a n))
    have hdiv : ∀ᶠ n in atTop, (Polynomial.X - Polynomial.C (a n)) * Q n = P n := by
      filter_upwards [he] with n hn
      exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr hn.2)
    have hq : ∀ᶠ n in atTop, Q n ≠ 0 := by
      filter_upwards [hp, hdiv] with n hn hdn
      intro hz
      apply hn
      rw [← hdn, hz, mul_zero]
    obtain ⟨b, hb, hroots⟩ := ih hq (divide hr hd hu' ha hdiv)
    let u : Fin (m+1) → ℕ → ℂ := @Fin.cons m (fun _ => ℕ → ℂ) a b
    refine ⟨u, ?_, ?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => simpa only [u, Fin.cons_zero] using ha
      | succ j => simpa only [u, Fin.cons_succ] using hb j
    · filter_upwards [hp, hdiv, he, hroots] with n hn hdv hen hrn
      have hprod : (Polynomial.X - Polynomial.C (a n)) * Q n ≠ 0 := by
        rw [hdv]
        exact hn
      have hin : ‖a n - z‖ ≤ r := mem_closedBall_iff_norm.mp hen.1
      have hlabels : (Finset.univ : Finset (Fin (m+1))).val.map (fun k => u k n) =
          a n ::ₘ (Finset.univ : Finset (Fin m)).val.map (fun k => b k n) := by
        simpa only [u, Fin.cons_zero, Fin.cons_succ] using
          labels_succ (m := m) (fun k => u k n)
      rw [← hdv, Polynomial.roots_mul hprod, Polynomial.roots_X_sub_C,
        Multiset.singleton_add, Multiset.filter_cons_of_pos
          (p := fun w => ‖w-z‖ ≤ r) (a := a n) _ hin, hrn, hlabels]

end Disk

end Secondgen.Admission.OddURH.GrandReadout

end
