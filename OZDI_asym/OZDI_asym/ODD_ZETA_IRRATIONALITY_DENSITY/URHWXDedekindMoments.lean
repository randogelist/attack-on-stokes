import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindCircle
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.EquivFin

/-!
# WX-02. Recovering a vanishing product from finitely many circle readings

The number of readings comes from the source alone. Distinct zeros
index the columns of the Vandermonde matrix. Repeated zeros contribute
positive weights, so only one vanishing target factor is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Circle

open Filter Metric
open scoped Topology Classical

/-- Only boundary values of the multiplier occur in this test. -/
def Pass (f G : ℂ → ℂ) (c : ℂ) (R : ℝ) : Prop :=
  ∃ M : ℕ, read f c R (fun _ => 1) = (M : ℂ) ∧
    ∀ k : ℕ, k < M → read f c R (fun z => G z * z ^ k) = 0

private theorem recover (s : Finset ℂ) (v : ℂ → ℂ)
    (h : ∀ k : ℕ, k < s.card → ∑ z ∈ s, v z * z ^ k = 0) :
    ∀ z ∈ s, v z = 0 := by
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let p := fun i : Fin s.card => (e i).val
  have hp : Function.Injective p := fun i j he => e.injective (Subtype.ext he)
  have he (A : ℂ → ℂ) : (∑ i : Fin s.card, A (p i)) = ∑ z ∈ s, A z :=
    (e.sum_comp (fun z : ↥s => A z.val)).trans (Finset.sum_coe_sort s A)
  have hv : (fun i => v (p i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hp
    intro k
    exact (he (fun z => v z * z ^ (k : ℕ))).trans (h k k.isLt)
  intro z hz
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
  have hi' : p i = z := congrArg Subtype.val hi
  have hz' : v (p i) = 0 := congrFun hv i
  rwa [hi'] at hz'

theorem pass_iff {f G : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hf' : ∀ z ∈ closedBall c R, ¬ ∀ᶠ w in 𝓝 z, f w = 0)
    (hb : ∀ z ∈ sphere c R, f z ≠ 0)
    (hfin : {z ∈ closedBall c R | f z = 0}.Finite)
    (hG : DifferentiableOn ℂ G (closedBall c R)) :
    Pass f G c R ↔ ∀ z ∈ closedBall c R, f z = 0 → G z = 0 := by
  obtain ⟨s, hs⟩ := hfin.exists_finset
  have hs' (z : ℂ) : z ∈ s ↔ z ∈ closedBall c R ∧ f z = 0 := hs z
  have hzero : ∀ z ∈ closedBall c R, f z = 0 ↔ z ∈ s :=
    fun z hz => ⟨fun h => (hs' z).mpr ⟨hz, h⟩, fun h => ((hs' z).mp h).2⟩
  have hi : ∀ z ∈ s, z ∈ ball c R := by
    intro z hz
    obtain ⟨hd, he⟩ := (hs' z).mp hz
    exact mem_ball.mpr ((mem_closedBall.mp hd).lt_of_ne fun h => hb z (mem_sphere.mpr h) he)
  obtain ⟨m, hm, hsum⟩ := weighted_sum hR s hf hzero hi
    (fun z hz => hf' z ((hs' z).mp hz).1)
  have hc : read f c R (fun _ => 1) = ((∑ z ∈ s, m z : ℕ) : ℂ) := by
    rw [hsum _ (differentiableOn_const _)]
    simp
  have hcount : s.card ≤ ∑ z ∈ s, m z := by
    calc
      s.card = ∑ _z ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ s, m z := Finset.sum_le_sum fun z hz => hm z hz
  have hpow (k : ℕ) : read f c R (fun z => G z * z ^ k) =
      ∑ z ∈ s, ((m z : ℂ) * G z) * z ^ k := by
    rw [hsum (fun z => G z * z ^ k) (hG.mul (differentiableOn_pow k))]
    simp only [mul_assoc]
  constructor
  · rintro ⟨M, hM, ht⟩ z hz he
    have hmass : (∑ w ∈ s, m w) = M := by exact_mod_cast hc.symm.trans hM
    have hcard : s.card ≤ M := hmass ▸ hcount
    have hv := recover s (fun w => (m w : ℂ) * G w)
      (fun k hk => (hpow k).symm.trans (ht k (hk.trans_le hcard)))
    have hzs := (hzero z hz).mp he
    have hn : (m z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm z hzs).ne'
    exact (mul_eq_zero.mp (hv z hzs)).resolve_left hn
  · intro h
    refine ⟨∑ z ∈ s, m z, hc, fun k _ => ?_⟩
    rw [hpow]
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hd, he⟩ := (hs' z).mp hz
    rw [h z hd he, mul_zero, zero_mul]

#print axioms pass_iff

end Secondgen.Admission.OddURH.WX02.Circle

end
