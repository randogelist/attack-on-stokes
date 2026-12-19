import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLogTransfer
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCommonOmission
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHReconstruction

/-!
# Both tests from one punctured tail

The input at cutoff M consists of the centered values above M²,
with one further site n omitted. Neither test reads the discarded
entries. The reconstruction uses convergent infinite sums.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Anchored OZDIAsym.OddDensity OZDIAsym.LogarithmicDensity

def Retained (B n : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ j, B < j → j ≠ n → y j = centered j

def tailDirect (B n : ℕ) (y : ℕ → ℝ) (j : ℕ) : ℂ :=
  ((1 + reconstruct B n y j : ℝ) : ℂ)

def tailRatio (B n : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ‖delta (fun j => (tailDirect B n y j)⁻¹) k‖ / ‖delta (tailDirect B n y) k‖

def tailRank (B n : ℕ) (y : ℕ → ℝ) (k : ℕ) : Prop :=
  FreePair (rowReading k n (reconstruct B n y) (1/2) (1/3^(2*k+2)))
    (rowReading k n (reconstruct B n y) 1 ((1+1/2^(2*k+2))/2))

def tailSampleTest (n : ℕ) (y : ℕ → ℝ) (M : ℕ) (w : ℝ) : Prop :=
  ∃ a : ℕ → ℕ, Selects M a ∧
    (∑ j ∈ Finset.range M, (tailRatio (M^2) n y (a j))^2) ≤ w

variable {B n : ℕ} {y : ℕ → ℝ}

theorem tailRank_eq (hn : B < n) (hy : Retained B n y) (k : ℕ) :
    tailRank B n y k ↔ tailTest k n := by
  have hh : ∀ j, k < j → j ≠ n → reconstruct B n y j = centered j :=
    fun _ _ hj => reconstruct_eq_of_ne hn hy hj
  rw [tailRank, rowReading_eq hh, rowReading_eq hh, tailTest]

theorem tailRank_sound (hn : B < n) (hy : Retained B n y) {k : ℕ} (hk : k ≤ B)
    (ht : tailRank B n y k) : OutsideQ (Z k) :=
  outside_of_tailTest (hk.trans_lt hn) ((tailRank_eq hn hy k).mp ht)

private theorem delta_agree {f g : ℕ → ℂ} {k : ℕ} (h : ∀ j ≤ k, f j = g j) :
    delta f k = delta g k := by
  unfold delta
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem tailRatio_eq (hn : B < n) (hy : Retained B n y) {k : ℕ} (hk : k ≤ B) :
    tailRatio B n y k = ratio (delta (samples riemannZeta)) k := by
  have hdir (j : ℕ) (hj : j ≤ k) :
      tailDirect B n y j = riemannZeta (3 + 2 * (j:ℂ)) := by
    have he : ((2*j+3 : ℕ) : ℂ) = 3 + 2 * (j:ℂ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, add_comm]
    rw [tailDirect, reconstruct_eq hn hy (hj.trans hk), Complex.ofReal_add,
      Complex.ofReal_one, centered_eq, he]
    ring
  have hi : delta (fun j => (tailDirect B n y j)⁻¹) k = delta (samples riemannZeta) k :=
    delta_agree fun j hj => congrArg Inv.inv (hdir j hj)
  have hd : delta (tailDirect B n y) k = delta (fun j => riemannZeta (3+2*(j:ℂ))) k :=
    delta_agree hdir
  rw [tailRatio, hi, hd]
  rfl

theorem tailSample_iff {M : ℕ} (hn : M^2 < n) (hy : Retained (M^2) n y) (w : ℝ) :
    tailSampleTest n y M w ↔ SampleTest (delta (samples riemannZeta)) M w := by
  have he (a : ℕ → ℕ) (ha : Selects M a) :
      (∑ j ∈ Finset.range M, (tailRatio (M^2) n y (a j))^2) =
        ∑ j ∈ Finset.range M, (ratio (delta (samples riemannZeta)) (a j))^2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := (ha j hj').2
    have hle : a j ≤ M^2 :=
      hu.le.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt hj') 2)
    rw [tailRatio_eq hn hy hle]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨a,ha,(he a ha).symm.trans_le hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a,ha,(he a ha).trans_le hb⟩

/-- CX_BR is unnecessary for the analytic test. Any late omission works. -/
theorem rh_of_tail_tests (σ : ℕ → ℕ) (Y : ℕ → ℕ → ℝ)
    (hn : ∀ M, M^2 < σ M) (hy : ∀ M, Retained (M^2) (σ M) (Y M))
    (h : FrequentTest (fun M => tailSampleTest (σ M) (Y M) M)) :
    RiemannHypothesis := by
  have he : (fun M => tailSampleTest (σ M) (Y M) M) =
      SampleTest (delta (samples riemannZeta)) := by
    funext M w
    exact propext (tailSample_iff (hn M) (hy M) w)
  rw [he] at h
  exact rh_of_frequent_samples h

/-- On one common schedule, both tests use only the very same retained data. -/
theorem common_tail_bridge (hBR : CX_BR) :
    ∃ σ : ℕ → ℕ, BRTraceSchedule σ ∧ ∀ M : ℕ, M^2 < σ M ∧
      ∀ Y : ℕ → ℝ, Retained (M^2) (σ M) Y →
        (∀ k ≤ M^2, OutsideQ (Z k) ↔ tailRank (M^2) (σ M) Y k) ∧
        (∀ w, tailSampleTest (σ M) Y M w ↔
          SampleTest (delta (samples riemannZeta)) M w) := by
  obtain ⟨σ,s,hσ⟩ := common_omission hBR (fun M => M^2)
  refine ⟨σ,s,fun M => ⟨(hσ M).1, ?_⟩⟩
  intro Y hY
  refine ⟨fun k hk => ?_, tailSample_iff (hσ M).1 hY⟩
  exact ((hσ M).2 k hk).trans (tailRank_eq (hσ M).1 hY k).symm

#print axioms reconstruct_congr
#print axioms reconstruct_eq
#print axioms common_omission
#print axioms tailRank_sound
#print axioms tailRatio_eq
#print axioms rh_of_tail_tests
#print axioms common_tail_bridge
#print axioms primitive_grh_half_local
#print axioms power_and_cross_iff
#print axioms universal_of_frequent

end Secondgen.Admission.OddURH

end
