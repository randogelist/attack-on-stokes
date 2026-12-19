import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHHalfBridge

/-!
# A common normalizer defined by half-scale rows

At each cutoff, allow a different solution, any sufficiently late omission,
and either the full square prefix or one sample per square interval.
The latter option uses smoothness of the numerator sequence.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Anchored OZDIAsym.OddDensity

def rowRatio (c : ℕ → ℂ) (M n : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ‖c k‖ / ‖delta (tailDirect (M^2) n y) k‖

theorem rowRatio_eq {M n k : ℕ} {y : ℕ → ℝ} (hy : BoundedTail y)
    (hn : M^2 < n) (hk : k ≤ M^2) (c : ℕ → ℂ) :
    rowRatio c M n y k = ratio c k := by
  have he : delta (tailDirect (M^2) n y) k = delta (directRow centered) k := by
    unfold delta
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ M^2 := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk
    rw [tailDirect, reconstruct_eq hn (retained_of_bounded hy _ _) hj', directRow]
  have hdir : directRow centered = (fun j : ℕ => riemannZeta (3 + 2 * (j:ℂ))) :=
    centered_direct_eq
  rw [rowRatio, he, hdir]
  rfl

def RowTest (c : ℕ → ℂ) (M : ℕ) (w : ℝ) : Prop :=
  ∃ (y : ℕ → ℝ) (n : ℕ), BoundedTail y ∧ M^2 < n ∧
    ((∑ k ∈ Finset.range (M^2), (rowRatio c M n y k)^2 / Real.sqrt ((k:ℝ)+1)) ≤ w ∨
      (SmoothMoments c ∧ ∃ a : ℕ → ℕ, Selects M a ∧
        (∑ j ∈ Finset.range M, (rowRatio c M n y (a j))^2) ≤ w))

theorem rowTest_iff (c : ℕ → ℂ) (M : ℕ) (w : ℝ) :
    RowTest c M w ↔
      (∑ j ∈ Finset.range M, blockEnergy c j) ≤ w ∨
        (SmoothMoments c ∧ SampleTest c M w) := by
  have hf (y : ℕ → ℝ) (n : ℕ) (hy : BoundedTail y) (hn : M^2 < n) :
      (∑ k ∈ Finset.range (M^2), (rowRatio c M n y k)^2 / Real.sqrt ((k:ℝ)+1)) =
        ∑ j ∈ Finset.range M, blockEnergy c j := by
    rw [sum_blocks]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [rowRatio_eq hy hn (Finset.mem_range.mp hk).le, relativeTerm]
  have hs (y : ℕ → ℝ) (n : ℕ) (hy : BoundedTail y) (hn : M^2 < n)
      (a : ℕ → ℕ) (ha : Selects M a) :
      (∑ j ∈ Finset.range M, (rowRatio c M n y (a j))^2) =
        ∑ j ∈ Finset.range M, (ratio c (a j))^2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    have hu := (ha j hlt).2
    have hle : a j ≤ M^2 := hu.le.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2)
    rw [rowRatio_eq hy hn hle]
  constructor
  · rintro ⟨y,n,hy,hn,h | ⟨hc,a,ha,h⟩⟩
    · exact Or.inl ((hf y n hy hn).symm.trans_le h)
    · exact Or.inr ⟨hc,a,ha,(hs y n hy hn a ha).symm.trans_le h⟩
  · intro h
    have hn := Nat.lt_succ_self (M^2)
    refine ⟨centered,_,centered_bounded_tail,hn,?_⟩
    rcases h with h | ⟨hc,a,ha,h⟩
    · exact Or.inl ((hf _ _ centered_bounded_tail hn).trans_le h)
    · exact Or.inr ⟨hc,a,ha,(hs _ _ centered_bounded_tail hn a ha).trans_le h⟩

theorem frequent_row_iff (c : ℕ → ℂ) :
    FrequentTest (RowTest c) ↔ Cancellation c := by
  rw [← block_iff_cancellation]
  constructor
  · intro ht
    refine prefix_of_frequent (blockEnergy_nonneg _) blockError_nonneg blockError_small ?_ ht
    intro M w hw
    rcases (rowTest_iff c M w).mp hw with h | ⟨hc,a,ha,h⟩
    · have h₀ : 0 ≤ ∑ j ∈ Finset.range M, blockEnergy c j :=
        Finset.sum_nonneg fun j _ => blockEnergy_nonneg c j
      have h₁ : 0 ≤ ∑ j ∈ Finset.range M, blockError j :=
        Finset.sum_nonneg fun j _ => blockError_nonneg j
      linarith only [h, h₀, h₁]
    · linarith only [(abs_le.mp (sample_error hc ha)).2, h]
  · intro hb
    apply frequent_of_logLower univ_log_pos
    intro t ht
    obtain ⟨C,hC,hc⟩ := hb.all (blockEnergy_nonneg _) t ht
    exact ⟨C,hC,Eventually.of_forall fun M _ =>
      (rowTest_iff c M _).mpr (Or.inl (hc M))⟩

theorem primitive_grh_of_rows
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → FrequentTest (RowTest (delta (samples χ.LFunction)))) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_of_cancellation fun N _ χ hp => (frequent_row_iff _).mp (h N χ hp)

theorem universal_of_rows {ι : Type} (marked : ι → ℂ → Prop)
    {A : Type} (F : A → ℂ → ℂ)
    (hi : ∀ a, HasInverseSeries (F a))
    (hn : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hd : ∀ a (s : ℂ), 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ (F a) s)
    (cover : ∀ i s, marked i s → ∃ a b t,
      s ≠ 1 ∧ t ≠ 1 ∧ F a s = 0 ∧ F b t = 0 ∧ t.re = 1 - s.re)
    (h : ∀ a, FrequentTest (RowTest (delta (samples (F a))))) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 :=
  universal_of_cancellation marked F hi hn hd cover fun a =>
    (frequent_row_iff _).mp (h a)

#print axioms nonneg_half_unique
#print axioms bounded_tail_iff
#print axioms tail_data_iff
#print axioms no_rational_tail
#print axioms common_half_rows
#print axioms rh_of_half_rows
#print axioms rowRatio_eq
#print axioms rowTest_iff
#print axioms frequent_row_iff
#print axioms primitive_grh_of_rows
#print axioms universal_of_rows

end Secondgen.Admission.OddURH

end
