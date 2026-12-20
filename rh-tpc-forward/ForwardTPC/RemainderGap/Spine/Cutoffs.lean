import ForwardTPC.RemainderGap.Spine.Rational
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find

/-!
# Only a prime entry or a negative Möbius term leaving the large side can end a saving

The set of possible losses is explicit. No prime-distribution estimate or
asymptotic statement about the small-divisor term enters this argument.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- A stopping index is the cutoff *before* a possible adverse change.
The divisor witness can be sought in a finite interval. -/
def RemainderStop (X : ℕ) : Prop :=
  (X+1).Prime ∨ ∃ d ∈ Finset.Icc 1 (X+3),
    d^3 = X+3 ∧ (ArithmeticFunction.moebius d : ℤ) < 0

def SparseRemainderSaving : Prop :=
  ∃ m : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ RemainderStop X ∧
    rationalR X ≤ (rationalTwinFactor X - 1 / ((m : ℚ) + 1)) * (X : ℚ)

private theorem starts_no_entry {X : ℕ} (h : ¬ (X+1).Prime) :
    starts (X+1) = starts X := by
  ext p
  simp only [starts, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    have hn : p ≠ X+1 := by
      intro he
      subst p
      exact h hp
    exact ⟨⟨hl,by omega⟩,hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨⟨hl,by omega⟩,hp⟩

private theorem large_no_loss {X : ℕ} (hs : ¬ RemainderStop X)
    {p : ℕ} (hp : p ∈ starts X) :
    (∑ d ∈ largeDivisors (X+1) p, mob d * h d) ≤
      ∑ d ∈ largeDivisors X p, mob d * h d := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro d hd
    simp only [largeDivisors, Finset.mem_filter] at hd ⊢
    exact ⟨hd.1,by omega⟩
  · intro d hd hout
    have hd' : d ∈ (p+2).divisors ∧ X+2 < d^3 := Finset.mem_filter.mp hd
    obtain ⟨hdiv,hold⟩ := hd'
    have hnew : ¬ (X+1)+2 < d^3 := fun hlt => hout (Finset.mem_filter.mpr ⟨hdiv,hlt⟩)
    have he : d^3 = X+3 := by omega
    have hpX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hle : d ≤ p+2 :=
      Nat.le_of_dvd (by omega : 0 < p+2) (Nat.mem_divisors.mp hdiv).1
    have hm : 0 ≤ (ArithmeticFunction.moebius d : ℤ) := by
      apply le_of_not_gt
      intro hneg
      exact hs (Or.inr ⟨d,Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hdiv,by omega⟩,he,hneg⟩)
    have hmr : 0 ≤ mob d := by unfold mob; exact_mod_cast hm
    exact mul_nonneg hmr (h_nonneg d)

theorem no_stop_step {X : ℕ} (hs : ¬ RemainderStop X) :
    R (X+1) ≤ R X ∧ twinFactor (X+1) = twinFactor X := by
  have he := starts_no_entry (X := X) (fun hp => hs (Or.inl hp))
  constructor
  · unfold R
    rw [he]
    exact Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (large_no_loss hs hp) (h_nonneg p)
  · unfold starts at he
    unfold twinFactor
    rw [he]

private theorem carry_to_stop (X : ℕ) :
    ∃ Y : ℕ, X ≤ Y ∧ RemainderStop Y ∧ R Y ≤ R X ∧ twinFactor Y = twinFactor X := by
  classical
  have hex : ∃ Y : ℕ, X ≤ Y ∧ RemainderStop Y := by
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (X+1)
    refine ⟨p-1,by omega,Or.inl ?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  obtain ⟨hxy,hy⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,hxy,hy,?_⟩
  have move (Y : ℕ) (h : X ≤ Y) : Y ≤ Nat.find hex →
      R Y ≤ R X ∧ twinFactor Y = twinFactor X := by
    induction Y, h using Nat.le_induction with
    | base => exact fun _ => ⟨le_rfl,rfl⟩
    | succ y hxy' ih =>
      intro hle
      have hn : ¬ RemainderStop y := fun hs =>
        Nat.find_min hex (show y < Nat.find hex by omega) ⟨hxy',hs⟩
      obtain ⟨hr,ht⟩ := no_stop_step hn
      obtain ⟨hr',ht'⟩ := ih (by omega)
      exact ⟨hr.trans hr',ht.trans ht'⟩
  exact move _ hxy le_rfl

/-- An exact restriction of the rational search space. No density or
spacing of primes is required. The same integer margin works. -/
theorem finite_iff_sparse : FiniteRemainderSaving ↔ SparseRemainderSaving := by
  constructor
  · rintro ⟨m,hcut⟩
    refine ⟨m,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max N 6)
    obtain ⟨hN,h6⟩ := max_le_iff.mp hX
    obtain ⟨Y,hY,hs,hr,ht⟩ := carry_to_stop X
    refine ⟨Y,hN.trans hY,hs,(finite_test_iff_rational m Y).mp ?_⟩
    have hq : 1 / ((m:ℝ)+1) ≤ 1 :=
      div_le_self zero_le_one (by linarith only [Nat.cast_nonneg (α := ℝ) m])
    have hn : 0 ≤ twinFactor X - 1 / ((m:ℝ)+1) := by
      linarith only [twinFactor_lower X h6,hq]
    rw [ht]
    exact (hr.trans hb).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hY) hn)
  · rintro ⟨m,hcut⟩
    refine ⟨m,?_⟩
    intro N
    obtain ⟨X,hX,_,hb⟩ := hcut N
    exact ⟨X,hX,(finite_test_iff_rational m X).mpr hb⟩

theorem rhRemainderGap_iff_sparse :
    RHRemainderGap ↔ (_root_.RiemannHypothesis → SparseRemainderSaving) :=
  rhRemainderGap_iff_finite.trans
    ⟨fun h hrh => finite_iff_sparse.mp (h hrh),
      fun h hrh => finite_iff_sparse.mpr (h hrh)⟩

end AttackOnTPC.RHTPC
end
