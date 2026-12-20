import ForwardTPC.Spine.SignalTransfer
import AttackOnTPC.RHTPC.Spine.ForwardGap

/-!
# The rank energy need only be little-o of the fourth power

Bound each late summand of B by ε m³. Once X is large, even B N
is smaller than ε X³, so the same bound works for the finite prefix.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def SubquarticEnergy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, B X ≤ ε * (X:ℝ)^4

private theorem energy_term_small (h : UpperIntegratedPsi) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (max 0 (-D (primeCount m)))^2 ≤ ε * (m:ℝ)^3 := by
  filter_upwards [rank_small_of_upper h _ (Real.sqrt_pos.mpr he)] with m hm
  have hb : max 0 (-D (primeCount m)) ≤ Real.sqrt ε * (m:ℝ) * Real.sqrt m :=
    max_le (by positivity) (by linarith only [hm])
  refine (pow_le_pow_left₀ (le_max_left _ _) hb 2).trans_eq ?_
  rw [mul_pow,mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem subquartic_of_upper (h : UpperIntegratedPsi) : SubquarticEnergy := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (energy_term_small h he)
  obtain ⟨M,hM⟩ := exists_nat_gt (B N / ε)
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_ge_atTop M] with X h1 hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast h1
  have hc : ((Finset.Icc 2 X).card : ℝ) ≤ (X:ℝ) := by
    rw [Nat.card_Icc]
    exact Nat.cast_le.mpr (by omega)
  have hp : (X:ℝ) ≤ (X:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ (3:ℕ))
  have hpre : B N ≤ ε * (X:ℝ)^3 := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp ((hM.le.trans (Nat.cast_le.mpr hX)).trans hp)
  have ht (m : ℕ) (hm : m ∈ Finset.Icc 2 X) :
      (max 0 (-D (primeCount m)))^2 ≤ ε * (X:ℝ)^3 := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
    by_cases hnm : N ≤ m
    · exact (hN m hnm).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hhi) 3) he.le)
    · refine le_trans ?_ hpre
      exact Finset.single_le_sum (f := fun j => (max 0 (-D (primeCount j)))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_Icc.mpr ⟨hlo,by omega⟩)
  calc
    B X ≤ ∑ _m ∈ Finset.Icc 2 X, ε * (X:ℝ)^3 := Finset.sum_le_sum ht
    _ ≤ (X:ℝ) * (ε * (X:ℝ)^3) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ε * (X:ℝ)^4 := by ring

theorem remainder_of_subquartic (cx : CX_RH_TPC_MIXED_SIEVE) (h : SubquarticEnergy)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, R X ≤ (1+ε) * (X:ℝ) := by
  unfold CX_RH_TPC_MIXED_SIEVE at cx
  filter_upwards [cx,h (2*ε) (by positivity),eventually_ge_atTop (1:ℕ)] with X hc hb h1
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr h1
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  linarith only [hc,hb,S_nonneg X]

/-- At every large cutoff with a fixed small-divisor surplus, the
true twin starts carry a fixed fraction of that surplus. -/
theorem cofinal_twin_mass (cx : CX_RH_TPC_MIXED_SIEVE) (h : SubquarticEnergy)
    (hg : SmallMainGap) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ ε * (X:ℝ) ≤ twinMass X := by
  obtain ⟨δ,hd,hgap⟩ := hg
  have he : 0 < δ/4 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((remainder_of_subquartic cx h he).and
    ((weight_small (δ/4) he).and (powers_small (δ/4) he)))
  refine ⟨δ/4,he,?_⟩
  intro N
  obtain ⟨X,hX,hs⟩ := hgap (max N M)
  obtain ⟨hr,hw,hp⟩ := hM X ((le_max_right _ _).trans hX)
  refine ⟨X,(le_max_left _ _).trans hX,?_⟩
  have hlog := (le_abs_self _).trans hw
  linarith only [mass_partition X,mass_split X,hs,hr,hlog,hp]

theorem tpc_of_subquartic (cx : CX_RH_TPC_MIXED_SIEVE) (h : SubquarticEnergy)
    (hg : SmallMainGap) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_cofinal (cofinal_twin_mass cx h hg)

end AttackOnTPC.RHTPC
