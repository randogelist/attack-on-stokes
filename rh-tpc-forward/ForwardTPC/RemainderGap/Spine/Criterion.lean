import AttackOnTPC.RHTPC.Spine.EulerLower
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The open RH implication and two exact forms of the strict gap

All statements use the harmonic remainder in the existing mixed-sieve definition.
The limit is taken in the extended reals so no boundedness premise is hidden.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- The two-point singular series, including the factor at 2. -/
def twinSeries : ℝ := ⨅ k : ℕ, twinFactor (k+6)

theorem twinSeries_lower : (75/64 : ℝ) ≤ twinSeries := by
  unfold twinSeries
  exact le_ciInf fun k => twinFactor_lower (k+6) (by omega)

private theorem twinFactor_step_le (K : ℕ) (hK : 6 ≤ K) :
    twinFactor (K+1) ≤ twinFactor K := by
  have he : Finset.Icc 3 (K+1) = insert (K+1) (Finset.Icc 3 K) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hstep : twinFactor (K+1) =
      (if (K+1).Prime then 1 - 1 / (K : ℝ)^2 else 1) * twinFactor K := by
    unfold twinFactor
    rw [Finset.prod_filter, Finset.prod_filter, he, Finset.prod_insert (by simp),
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ac_rfl
  rw [hstep]
  apply mul_le_of_le_one_left (show 0 ≤ twinFactor K from
    le_trans (by norm_num : (0 : ℝ) ≤ 75/64) (twinFactor_lower K hK))
  split
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

theorem twinSeries_limit : Tendsto twinFactor atTop (𝓝 twinSeries) := by
  apply (tendsto_add_atTop_iff_nat (f := twinFactor) 6).mp
  unfold twinSeries
  refine tendsto_atTop_ciInf (f := fun k : ℕ => twinFactor (k+6)) ?_ ?_
  · apply antitone_nat_of_succ_le
    intro k
    exact twinFactor_step_le (k+6) (by omega)
  · refine ⟨75/64, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact twinFactor_lower (k+6) (by omega)

/-- Cast after dividing in the reals. The value at zero is irrelevant atTop.
Extended reals avoid a separate boundedness hypothesis for liminf. -/
def normalizedLargeR (X : ℕ) : EReal := ((R X / (X : ℝ) : ℝ) : EReal)

def RemainderGap : Prop :=
  Filter.liminf normalizedLargeR atTop < (twinSeries : EReal)

/-- Principal open target. Its sole premise is ordinary RH. -/
def RHRemainderGap : Prop := _root_.RiemannHypothesis → RemainderGap

/-- A single strictly positive saving works at arbitrarily large cutoffs. -/
def CofinalRemainderSaving : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    R X ≤ (twinSeries - δ) * (X : ℝ)

theorem remainderGap_iff_saving : RemainderGap ↔ CofinalRemainderSaving := by
  unfold RemainderGap CofinalRemainderSaving
  constructor
  · intro h
    obtain ⟨c,hl,hu⟩ := EReal.exists_between_coe_real h
    have hc : c < twinSeries := EReal.coe_lt_coe_iff.mp hu
    have hf : ∃ᶠ X : ℕ in atTop, normalizedLargeR X < (c : EReal) :=
      frequently_lt_of_liminf_lt (h := hl)
    refine ⟨twinSeries - c, sub_pos.mpr hc, ?_⟩
    intro N
    obtain ⟨X,hX,hlt⟩ := frequently_atTop.mp hf (max N 1)
    obtain ⟨hN,h1⟩ := max_le_iff.mp hX
    have hx : (0 : ℝ) < X := Nat.cast_pos.mpr h1
    have hdiv : R X / (X : ℝ) < c := EReal.coe_lt_coe_iff.mp hlt
    refine ⟨X,hN,?_⟩
    rw [sub_sub_cancel]
    exact ((div_lt_iff₀ hx).mp hdiv).le
  · rintro ⟨δ,hd,hcut⟩
    have hf : ∃ᶠ X : ℕ in atTop, normalizedLargeR X ≤ ((twinSeries - δ : ℝ) : EReal) := by
      apply frequently_atTop.mpr
      intro N
      obtain ⟨X,hX,hb⟩ := hcut (max N 1)
      obtain ⟨hN,h1⟩ := max_le_iff.mp hX
      have hx : (0 : ℝ) < X := Nat.cast_pos.mpr h1
      exact ⟨X,hN,EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hx).mpr hb)⟩
    exact (liminf_le_of_frequently_le' hf).trans_lt
      (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hd))

theorem rhRemainderGap_iff :
    RHRemainderGap ↔ (_root_.RiemannHypothesis → CofinalRemainderSaving) :=
  ⟨fun h hrh => remainderGap_iff_saving.mp (h hrh),
   fun h hrh => remainderGap_iff_saving.mpr (h hrh)⟩

/-- Each inequality uses only finite rational sums and products. One fixed
integer m must work at unbounded cutoffs. The factor already includes 2. -/
def FiniteRemainderSaving : Prop :=
  ∃ m : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    R X ≤ (twinFactor X - 1 / ((m : ℝ) + 1)) * (X : ℝ)

theorem saving_iff_finite : CofinalRemainderSaving ↔ FiniteRemainderSaving := by
  constructor
  · rintro ⟨δ,hd,hcut⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hd)
    obtain ⟨M,hM⟩ := eventually_atTop.1
      ((tendsto_order.1 twinSeries_limit).1 (twinSeries - δ/2)
        (sub_lt_self _ (half_pos hd)))
    refine ⟨m,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max N M)
    obtain ⟨hN,hMX⟩ := max_le_iff.mp hX
    refine ⟨X,hN,hb.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg X))⟩
    linarith only [hm,hM X hMX]
  · rintro ⟨m,hcut⟩
    let d : ℝ := 1 / ((m : ℝ) + 1)
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨M,hM⟩ := eventually_atTop.1
      ((tendsto_order.1 twinSeries_limit).2 (twinSeries + d/2)
        (lt_add_of_pos_right _ (half_pos hd)))
    refine ⟨d/2,half_pos hd,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max N M)
    obtain ⟨hN,hMX⟩ := max_le_iff.mp hX
    change R X ≤ (twinFactor X - d) * (X : ℝ) at hb
    refine ⟨X,hN,hb.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg X))⟩
    linarith only [hM X hMX]

theorem rhRemainderGap_iff_finite :
    RHRemainderGap ↔ (_root_.RiemannHypothesis → FiniteRemainderSaving) :=
  rhRemainderGap_iff.trans
    ⟨fun h hrh => saving_iff_finite.mp (h hrh), fun h hrh => saving_iff_finite.mpr (h hrh)⟩

end AttackOnTPC.RHTPC
end
