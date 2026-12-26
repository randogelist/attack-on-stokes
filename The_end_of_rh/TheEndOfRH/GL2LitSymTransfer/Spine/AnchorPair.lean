import TheEndOfRH.GL2LitSymAnchor.main
import TheEndOfRH.GL2LitSymTransfer.Spine.Pairs

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K}

def PositivePeak (D : Parameters K) : Prop :=
  ∀ π v (n : ℕ), 0 < n → 0 < D.theta π v →
    ∃ x ∈ symExps D π n v, (n : ℝ) * D.theta π v ≤ x

def AnchorCap (D : Parameters K) : Prop :=
  ∀ (π : CuspTwo K) (w : PrimePlace K), w ∉ (representative π).bad →
    ‖hecke π w‖ < 2 → ∀ n : ℕ, 0 < n → ∀ y ∈ symExps D π n (.inl w), y ≤ 0

theorem positivePeak_of_symPeak (h : SymPeak D) : PositivePeak D := by
  intro π v n hn _
  exact ⟨_, (h π v n hn).1, le_rfl⟩

theorem RankTwoData.anchorCap (R : RankTwoData D) : AnchorCap D := by
  intro π w hw hsmall n hn y hy
  have hb := (R.symPeak π (.inl w) n hn).2 hy
  simpa only [R.spherical π w hw hsmall, mul_zero] using hb

variable {π : CuspTwo K} {v : Place K} {w : PrimePlace K} {n : ℕ}

theorem PairMatch.anchor_bound (hm : PairMatch D π n v (.inl w))
    (hs : Spread D) (hp : PositivePeak D) (hc : AnchorCap D)
    (hw : w ∉ (representative π).bad) (hl : ‖hecke π w‖ < 2) (hn : 0 < n) :
    (n : ℝ) * D.theta π v < 1/2 := by
  by_cases ht : 0 < D.theta π v
  · obtain ⟨x, hx, hle⟩ := hp π v n hn ht
    obtain ⟨y, hy, hlt⟩ := hm.transfer hs hx
    linarith only [hle, hlt, hc π w hw hl n hn y hy]
  · have hb := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n : ℝ))
      (le_of_not_gt ht)
    exact hb.trans_lt (by norm_num)

/-- A positive comparison zero obstructs a whole range of degrees. -/
theorem Comparison.pair_obstruction {F : CuspEigen K} (R : Comparison D F)
    (hs : Spread D) (hp : PositivePeak D) (hc : AnchorCap D)
    (hw : w ∉ (representative (systemOf F)).bad)
    (hl : ‖hecke (systemOf F) w‖ < 2)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) (hz : leading R.value t = 0) :
    ∃ v, omitted F v ∧ ∀ n : ℕ, 0 < n → 1 ≤ (n : ℝ) * t →
      ¬ PairMatch D (systemOf F) n v (.inl w) := by
  obtain ⟨v, hv, he⟩ := R.divisor t ht hu hz
  refine ⟨v, hv, ?_⟩
  intro n hn hnt hm
  have hb := hm.anchor_bound hs hp hc hw hl hn
  unfold thetaOn at he
  rw [← he] at hnt
  linarith only [hb, hnt]

theorem nonpos_of_pairs (hs : Spread D) (hp : PositivePeak D)
    (hc : AnchorCap D) (pairs : CofinalPairs D)
    (π : CuspTwo K) (h0 : OriginLower (representative π)) (v : Place K) :
    D.theta π v ≤ 0 := by
  obtain ⟨w, hw, _, hl⟩ := h0.small_prime ∅
  refine le_of_not_gt fun ht => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ((1/2 : ℝ) / D.theta π v)
  obtain ⟨n, hMn, hn, hm⟩ := pairs π v (.inl w) M
  have hb : (1/2 : ℝ) < (n : ℝ) * D.theta π v :=
    (div_lt_iff₀ ht).mp (hM.trans_le (by exact_mod_cast hMn))
  exact (hm.anchor_bound hs hp hc hw hl hn).not_ge hb.le

theorem grid_of_pairs (hs : Spread D) (hp : PositivePeak D)
    (hc : AnchorCap D) (pairs : CofinalPairs D)
    (rows : ∀ F, Nonempty (Comparison D F)) (F : CuspEigen K) :
    ∀ᶠ n in atTop, PolynomialPass F n := by
  obtain ⟨R⟩ := rows F
  obtain ⟨A⟩ := rows (representative (systemOf F))
  exact R.polynomial fun v _ =>
    nonpos_of_pairs hs hp hc pairs (systemOf F) A.expansions.originLower v

end R07GL2.LitSym
end
