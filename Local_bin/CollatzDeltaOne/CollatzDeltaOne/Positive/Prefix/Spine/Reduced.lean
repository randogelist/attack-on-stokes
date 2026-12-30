import CollatzDeltaOne.Positive.Prefix.Spine.Cofinal

/-!
For denominator 2^k, use cutoffs 2^(k+n). The common factor 2^k can
be cancelled before any hit count is substituted. For strict positivity
the numerator can be one, leaving only a comparison with 2^n.
-/
namespace CollatzDeltaOne.Positive.Prefix
set_option autoImplicit false

private theorem cancel_scale (p k n C : ℕ) :
    p * 2^(k+n) ≤ 2^k * C ↔ p * 2^n ≤ C := by
  rw [pow_add, mul_left_comm p]
  exact ⟨fun h => le_of_mul_le_mul_left h (Nat.pow_pos (by decide)),
    fun h => Nat.mul_le_mul_left _ h⟩

/-- This comparison needs neither real division nor a scaled orbit count. -/
def reducedAt (p k n T : ℕ) : Bool :=
  decide (p * 2^n ≤ (witnessed (2^(k+n)) T).card)

theorem reducedAt_iff (p k n T : ℕ) :
    reducedAt p k n T = true ↔ p * 2^n ≤ (witnessed (2^(k+n)) T).card := by
  unfold reducedAt
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem ratioAt_iff_reduced (p k n T : ℕ) :
    ratioAt p (2^k) (k+n) T = true ↔ reducedAt p k n T = true := by
  rw [ratioAt_iff, reducedAt_iff]
  exact cancel_scale p k n _

def Reduced (p k : ℕ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ T : ℕ, reducedAt p k n T = true

theorem cofinal_iff_reduced (p k : ℕ) : CofinalRatio p (2^k) ↔ Reduced p k := by
  constructor
  · intro h N
    obtain ⟨j,hj,T,hT⟩ := h (k+N)
    have hk : k ≤ j := (Nat.le_add_right k N).trans hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨n,Nat.le_of_add_le_add_left hj,T,(ratioAt_iff_reduced p k n T).mp hT⟩
  · intro h J
    obtain ⟨n,hn,T,hT⟩ := h J
    exact ⟨k+n,hn.trans (Nat.le_add_left _ _),T,(ratioAt_iff_reduced p k n T).mpr hT⟩

theorem one_iff (k : ℕ) :
    Reduced 1 k ↔ ∀ N : ℕ, ∃ n ≥ N, ∃ T : ℕ,
      2^n ≤ (witnessed (2^(k+n)) T).card := by
  simp only [Reduced, reducedAt_iff, Nat.one_mul]

theorem positive_iff_reduced :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ T : ℕ,
        2^n ≤ (witnessed (2^(k+n)) T).card := by
  rw [positive_iff_cofinal]
  constructor
  · rintro ⟨K,_,h⟩
    let k := Nat.log 2 K + 1
    have hk : K ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
    refine ⟨k,(one_iff k).mp ((cofinal_iff_reduced 1 k).mp ?_)⟩
    intro J
    obtain ⟨j,hj,T,hT⟩ := h J
    refine ⟨j,hj,T,(ratioAt_iff 1 (2^k) j T).mpr ?_⟩
    rw [Nat.one_mul]
    exact ((checkAt_iff K j T).mp hT).trans (Nat.mul_le_mul_right _ hk)
  · rintro ⟨k,h⟩
    have hc := (cofinal_iff_reduced 1 k).mpr ((one_iff k).mpr h)
    refine ⟨2^k,Nat.pow_pos (by decide),?_⟩
    intro J
    obtain ⟨j,hj,T,hT⟩ := hc J
    refine ⟨j,hj,T,(checkAt_iff (2^k) j T).mpr ?_⟩
    have hb := (ratioAt_iff 1 (2^k) j T).mp hT
    rw [Nat.one_mul] at hb
    exact hb

#print axioms CollatzDeltaOne.Positive.Prefix.positive_iff_reduced

end CollatzDeltaOne.Positive.Prefix
