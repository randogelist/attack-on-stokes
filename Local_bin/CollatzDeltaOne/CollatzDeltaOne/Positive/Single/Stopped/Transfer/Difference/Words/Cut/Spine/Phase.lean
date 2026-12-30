import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Join

/-! Initial-pair recursion for the translated NC111 transform.
The two singleton outcomes use the same remaining transform.
Their phases must be added together before taking a norm. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter

variable {ℓ h n d : ℕ}

theorem after_attach (ℓ h : ℕ) (u : Word d) (v : Word n) :
    afterPairs ℓ h (attachWord u v) ↔
      afterPairs ℓ h v ∧ afterPairs (ℓ+n) (h+wt v) u := by
  constructor
  · intro hs
    constructor
    · intro i hi hj
      rw [← attach_before u v (by omega : 2*i-ℓ ≤ n)]
      exact hs i hi (by omega)
    · intro i hi hj
      have hh := hs i (by omega) (by omega : 2*i ≤ ℓ+(n+d))
      rw [attach_after u v (by omega : n ≤ 2*i-ℓ),Nat.sub_sub,← Nat.add_assoc] at hh
      exact hh
  · rintro ⟨hv,hu⟩ i hi hj
    by_cases hl : 2*i ≤ ℓ+n
    · rw [attach_before u v (by omega : 2*i-ℓ ≤ n)]
      exact hv i hi hl
    · rw [attach_after u v (by omega : n ≤ 2*i-ℓ),Nat.sub_sub,← Nat.add_assoc]
      exact hu i (by omega) (by omega)

def transform (ℓ h d : ℕ) (ζ : ℂ) : ℂ :=
  ∑ w : Word d, (continuedLaw ℓ h d w : ℂ) * ζ^(offset w)

theorem transform_split (ℓ h n d : ℕ) (ζ : ℂ) :
    transform ℓ h (n+d) ζ =
      ∑ v : Word n, (continuedLaw ℓ h n v : ℂ) * ζ^(2^d * offset v) *
        transform (ℓ+n) (h+wt v) d (ζ^(3^wt v : ℕ)) := by
  unfold transform
  rw [attach_split (a := n) (b := d)]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hw : continuedLaw ℓ h (n+d) (attachWord w v) =
      continuedLaw ℓ h n v * continuedLaw (ℓ+n) (h+wt v) d w := by
    unfold continuedLaw
    rw [after_attach]
    by_cases hv : afterPairs ℓ h v <;> by_cases hu : afterPairs (ℓ+n) (h+wt v) w <;>
      simp [hv,hu,pow_add,one_div,mul_comm]
  rw [hw, Complex.ofReal_mul,attach_offset,pow_add,pow_mul ζ (3^wt v)]
  ring

private theorem two_bit_test (he : ℓ % 2 = 0) (h : ℕ) (w : Word 2) :
    afterPairs ℓ h w ↔ 20*(h + wt w) ≤ 21*(ℓ/2+1) := by
  constructor
  · intro ht
    have hh := ht (ℓ/2+1) (by omega) (by omega)
    rwa [show 2*(ℓ/2+1)-ℓ = 2 by omega,suffixOnes,Nat.sub_self,ones_zero,Nat.sub_zero] at hh
  · intro ht i hi hj
    rw [show i = ℓ/2+1 by omega,show 2*(ℓ/2+1)-ℓ = 2 by omega,
      suffixOnes,Nat.sub_self,ones_zero,Nat.sub_zero]
    exact ht

def branch (ℓ h d b : ℕ) (ζ : ℂ) : ℂ :=
  if 20*(h+b) ≤ 21*(ℓ/2+1) then
    (1/4:ℂ) * transform (ℓ+2) (h+b) d (ζ^(3^b : ℕ)) else 0

private theorem two_bit_sum (f : ℕ → ℕ → ℂ) :
    (∑ w : Word 2, f (wt w) (offset w)) = f 0 0 + f 1 1 + (f 1 2 + f 2 5) := by
  rw [CollatzUniformPrefixBound.sum_cons 1,CollatzUniformPrefixBound.sum_cons 0]
  simp only [wt_head,offset_head, Bool.toNat_false,Bool.toNat_true]
  simp [wt,offset,Word,Fintype.card_fun]

theorem transform_pair (he : ℓ % 2 = 0) (h d : ℕ) (ζ : ℂ) :
    transform ℓ h (2+d) ζ =
      branch ℓ h d 0 ζ + (ζ^(2^d:ℕ) + ζ^(2^d * 2:ℕ))*branch ℓ h d 1 ζ +
        ζ^(2^d * 5:ℕ)*branch ℓ h d 2 ζ := by
  rw [transform_split]
  let f (b a : ℕ) := ζ^(2^d * a) * branch ℓ h d b ζ
  refine Eq.trans (b := ∑ w : Word 2, f (wt w) (offset w)) ?_ ?_
  · refine sum_congr rfl fun v _ => ?_
    unfold f branch
    rw [continuedLaw,two_bit_test he]
    split <;> push_cast <;> ring
  · rw [two_bit_sum]
    simp only [f, Nat.mul_zero,Nat.mul_one,pow_zero,one_mul]
    ring

private theorem unit_norm {j : ℕ} {ζ : ℂ} (ho : orderOf ζ = 3^j) : ‖ζ‖ = 1 := by
  have he : ζ^(3^j : ℕ) = 1 := by rw [← ho,pow_orderOf_eq_one]
  have hn : ‖ζ‖^(3^j : ℕ) = 1 := by rw [← norm_pow,he,norm_one]
  have hp : (3:ℕ)^j ≠ 0 := by positivity
  rcases lt_trichotomy ‖ζ‖ 1 with hl|he'|hg
  · have hlt := pow_lt_pow_left₀ hl (norm_nonneg _) hp
    rw [hn,one_pow] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact he'
  · have hgt := pow_lt_pow_left₀ hg zero_le_one hp
    rw [hn,one_pow] at hgt
    exact (lt_irrefl _ hgt).elim

theorem transform_le_one (ℓ h d : ℕ) {j : ℕ} {ζ : ℂ} (ho : orderOf ζ = 3^j) :
    ‖transform ℓ h d ζ‖ ≤ 1 := by
  obtain ⟨hn,hb⟩ := continued_prob ℓ h d
  unfold transform
  refine (norm_sum_le _ _).trans (le_trans ?_ hb)
  refine sum_le_sum fun w _ => le_of_eq ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn w),norm_pow,
    unit_norm ho,one_pow,mul_one]

/-- The nontrivial part of the estimate starts strictly above exp 10. -/
def LargeDecay : Prop :=
  ∀ ℓ h j : ℕ, ℓ % 2 = 0 → 10 < Real.log j → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∀ ζ : ℂ, orderOf ζ = 3^j →
     ‖transform ℓ h d ζ‖ ≤ Real.exp (-((Real.log j)^2-100)/14) + ε

theorem nc111_of_large (hd : LargeDecay) : NC111 := by
  intro ℓ h j he hj ε hε
  rcases le_or_gt (Real.log j) 10 with hx|hx
  · have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from hj)
    have hlog := Real.log_nonneg hj₁
    have hu : 1 ≤ Real.exp (-((Real.log j)^2-100)/14) :=
      Real.one_le_exp_iff.mpr (by nlinarith only [pow_le_pow_left₀ hlog hx 2])
    exact Eventually.of_forall fun d ζ ho =>
      (transform_le_one ℓ h d ho).trans (hu.trans (le_add_of_nonneg_right hε.le))
  · exact hd ℓ h j he hx ε hε

#print axioms transform_pair
#print axioms transform_le_one
#print axioms nc111_of_large
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
