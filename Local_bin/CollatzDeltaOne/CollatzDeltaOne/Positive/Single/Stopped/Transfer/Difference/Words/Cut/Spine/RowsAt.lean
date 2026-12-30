import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Coarse
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Discard
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.SurvivalRisk
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Window

/-!
The row indexed by the first hit length ℓ. After this hit we read
2j inverse bits, then n more to realign the pair tests. The last d
bits are tested starting with the translated length and count.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter

def afterPairs {n : ℕ} (ℓ h : ℕ) (u : Word n) : Prop :=
  ∀ i : ℕ, ℓ < 2*i → 2*i ≤ ℓ+n → 20*(h + suffixOnes u (2*i-ℓ)) ≤ 21*i

def continuedLaw (ℓ h d : ℕ) (w : Word d) : ℝ :=
  if afterPairs ℓ h w then 1 / 2^d else 0

theorem continued_prob (ℓ h d : ℕ) :
    (∀ w, 0 ≤ continuedLaw ℓ h d w) ∧ (∑ w, continuedLaw ℓ h d w) ≤ 1 := by
  constructor
  · intro w
    unfold continuedLaw
    split <;> positivity
  · calc
      _ ≤ ∑ _w : Word d, (1:ℝ)/2^d :=
        sum_le_sum fun _ _ => by unfold continuedLaw; split <;> first | exact le_rfl | positivity
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        simp [Word,Fintype.card_fun]

/-- Primitive estimate needed only for a translated pair barrier.
The tolerance allows passage from a stopped transform to finite words. -/
def NC111 : Prop :=
  ∀ ℓ h j : ℕ, ℓ % 2 = 0 → 0 < j → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∀ ζ : ℂ, orderOf ζ = 3^j →
     ‖∑ w : Word d, (continuedLaw ℓ h d w : ℂ) * ζ^(offset w)‖ ≤
       Real.exp (-((Real.log j)^2-100)/14) + ε

def rowN (r t ℓ : ℕ) : ℕ := 2*middle r t - ℓ%2 - 2*earlyPairs r
def rowBits (r t ℓ : ℕ) : ℕ := rowN r t ℓ + 2*earlyPairs r
def keys (r t : ℕ) : ℕ := 2*middle r t + 1
def origin (r t ℓ : ℕ) : ℕ := ℓ + rowBits r t ℓ

structure Aligned (r t ℓ : ℕ) : Prop where
  fits : rowBits r t ℓ < keys r t
  parity : rowBits r t ℓ = 2*middle r t ∨ rowBits r t ℓ + 1 = 2*middle r t
  even : origin r t ℓ % 2 = 0

theorem aligned {r t : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) (ℓ : ℕ) : Aligned r t ℓ := by
  have hh := (early_size hr hlt htr).2.1
  constructor <;> simp only [origin,keys,rowBits,rowN] <;> omega

def live (r t : ℕ) (b : Fin (keys r t)) := 5*b.val ≤ 4*remaining r t

def allow (r t ℓ : ℕ) (u : Word (rowN r t ℓ)) (v : Word (2*earlyPairs r)) :=
  afterPairs ℓ (805*r/1000) v ∧ afterPairs (ℓ + 2*earlyPairs r) (805*r/1000 + wt v) u

def earlyPay (r t ℓ : ℕ) (u : Word (rowN r t ℓ)) (v : Word (2*earlyPairs r)) : ℝ :=
  if allow r t ℓ u v then 1 / 2^(rowBits r t ℓ) else 0

def keepRow (r t ℓ : ℕ) (u : Word (rowN r t ℓ)) (v : Word (2*earlyPairs r)) :=
  allow r t ℓ u v ∧ smallCount (remaining r t) u v

def rejected (r t ℓ : ℕ) (u : Word (rowN r t ℓ)) (v : Word (2*earlyPairs r)) : ℝ :=
  earlyPay r t ℓ u v - keptMass (Reserve.a (Real.log r)) (keepRow r t ℓ) u v

theorem rejected_bounds (r t ℓ : ℕ) (u : Word (rowN r t ℓ)) (v : Word (2*earlyPairs r)) :
    0 ≤ rejected r t ℓ u v ∧ rejected r t ℓ u v ≤
      lostMass (Reserve.a (Real.log r)) (smallCount (remaining r t)) u v := by
  by_cases hh : allow r t ℓ u v
  · simp only [rejected,earlyPay,if_pos hh,rowBits,keptMass,keepRow,hh,true_and,lostMass]
    split <;> simp <;> positivity
  · simp only [rejected,earlyPay,if_neg hh,keptMass,keepRow,hh,false_and,if_false,sub_zero,
      le_refl,true_and,lostMass]
    split <;> simp <;> positivity

def tailPay (r t ℓ d : ℕ) (b : Fin (keys r t)) : Word d → ℝ :=
  continuedLaw (origin r t ℓ) (805*r/1000 + b.val) d

def alpha (r t ℓ d : ℕ) : Fin (keys r t) → Fin (3^(remaining r t)) → ℝ :=
  prefixLaw (Reserve.a (Real.log r)) (keepRow r t ℓ)
    (fun _ => phasePerm (remaining r t) d) (by positivity)

def beta (r t ℓ d : ℕ) : Fin (keys r t) → Fin (3^(remaining r t)) → ℝ :=
  suffixLaw (by positivity) (onCount (live r t) (tailPay r t ℓ d))

def loss {r t ℓ : ℕ} (A : Aligned r t ℓ) (d : ℕ) : Fin (3^(remaining r t)) → ℝ :=
  rawDensity (n := rowN r t ℓ) (h := 2*earlyPairs r) (by positivity) A.fits (rejected r t ℓ) (tailPay r t ℓ d)

def densityAt {r t ℓ : ℕ} (A : Aligned r t ℓ) (d q : ℕ) : Fin (3^q) → ℝ :=
  rawDensity (n := rowN r t ℓ) (h := 2*earlyPairs r) (by positivity) A.fits (earlyPay r t ℓ) (tailPay r t ℓ d)

def outerAt (r t y ℓ d : ℕ) (z : Fin (3^(remaining r t))) : ℝ :=
  outerWeight (805*r/1000) (remaining r t) y (firstHit (ℓ := ℓ) (805*r/1000))
    (fun _ => 1) ((phasePerm (remaining r t) (d + rowBits r t ℓ)).symm z)

variable {r t ℓ : ℕ}

theorem prefix_actual (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) (A : Aligned r t ℓ) (d : ℕ) :
    PrefixAt r t (alpha r t ℓ d) :=
  ⟨earlyPairs r,rowN r t ℓ,keepRow r t ℓ,fun _ => phasePerm (remaining r t) d,
    (early_size hr hlt htr).1,A.parity,A.fits,rfl⟩

theorem loss_actual (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) (A : Aligned r t ℓ) (d : ℕ) :
    (∀ z, 0 ≤ loss A d z) ∧
    residueMean (loss A d) ≤ 6 * Real.exp (-9*Reserve.a (Real.log r)/2) := by
  have hp (b : Fin (keys r t)) :
      (∀ w, 0 ≤ tailPay r t ℓ d b w) ∧ (∑ w, tailPay r t ℓ d b w) ≤ 1 :=
    continued_prob (origin r t ℓ) (805*r/1000+b.val) d
  constructor
  · intro z
    unfold loss rawDensity
    refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun u _ =>
      sum_nonneg fun v _ => sum_nonneg fun w _ => ?_)
    split
    · exact mul_nonneg (rejected_bounds _ _ _ _ _).1 ((hp _).1 w)
    · exact le_rfl
  · rw [loss,raw_mean]
    refine le_trans ?_ (discarded_fair (n := rowN r t ℓ) hr hlt htr A.parity)
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    have hb := rejected_bounds r t ℓ u v
    exact (mul_le_of_le_one_right hb.1 (hp _).2).trans hb.2

theorem density_split (A : Aligned r t ℓ) (d : ℕ) :
    densityAt A d (remaining r t) =
      fun z => lawDensity (alpha r t ℓ d) (beta r t ℓ d) z + loss A d z := by
  funext z
  have hk : rowN r t ℓ + 2*earlyPairs r < keys r t := A.fits
  unfold densityAt alpha beta loss
  rw [split_density (remaining r t) hk]
  unfold rawDensity
  rw [← mul_add]
  refine congrArg (fun x : ℝ => ((3^(remaining r t) : ℕ) : ℝ) * x) ?_
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  split
  · by_cases h : keepRow r t ℓ u v
    · have h' : live r t (countKey hk u v) := h.2
      unfold rejected
      rw [onCount,if_pos h']
      ring
    · simp [rejected,keptMass,h]
  · rw [add_zero]

theorem row_frequency (hd : NC111) (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) (A : Aligned r t ℓ)
    (χ : AddChar (Fin (3^(remaining r t))) ℂ) (hp : passes (cutSubgroup r t hlt) χ)
    (b : Fin (keys r t)) :
    ∀ᶠ d : ℕ in atTop, ‖spectrum (beta r t ℓ d b) χ‖ ≤ Real.exp (-Reserve.a (Real.log r)) := by
  by_cases hb : live r t b
  · obtain ⟨j,ho,hj,he⟩ := nc111_scale (b := b.val) hr hlt htr hb χ hp
    let ε := Real.exp (-Reserve.a (Real.log r)) - Real.exp (-((Real.log (j-b.val : ℕ))^2-100)/14)
    have hε : 0 < ε := sub_pos.mpr he
    have hu := hd (origin r t ℓ) (805*r/1000+b.val) (j-b.val) A.even
      (Nat.sub_pos_of_lt hj) ε hε
    filter_upwards [hu] with d h
    have hh := h ((χ 1)^(3^b.val : ℕ)) (order_after_count ho hj.le)
    rw [beta,suffix_primitive]
    simp only [onCount,if_pos hb,tailPay]
    exact hh.trans (by unfold ε; exact le_of_eq (by ring))
  · exact Eventually.of_forall fun d => by
      rw [beta,suffix_primitive]
      simp only [onCount,if_neg hb,Complex.ofReal_zero,zero_mul,sum_const_zero,norm_zero]
      exact (Real.exp_pos _).le

theorem row_decay (hd : NC111) (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) (A : Aligned r t ℓ) :
    ∀ᶠ d : ℕ in atTop, ∀ χ, passes (cutSubgroup r t hlt) χ → ∀ b,
      ‖spectrum (beta r t ℓ d b) χ‖ ≤ Real.exp (-Reserve.a (Real.log r)) := by
  classical
  apply eventually_all.mpr
  intro χ
  by_cases hp : passes (cutSubgroup r t hlt) χ
  · have hh := eventually_all.mpr (row_frequency hd hr hlt htr A χ hp)
    exact hh.mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hp h).elim

#print axioms density_split
#print axioms loss_actual
#print axioms row_decay
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
