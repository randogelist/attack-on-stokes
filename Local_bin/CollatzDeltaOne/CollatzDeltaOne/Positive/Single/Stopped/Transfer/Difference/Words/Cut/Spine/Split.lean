import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Mask
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Prefix

/-!
For a fixed length d of the remaining word, the concatenated offset
is 2^d times the aligned prefix code plus 3^b times the remaining
offset. The factor 2^d permutes the ternary residues. The distribution
of the remaining word can depend on the count b, including through
any tests imposed on its path. No Fourier estimate is needed here.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {m n h j k d : ℕ}

private def red (hm : 0 < m) (x : ℕ) : Fin m := ⟨x % m, Nat.mod_lt _ hm⟩

private theorem red_add [NeZero m] (hm : 0 < m) (x y : ℕ) :
    red hm x + red hm y = red hm (x+y) := by
  apply Fin.ext
  exact (Nat.add_mod x y m).symm

def phasePerm (q d : ℕ) : Equiv.Perm (Fin (3^q)) := by
  let f : Fin (3^q) → Fin (3^q) := fun z => red (by positivity) (2^d * z.val)
  have hi : Function.Injective f := by
    intro x y he
    have hc : Nat.Coprime (3^q) (2^d) :=
      ((show Nat.Coprime 3 2 by decide).pow_left q).pow_right d
    have hx : 2^d * x.val ≡ 2^d * y.val [MOD 3^q] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hx).eq_of_lt_of_lt
      x.isLt y.isLt)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)

theorem phase_at (q d : ℕ) (u : Word n) (v : Word (2*j)) :
    residueAt (fun _ => phasePerm q d) (by positivity) u v =
      (⟨(2^d * jointCode u v) % 3^q, Nat.mod_lt _ (by positivity)⟩ : Fin (3^q)) := by
  apply Fin.ext
  change (2^d * (jointCode u v % 3^q)) % 3^q = (2^d * jointCode u v) % 3^q
  rw [Nat.mul_mod (2^d) (jointCode u v % 3^q), Nat.mod_mod, ← Nat.mul_mod]

/-- Distribution of the remaining offset conditional on the prefix count. -/
def suffixLaw (hm : 0 < m) (p : Fin k → Word d → ℝ) (b : Fin k) (z : Fin m) : ℝ :=
  ∑ w : Word d, if red hm (3^b.val * offset w) = z then p b w else 0

/-- Direct normalized density of the three blocks, before convolution. -/
def rawDensity (hm : 0 < m) (hk : n+h < k) (mass : Word n → Word h → ℝ)
    (p : Fin k → Word d → ℝ) (z : Fin m) : ℝ :=
  (m:ℝ) * ∑ u, ∑ v, ∑ w,
    if red hm (2^d * jointCode u v + 3^(wt u + wt v) * offset w) = z then
      mass u v * p (countKey hk u v) w else 0

private theorem fair_apply (hk : n+h < k) (place : Word n → Word h → Fin m)
    (mass : Word n → Word h → ℝ) (f : Fin k → Fin m → ℝ) :
    (∑ b, ∑ x, fairLaw place mass b x * f b x) =
      ∑ u, ∑ v, mass u v * f (countKey hk u v) (place u v) := by
  let g (i : Word n × Word h) (s : Fin k × Fin m) :=
    if (countKey hk i.1 i.2, place i.1 i.2) = s then
      mass i.1 i.2 * f s.1 s.2 else 0
  calc
    _ = ∑ s : Fin k × Fin m, ∑ i : Word n × Word h, g i s := by
      simp only [Fintype.sum_prod_type, fairLaw, sum_mul, ite_mul, zero_mul,
        g, Prod.mk.injEq, Fin.ext_iff, countKey]
    _ = ∑ i : Word n × Word h, ∑ s : Fin k × Fin m, g i s := sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp [g]

private theorem phase_eq (q d : ℕ) (u : Word n) (v : Word (2*j)) (w : Word d)
    (z : Fin (3^q)) :
    red (by positivity) (3^(wt u + wt v) * offset w) =
        z - residueAt (fun _ => phasePerm q d) (by positivity) u v ↔
      red (by positivity) (2^d * jointCode u v + 3^(wt u + wt v) * offset w) = z := by
  rw [eq_sub_iff_add_eq, add_comm, phase_at]
  change red (by positivity) (2^d * jointCode u v) +
    red (by positivity) (3^(wt u + wt v) * offset w) = z ↔ _
  rw [red_add]

theorem split_density (q : ℕ) (hk : n+2*j < k) (a : ℝ)
    (keep : Word n → Word (2*j) → Prop) (p : Fin k → Word d → ℝ) (z : Fin (3^q)) :
    lawDensity (prefixLaw a keep (fun _ => phasePerm q d) (by positivity))
      (suffixLaw (by positivity) p) z =
    rawDensity (by positivity) hk (keptMass a keep) p z := by
  unfold lawDensity cyclicMass prefixLaw rawDensity
  rw [fair_apply hk _ _ (fun b x => suffixLaw (m := 3^q) (by positivity) p b (z-x))]
  refine congrArg (fun t : ℝ => (↑(3^q : ℕ) : ℝ) * t) ?_
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [suffixLaw, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [countKey, phase_eq, mul_ite, mul_zero]

def lostMass (a : ℝ) (keep : Word n → Word (2*j) → Prop)
    (u : Word n) (v : Word (2*j)) : ℝ :=
  1 / 2^(n+2*j) - keptMass a keep u v

private theorem loss_ge_zero (a : ℝ) (keep : Word n → Word (2*j) → Prop)
    (u : Word n) (v : Word (2*j)) : 0 ≤ lostMass a keep u v := by
  unfold lostMass keptMass
  split
  · rw [sub_self]
  · rw [sub_zero]
    positivity

theorem full_split (q : ℕ) (hk : n+2*j < k) (a : ℝ)
    (keep : Word n → Word (2*j) → Prop) (p : Fin k → Word d → ℝ) (z : Fin (3^q)) :
    rawDensity (by positivity) hk (fun _ _ => 1 / 2^(n+2*j)) p z =
      lawDensity (prefixLaw a keep (fun _ => phasePerm q d) (by positivity))
        (suffixLaw (by positivity) p) z +
      rawDensity (by positivity) hk (lostMass a keep) p z := by
  rw [split_density q hk]
  unfold rawDensity
  rw [← mul_add]
  refine congrArg (fun t : ℝ => (↑(3^q : ℕ) : ℝ) * t) ?_
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  split
  · unfold lostMass
    ring
  · rw [add_zero]

theorem lost_nonneg (hm : 0 < m) (hk : n+2*j < k) (a : ℝ)
    (keep : Word n → Word (2*j) → Prop) (p : Fin k → Word d → ℝ)
    (hp : ∀ b w, 0 ≤ p b w) (z : Fin m) :
    0 ≤ rawDensity hm hk (lostMass a keep) p z := by
  unfold rawDensity
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun u _ =>
    sum_nonneg fun v _ => sum_nonneg fun w _ => ?_)
  split
  · exact mul_nonneg (loss_ge_zero _ _ _ _) (hp _ _)
  · exact le_rfl

theorem raw_mean (hm : 0 < m) (hk : n+h < k) (mass : Word n → Word h → ℝ)
    (p : Fin k → Word d → ℝ) :
    residueMean (rawDensity hm hk mass p) =
      ∑ u, ∑ v, mass u v * ∑ w, p (countKey hk u v) w := by
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold residueMean rawDensity
  rw [← mul_sum, mul_div_cancel_left₀ _ hm', sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp

theorem lost_mean (hm : 0 < m) (hk : n+2*j < k) (a : ℝ)
    (keep : Word n → Word (2*j) → Prop) (p : Fin k → Word d → ℝ)
    (hp : ∀ b, (∑ w, p b w) ≤ 1) :
    residueMean (rawDensity hm hk (lostMass a keep) p) ≤
      ∑ u, ∑ v, lostMass a keep u v := by
  rw [raw_mean]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  exact mul_le_of_le_one_right (loss_ge_zero _ _ _ _) (hp _)

/-- The inactive counts need no bound on the transform of their original
law. They can be removed entirely from the retained convolution. -/
def onCount (live : Fin k → Prop) (p : Fin k → Word d → ℝ)
    (b : Fin k) (w : Word d) : ℝ :=
  if live b then p b w else 0

theorem full_split_live (q : ℕ) (hk : n+2*j < k) (a : ℝ)
    (keep : Word n → Word (2*j) → Prop) (live : Fin k → Prop)
    (hs : ∀ u v, keep u v → live (countKey hk u v))
    (p : Fin k → Word d → ℝ) (z : Fin (3^q)) :
    rawDensity (by positivity) hk (fun _ _ => 1 / 2^(n+2*j)) p z =
      lawDensity (prefixLaw a keep (fun _ => phasePerm q d) (by positivity))
        (suffixLaw (by positivity) (onCount live p)) z +
      rawDensity (by positivity) hk (lostMass a keep) p z := by
  rw [full_split q hk a keep, split_density q hk, split_density q hk]
  refine congrArg (fun t : ℝ => t + rawDensity (by positivity) hk (lostMass a keep) p z) ?_
  unfold rawDensity
  refine congrArg (fun t : ℝ => (↑(3^q : ℕ) : ℝ) * t) ?_
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases hu : keep u v
  · simp only [onCount, if_pos (hs u v hu)]
  · simp [keptMass,hu]

theorem suffix_spectrum [NeZero m] (hm : 0 < m) (p : Fin k → Word d → ℝ)
    (b : Fin k) (χ : AddChar (Fin m) ℂ) :
    spectrum (suffixLaw hm p b) χ =
      ∑ w, (p b w : ℂ) * χ ⟨(3^b.val * offset w) % m, Nat.mod_lt _ hm⟩ := by
  unfold spectrum suffixLaw
  simp only [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have he (z : Fin m) :
      ((if red hm (3^b.val * offset w) = z then p b w else 0 : ℝ) : ℂ) * χ z =
        if red hm (3^b.val * offset w) = z then (p b w : ℂ) * χ z else 0 := by
    split <;> simp
  simp only [he]
  simp [red]

theorem spectrum_saturated (q : ℕ) (p : Fin k → Word d → ℝ)
    (b : Fin k) (hb : q ≤ b.val) (χ : AddChar (Fin (3^q)) ℂ) :
    spectrum (suffixLaw (by positivity) p b) χ = ∑ w, (p b w : ℂ) := by
  rw [suffix_spectrum]
  refine sum_congr rfl fun w _ => ?_
  have hd : 3^q ∣ 3^b.val * offset w := dvd_mul_of_dvd_left (pow_dvd_pow 3 hb) _
  have he : (⟨(3^b.val * offset w) % 3^q, Nat.mod_lt _ (by positivity)⟩ : Fin (3^q)) = 0 := by
    apply Fin.ext
    change (3^b.val * offset w) % 3^q = (0 : Fin (3^q)).val
    rw [Nat.mod_eq_zero_of_dvd hd, Fin.val_zero]
  rw [he]
  simp

theorem uniform_raw (hm : 0 < m) (hk : n+h < k) (d : ℕ) (z : Fin m) :
    rawDensity hm hk (fun _ _ => 1 / 2^(n+h)) (fun _ (_ : Word d) => 1 / 2^d) z =
      (m:ℝ) * ∑ w : Word (d+(n+h)),
        if (offset w) % m = z.val then 1 / 2^(d+(n+h)) else 0 := by
  let f (_ : ℕ) (x : ℕ) : ℝ := if x % m = z.val then 1 / 2^(d+(n+h)) else 0
  have he : 1 / (2:ℝ)^(d+(n+h)) = (1 / 2^(n+h)) * (1 / 2^d) := by
    rw [pow_add]
    field_simp <;> ring
  unfold rawDensity
  refine congrArg (fun t : ℝ => (m:ℝ) * t) ?_
  symm
  calc
    _ = ∑ w : Word d, ∑ u : Word n, ∑ v : Word h,
          f (wt w + (wt u + wt v))
            (2^d * jointCode u v + 3^(wt u + wt v) * offset w) := by
      refine (word_split d (n+h) f).trans ?_
      refine sum_congr rfl fun w _ => ?_
      exact word_split n h (fun r x => f (wt w + r) (2^d * x + 3^r * offset w))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      simp only [f, he, Fin.ext_iff, red]

#print axioms split_density
#print axioms full_split
#print axioms full_split_live
#print axioms spectrum_saturated
#print axioms uniform_raw
#print axioms lost_mean
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
