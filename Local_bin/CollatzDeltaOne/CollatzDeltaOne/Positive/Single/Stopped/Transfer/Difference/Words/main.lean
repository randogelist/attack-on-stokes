import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.main
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Prefix

/-!
The comparison is at the selected site and uses q = t − floor(.805r).
The prefix atom and reciprocal weight estimates are supplied by the
word calculation. The required decomposition, upper estimates and
primitive-frequency decay are still explicit mathematical inputs.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Filter CollatzDeltaOne.Positive.Single.Steering
set_option autoImplicit false
set_option maxHeartbeats 1500000

def CutAt (r t : ℕ) (g : ℕ → ℝ) : Prop :=
  let m : ℕ := 3^(remaining r t)
  let x := Real.log r
  ∃ (n k : ℕ) (S : AddSubgroup (Fin m))
    (W F : Fin n → Fin m → ℝ) (α β : Fin n → Fin k → Fin m → ℝ),
    (n : ℝ) ≤ 490 * Real.sqrt x * Real.exp (x/2) ∧
    (∀ i z, 0 ≤ W i z ∧ W i z ≤ 8) ∧
    (∑ i, residueMean (W i)) ≤ 1001/1000 * g (805*r/1000) ∧
    (∀ i, PrefixAt r t (α i)) ∧
    (∀ i χ, passes S χ → ∀ b, ‖spectrum (β i b) χ‖ ≤ Real.exp (-Reserve.a x)) ∧
    (∀ i z, 0 ≤ F i z) ∧
    (∀ i, residueMean (F i) ≤ 6 * Real.exp (-9 * Reserve.a x / 2)) ∧
    |g t - g r - ∑ i, residueMean (fun z => W i z *
      mask S (fun y => lawDensity (α i) (β i) y + F i y) z)| ≤ 4 * Real.exp (-5*x)

def Cuts (g : ℕ → ℝ) : Prop :=
  ∀ r t : ℕ, Real.exp shifted ≤ (r : ℝ) → r < t → 100*t ≤ 101*r → CutAt r t g

private theorem diagonal (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (r : ℕ) :
    @MaskedPairingAt 1 ⟨by decide⟩ (Real.log r) (g (805*r/1000)) (g r-g r) := by
  refine ⟨0,0,0,⊥,fun _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,
    fun _ _ _ => 0,?_,fun i => Fin.elim0 i,?_,?_,fun _ => zero_lt_one,?_,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  · rw [Nat.cast_zero]
    positivity
  · simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 1001/1000) (hg (805*r/1000)))
  · rw [Nat.cast_zero]
    positivity
  · simp
  · simpa using (show (0:ℝ) ≤ 4 * Real.exp (-5*Real.log r) by positivity)

theorem masked_of_cuts {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hc : Cuts g) :
    MaskedPairingBounds g := by
  intro r t hr hrt htr
  rcases hrt.eq_or_lt with he|hl
  · subst t
    exact ⟨1,by decide,diagonal g hg r⟩
  obtain ⟨n,k,S,W,F,α,β,hn,hw,hv,hp,hd,hf,hb,he⟩ := hc r t hr hl htr
  obtain ⟨_,_,hs,hs',_⟩ := scale_info hr hl.le htr
  exact ⟨3^(remaining r t),by positivity,n,k,middle r t,S,
    fun b => countWeight (middle r t) b.val,W,F,α,β,hn,hw,hv,hs',
    fun _ => countWeight_pos,reciprocal hs k,fun i => at_atoms hr hl.le htr (hp i),
    hd,hf,hb,he⟩

theorem main (h : Cuts (stopped Difference.site)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  Difference.main (masked_of_cuts (stopped_nonneg _) h)

#print axioms reciprocal
#print axioms suffix_weight
#print axioms at_atoms
#print axioms main

end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
