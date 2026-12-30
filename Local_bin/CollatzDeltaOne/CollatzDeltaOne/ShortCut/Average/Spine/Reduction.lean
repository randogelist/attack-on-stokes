import CollatzDeltaOne.ShortCut.Average.Spine.Stopped
import CollatzDeltaOne.ShortCut.Average.Spine.Grid
import CollatzDeltaOne.main

/-!
Comparison with the explicit constant in r7. All inequalities involving
large powers are proved with variable exponents before specialization.
The new analytic inputs are explicit premises, with proofs on paper.
-/
namespace CollatzDeltaOne.ShortCut.Average

open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def cutDepth : ℕ := 2 * firstRank * L

private theorem two_mul_le_pow (l : ℕ) (hl : 1 ≤ l) :
    2 * (l:ℝ) ≤ (2:ℝ)^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : 1 ≤ l
    · have h' : (1:ℝ) ≤ l := by exact_mod_cast h
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih h, h']
    · have hz : l = 0 := by omega
      subst l
      norm_num

private theorem comparison (q r l : ℕ) (hl : 1 ≤ l) (hr : 2*r+3 ≤ q) :
    (99/1000:ℝ) * ((2*(l:ℝ))^q / 4^(q*l)) ≤ floorAt (2*r*l) := by
  have he : 2*r*l+3 ≤ q*l := by
    have hm := Nat.mul_le_mul_right l hr
    rw [Nat.add_mul] at hm
    omega
  have hn : (2*(l:ℝ))^q ≤ (2:ℝ)^(q*l) := by
    rw [Nat.mul_comm q l, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (two_mul_le_pow l hl) q
  have hd : (2:ℝ)^(2*r*l)*8 ≤ (2:ℝ)^(q*l) := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
    rw [pow_add] at hh
    simpa only [show (2:ℝ)^3 = 8 by norm_num] using hh
  have hp : (0:ℝ) < 2^(q*l) := by positivity
  have hf : (4:ℝ)^(q*l) = (2^(q*l):ℝ) * 2^(q*l) := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ (99/1000:ℝ) * (2^(q*l) / 4^(q*l)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (by positivity))
        (by norm_num)
    _ = (99/1000:ℝ) / 2^(q*l) := by
      rw [hf]
      field_simp <;> ring
    _ ≤ floorAt (2*r*l) := by
      unfold floorAt
      rw [div_le_div_iff₀ hp (by positivity)]
      have hs : (0:ℝ) ≤ 2^(2*r*l) := by positivity
      linarith only [hd, hs]

theorem kappa_le : kappa ≤ floorAt cutDepth :=
  comparison Q firstRank L
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ)))
    (by unfold firstRank Q; norm_num)

theorem cofinal_of_strips (h : StripBound cutDepth firstRank) : CofinalWeight := by
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t,ht,hu⟩ := frequently_atTop.1 (frequently_large h) N
  exact ⟨t,ht,(sub_le_self kappa he.le).trans (kappa_le.trans hu)⟩

theorem explicit_of_strips (h : StripBound cutDepth firstRank) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  of_cofinal_weight (cofinal_of_strips h)

/-- The stronger bound, for an arbitrary cut and starting rank. -/
theorem density_floor {s k₀ : ℕ} (h : StripBound s k₀) :
    ∃ δ : ℝ, (1:ℝ) / (300 * drift * 2^s) ≤ δ ∧ δ ≤ 1 ∧
      Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A,ha,_,hu,ht⟩ := density_limit
  have hw : floorAt s ≤ 4*A := by
    apply Inverse.lower_of_frequent ha
    intro ε he
    refine frequently_atTop.2 ?_
    intro N
    obtain ⟨t,ht',hw⟩ := frequently_atTop.1 (frequently_large h) N
    exact ⟨t,ht',(sub_le_self _ he.le).trans hw⟩
  refine ⟨A/drift,?_,hu,ht⟩
  have hd := drift_pos
  unfold floorAt at hw
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 75 * 2^s)] at hw
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 300 * drift * 2^s) hd]
  calc
    _ ≤ 4*A * (75 * (2:ℝ)^s) * drift :=
      mul_le_mul_of_nonneg_right hw hd.le
    _ = _ := by ring

theorem explicit_of_checkpoints {r h : ℕ → ℕ} {P M : ℕ → ℝ}
    {G : ℕ → ℕ → ℝ} {b c : ℕ → ℝ}
    (H : CheckpointBounds r h P M G b c) (hstart : r 0 ≤ firstRank)
    (retained : ℕ → ℕ → ℝ)
    (tail : ∀ j k, firstRank ≤ k → r j ≤ k → k < r (j+1) →
      G j k - retained j k ≤ (1 : ℝ)/100)
    (transfer : ∀ j k, firstRank ≤ k → r j ≤ k → k < r (j+1) →
      retained j k ≤ strip cutDepth k) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  explicit_of_strips (H.stripBound hstart retained tail transfer)

theorem explicit_of_domination {r h : ℕ → ℕ} {P M : ℕ → ℝ}
    {G : ℕ → ℕ → ℝ} {b c : ℕ → ℝ}
    (H : CheckpointBounds r h P M G b c) (hstart : r 0 ≤ firstRank)
    (dom : ∀ j k, firstRank ≤ k → r j ≤ k → k < r (j+1) →
      G j k ≤ sSup (totals cutDepth k)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  explicit_of_strips (strips_of_domination H hstart
    (by unfold firstRank; norm_num) dom)

end
end CollatzDeltaOne.ShortCut.Average
