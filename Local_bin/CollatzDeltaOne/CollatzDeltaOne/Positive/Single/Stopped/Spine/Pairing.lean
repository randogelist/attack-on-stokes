import CollatzDeltaOne.Positive.Single.Stopped.Spine.NC

/-!
The finite prefix/suffix pairing in NC113 for B = 0 and M = 1.
The prefix densities are bounded by 8 on a common finite residue space.
The retained projection has a mean square estimate, and the discarded
projection has a mean absolute estimate. No relation between different
lengths is needed except the total prefix mass bound.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def residueMean {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  (∑ z, f z) / (m : ℝ)

def projectionCost (x : ℝ) : ℝ :=
  9 * Real.sqrt (Reserve.a x) * Real.exp (x/4 - Reserve.a x)

def removedCost (x : ℝ) : ℝ :=
  12 * Real.exp (-9 * Reserve.a x / 2)

/-- n counts retained lengths. The m residues at each length represent
the normalized counting measure on the suffix modulus. The final bound
pays for the two discarded tails in the location of the prefix cut. -/
def PairingAt (x v d : ℝ) : Prop :=
  ∃ (n m : ℕ) (W P B : Fin n → Fin m → ℝ),
    0 < m ∧
    (n : ℝ) ≤ 490 * Real.sqrt x * Real.exp (x/2) ∧
    (∀ i z, 0 ≤ W i z ∧ W i z ≤ 8) ∧
    (∑ i, residueMean (W i)) ≤ 1001/1000 * v ∧
    (∀ i, residueMean (fun z => P i z ^ 2) ≤ (projectionCost x)^2) ∧
    (∀ i, residueMean (fun z => |B i z|) ≤ removedCost x) ∧
    |d - ∑ i, residueMean (fun z => W i z * (P i z + B i z))| ≤
      4 * Real.exp (-5*x)

def PairingBounds (g : ℕ → ℝ) : Prop :=
  ∀ r t : ℕ, Real.exp shifted ≤ (r : ℝ) → r ≤ t → 100*t ≤ 101*r →
    PairingAt (Real.log r) (g (805*r/1000)) (g t-g r)

private theorem pair_square {m : ℕ} (u v : Fin m → ℝ) :
    (residueMean (fun z => u z * v z))^2 ≤
      residueMean (fun z => u z ^ 2) * residueMean (fun z => v z ^ 2) := by
  unfold residueMean
  rw [div_pow, div_mul_div_comm, sq (m : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ u v) (by positivity)

private theorem prefix_bounds {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ)
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ 8) :
    0 ≤ residueMean (fun z => u z ^ 2) ∧
    residueMean (fun z => u z ^ 2) ≤ 8 * residueMean u ∧
    residueMean u ≤ 8 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold residueMean
  refine ⟨div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hm'.le, ?_, ?_⟩
  · rw [← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ hm'.le
    apply sum_le_sum
    intro z _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hu z).2 (hu z).1
  · apply (div_le_iff₀ hm').mpr
    calc
      _ ≤ ∑ _z : Fin m, (8:ℝ) := sum_le_sum fun z _ => (hu z).2
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

private theorem pair_length {m : ℕ} (hm : 0 < m) {x : ℝ} (u p b : Fin m → ℝ)
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ 8)
    (hp : residueMean (fun z => p z ^ 2) ≤ (projectionCost x)^2)
    (hb : residueMean (fun z => |b z|) ≤ removedCost x) :
    |residueMean (fun z => u z * (p z + b z))| ≤
      Real.sqrt (8 * residueMean u) * projectionCost x + 8 * removedCost x := by
  obtain ⟨hu₀,hu₁,_⟩ := prefix_bounds hm u hu
  have hp' : |residueMean (fun z => u z * p z)| ≤
      Real.sqrt (8 * residueMean u) * projectionCost x := by
    rw [← Real.sqrt_sq_eq_abs]
    refine (Real.sqrt_le_sqrt (pair_square u p)).trans ?_
    rw [Real.sqrt_mul hu₀]
    exact mul_le_mul (Real.sqrt_le_sqrt hu₁)
      (Real.sqrt_le_iff.mpr ⟨by unfold projectionCost; positivity,hp⟩)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb' : |residueMean (fun z => u z * b z)| ≤ 8 * removedCost x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8))
    unfold residueMean
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m), ← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro z _
    rw [abs_mul, abs_of_nonneg (hu z).1]
    exact mul_le_mul_of_nonneg_right (hu z).2 (abs_nonneg _)
  have he : residueMean (fun z => u z * (p z + b z)) =
      residueMean (fun z => u z * p z) + residueMean (fun z => u z * b z) := by
    simp only [residueMean, mul_add, sum_add_distrib, add_div]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hp' hb')

private theorem root_sum {n : ℕ} (c : Fin n → ℝ) {x v : ℝ}
    (hv : 0 ≤ v) (hn : (n : ℝ) ≤ 490 * Real.sqrt x * Real.exp (x/2))
    (hc : (∑ i, c i ^ 2) ≤ 8 * (1001/1000 * v)) :
    (∑ i, c i) ≤ 64 * Real.sqrt (Real.sqrt x) * Real.exp (x/4) * Real.sqrt v := by
  have hcs : (∑ i, c i)^2 ≤ (n:ℝ) * (∑ i, c i ^ 2) := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) c
  have he : (64 * Real.sqrt (Real.sqrt x) * Real.exp (x/4) * Real.sqrt v)^2 =
      4096 * (Real.sqrt x * Real.exp (x/2) * v) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hv,
      sq (Real.exp _), ← Real.exp_add, show x/4+x/4 = x/2 by ring]
    ring
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [he]
  calc
    _ ≤ (490 * Real.sqrt x * Real.exp (x/2)) * (8 * (1001/1000 * v)) :=
      hcs.trans (mul_le_mul hn hc (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    _ = (490 * 8 * (1001/1000)) * (Real.sqrt x * Real.exp (x/2) * v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem pay_coarse {x : ℝ} (hx : 0 ≤ x) :
    (490 * Real.sqrt x * Real.exp (x/2) * 8) * projectionCost x ≤ Reserve.coarse x / 50 := by
  unfold projectionCost Reserve.coarse
  rw [Real.sqrt_mul hx, show 3*x/4-Reserve.a x = x/2 + (x/4-Reserve.a x) by ring,
    Real.exp_add]
  let w := Real.sqrt x * Real.sqrt (Reserve.a x) * Real.exp (x/2) *
    Real.exp (x/4-Reserve.a x)
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ = 35280*w := by unfold w; ring
    _ ≤ 40000*w := mul_le_mul_of_nonneg_right (by norm_num) hw
    _ = _ := by unfold w; ring

private theorem pay_fine (x v : ℝ) :
    (64 * Real.sqrt (Real.sqrt x) * Real.exp (x/4) * Real.sqrt v) * projectionCost x ≤
      Reserve.fine x * Real.sqrt v / 50 := by
  unfold projectionCost Reserve.fine
  rw [show x/2-Reserve.a x = x/4 + (x/4-Reserve.a x) by ring, Real.exp_add]
  let w := Real.sqrt (Real.sqrt x) * Real.sqrt (Reserve.a x) * Real.exp (x/4) *
    Real.exp (x/4-Reserve.a x) * Real.sqrt v
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ = 576*w := by unfold w; ring
    _ ≤ 580*w := mul_le_mul_of_nonneg_right (by norm_num) hw
    _ = _ := by unfold w; ring

private theorem pay_removed (x : ℝ) :
    (490 * Real.sqrt x * Real.exp (x/2)) * (8 * removedCost x) +
      4 * Real.exp (-5*x) = stepLoss x := by
  unfold removedCost stepLoss
  rw [show x/2 - 9 * Reserve.a x / 2 = x/2 + (-9 * Reserve.a x / 2) by ring, Real.exp_add]
  ring

theorem bounds_of_pairing {x v d : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (h : PairingAt x v d) :
    |d| ≤ Reserve.coarse x / 50 + stepLoss x ∧
    |d| ≤ Reserve.fine x * Real.sqrt v / 50 + stepLoss x := by
  obtain ⟨n,m,W,P,B,hm,hn,hw,ht,hp,hb,hd⟩ := h
  let c (i : Fin n) := Real.sqrt (8 * residueMean (W i))
  let p (i : Fin n) := residueMean (fun z => W i z * (P i z + B i z))
  have hs : (∑ i, c i ^ 2) ≤ 8 * (1001/1000 * v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨h₀,h₁,_⟩ := prefix_bounds hm (W i) (hw i)
    exact (Real.sq_sqrt (h₀.trans h₁)).le
  have hc : (∑ i, c i) ≤ 490 * Real.sqrt x * Real.exp (x/2) * 8 := by
    calc
      _ ≤ ∑ _i : Fin n, (8:ℝ) := by
        apply sum_le_sum
        intro i _
        have hh := (prefix_bounds hm (W i) (hw i)).2.2
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hh]⟩
      _ = (n:ℝ) * 8 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by norm_num)
  have he : |∑ i, p i| ≤
      (∑ i, c i) * projectionCost x + (490 * Real.sqrt x * Real.exp (x/2)) *
        (8 * removedCost x) := by
    calc
      _ ≤ ∑ i, |p i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (c i * projectionCost x + 8 * removedCost x) :=
        sum_le_sum fun i _ => pair_length hm (W i) (P i) (B i) (hw i) (hp i) (hb i)
      _ = (∑ i, c i) * projectionCost x + (n:ℝ) * (8 * removedCost x) := by
        rw [sum_add_distrib, ← sum_mul, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hn
          (by unfold removedCost; positivity))
  have h₀ : |d| ≤ (∑ i, c i) * projectionCost x + stepLoss x := by
    have hu : |d| ≤ |d - ∑ i, p i| + |∑ i, p i| := by
      simpa only [sub_add_cancel] using abs_add_le (d - ∑ i, p i) (∑ i, p i)
    have h₁ := hu.trans (add_le_add hd he)
    rw [← pay_removed]
    exact h₁.trans (le_of_eq (by ring))
  have h₁ : 0 ≤ projectionCost x := by unfold projectionCost; positivity
  exact ⟨h₀.trans (add_le_add ((mul_le_mul_of_nonneg_right hc h₁).trans (pay_coarse hx)) le_rfl),
    h₀.trans (add_le_add ((mul_le_mul_of_nonneg_right (root_sum c hv hn hs) h₁).trans
      (pay_fine x v)) le_rfl)⟩

theorem local_of_pairing {g : ℕ → ℝ} (hn : ∀ j, 0 ≤ g j) (h : PairingBounds g) :
    LocalEstimates g := by
  have hl (r : ℕ) (hr : Real.exp shifted ≤ (r : ℝ)) : 0 ≤ Real.log r := by
    have h₀ : 0 ≤ shifted := by
      unfold shifted
      linarith only [Reserve.x₀_bounds.1]
    exact Real.log_nonneg ((Real.one_le_exp_iff.mpr h₀).trans hr)
  refine ⟨hn, ?_, ?_⟩
  · intro r t hr hrt ht
    exact (bounds_of_pairing (hl r hr) (hn _) (h r t hr hrt ht)).1
  · intro r t hr hrt ht
    have he : Real.exp Reserve.x₀ = (Q : ℝ) := by
      unfold Reserve.x₀ Q
      rw [show (40:ℝ) = ((40:ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0:ℝ) < 2)]
      push_cast
      <;> rfl
    have hr' : Real.exp shifted ≤ (r : ℝ) :=
      (Real.exp_le_exp.mpr (show shifted ≤ Reserve.x₀ from sub_le_self _ (by norm_num))).trans
        (he.le.trans (Nat.cast_le.mpr hr))
    exact (bounds_of_pairing (hl r hr') (hn _) (h r t hr' hrt ht)).2

end CollatzDeltaOne.Positive.Single
end
