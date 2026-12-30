import CollatzDeltaOne.Single.Spine.Pivot

/-!
Qualitative route, separate from the numerical estimate. BlockInput
states finite estimates on the retained blocks from UniformPositive.md.
The histogram exponent, tail summation and steering are discharged here.
-/
namespace CollatzDeltaOne.Single
open CollatzUniformPrefixBound Filter Topology Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

def loss (t : ℕ) : ℝ := err t / (6 * (2:ℝ)^t)

def debit (s : ℕ) : ℝ :=
  (s:ℝ)^3 * (1/(s:ℝ)^5 + ∑ t ∈ Ico s (2*s+1), loss t)

/-- Index s is the length of the final free block, not the total length.
For the paper construction use F s y = F_(s-K)(y). -/
def BlockInput : Prop :=
  ∃ F : ℕ → ℕ → ℝ, ∀ᶠ s in atTop,
    (∃ d i : ℕ, ∀ y : ℕ, 0 < y → y ≡ i [MOD 3^d] → 1/2 ≤ F s y) ∧
    (∀ y : ℕ, 0 < y → ∃ t : ℕ, s ≤ t ∧ F s y ≤ Inverse.atNode t y) ∧
    (∀ y : ℕ, 0 < y → F s y - F (s+1) y ≤ debit s)

theorem loss_bound : ∀ᶠ s : ℕ in atTop, ∀ t : ℕ, s ≤ t → loss t ≤ 1/(s:ℝ)^6 := by
  obtain ⟨C,_,hc⟩ := joint_of_primitive 7 (primitive_decay (7+3))
  obtain ⟨k,hk⟩ := exists_nat_ge C
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (1:ℕ)] with s hks hs
  intro t ht
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hst : (s:ℝ) ≤ t := Nat.cast_le.mpr ht
  have hks' : (k:ℝ) ≤ s := Nat.cast_le.mpr hks
  have hct : C ≤ (t:ℝ) := hk.trans (hks'.trans hst)
  have ht' : (0:ℝ) < t := hp.trans_le hst
  have hl := hc t (hs.trans ht)
  have he : 0 ≤ err t := by
    unfold err
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  unfold loss
  rw [div_le_div_iff₀ (by positivity : 0 < 6*(2:ℝ)^t) (pow_pos hp 6)]
  apply le_of_mul_le_mul_left _ ht'
  calc
    _ ≤ (t:ℝ) * (err t * (t:ℝ)^6) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.le hst 6) he) ht'.le
    _ = (t:ℝ)^7 * err t := by ring
    _ ≤ C * 2^t := hl
    _ ≤ (t:ℝ) * (1 * (6 * 2^t)) := by
      linarith only [mul_le_mul_of_nonneg_right hct (by positivity : (0:ℝ) ≤ 2^t),
        mul_nonneg ht'.le (by positivity : (0:ℝ) ≤ 2^t)]

private theorem telescope_step {z : ℝ} (hz : 1 ≤ z) :
    z^3 * (1/z^5 + (z+1)*(1/z^6)) ≤ 6/z - 6/(z+1) := by
  have hp : 0 < z := by linarith only [hz]
  calc
    _ = ((2*z+1)*(z+1))/(z^3*(z+1)) := by field_simp <;> ring
    _ ≤ (6*z^2)/(z^3*(z+1)) :=
      div_le_div_of_nonneg_right (by nlinarith only [hz,sq_nonneg (z-1)]) (by positivity)
    _ = _ := by field_simp <;> ring

theorem debit_bound : ∀ᶠ s : ℕ in atTop, debit s ≤ 6/(s:ℝ) - 6/((s:ℝ)+1) := by
  filter_upwards [loss_bound,eventually_ge_atTop (1:ℕ)] with s hl hs
  have hu : (∑ t ∈ Ico s (2*s+1), loss t) ≤ ((s:ℝ)+1)*(1/(s:ℝ)^6) := by
    calc
      _ ≤ ∑ _t ∈ Ico s (2*s+1), (1/(s:ℝ)^6) :=
        sum_le_sum fun t ht => hl t (mem_Ico.mp ht).1
      _ = _ := by
        rw [sum_const,Nat.card_Ico,show 2*s+1-s=s+1 by omega,nsmul_eq_mul,
          Nat.cast_add,Nat.cast_one]
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hsum := add_le_add (le_refl (1/(s:ℝ)^5)) hu
  exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s) 3)).trans
    (telescope_step hs')

theorem positive_of_blocks (h : BlockInput) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (hF.and (debit_bound.and (eventually_ge_atTop (24:ℕ))))
  have hk : (24:ℝ) ≤ K := by exact_mod_cast (hK K le_rfl).2.2
  obtain ⟨d,i,hi⟩ := (hK K le_rfl).1.1
  apply positive_of_class d i
  intro y hy hr
  have he : ∀ j : ℕ, F K y - F (K+j) y ≤ 6/(K:ℝ) - 6/((K+j:ℕ):ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hnext := hK (K+j) (Nat.le_add_right _ _)
      have hd := (hnext.1.2.2 y hy).trans hnext.2.1
      rw [Nat.add_succ,Nat.cast_succ]
      linarith only [ih,hd]
  have hsmall : 6/(K:ℝ) ≤ 1/4 :=
    (div_le_iff₀ (by linarith only [hk] : (0:ℝ) < K)).mpr (by linarith only [hk])
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t,ht,hu⟩ := (hK (K+N) (Nat.le_add_right _ _)).1.2.1 y hy
  refine ⟨t,(Nat.le_add_left _ _).trans ht,?_⟩
  have hn : (0:ℝ) ≤ 6/((K+N:ℕ):ℝ) := by positivity
  linarith only [hi y hy hr,he N,hu,hsmall,hn]

end
end CollatzDeltaOne.Single
