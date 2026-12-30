import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Collision
import CollatzDeltaOne.Positive.Single.Stopped.Spine.Pairing

/-!
The retained projection in NC113 at B = 0. Fin m has its cyclic additive
group structure. A prefix mass has an unnormalized transform. A density
is transformed with a factor 1/m. Orthogonality gives both versions of
Parseval below. The application still needs the actual prefix masses,
the projection identity, the primitive transform estimate on retained
frequencies, and the offset, conditional moment and reciprocal weight bounds.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1700000

section Cyclic
variable {m : ℕ} [NeZero m]

def spectrum (f : Fin m → ℝ) (χ : AddChar (Fin m) ℂ) : ℂ :=
  ∑ z, (f z : ℂ) * χ z

private theorem characters (i j : Fin m) :
    (∑ χ : AddChar (Fin m) ℂ, χ i * conj (χ j)) = if i = j then (m:ℂ) else 0 := by
  calc
    _ = ∑ χ : AddChar (Fin m) ℂ, χ (i-j) := by
      refine sum_congr rfl ?_
      intro χ _
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    _ = _ := by rw [AddChar.sum_apply_eq_ite,Fintype.card_fin]; simp only [sub_eq_zero]

private theorem expanded (f : Fin m → ℝ) (χ : AddChar (Fin m) ℂ) :
    ((‖spectrum f χ‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (f i:ℂ) * (f j:ℂ) * (χ i * conj (χ j)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold spectrum
  rw [map_sum, sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [map_mul, Complex.conj_ofReal]
  ring

theorem mass_parseval (f : Fin m → ℝ) :
    ∑ χ : AddChar (Fin m) ℂ, ‖spectrum f χ‖^2 = (m:ℝ) * ∑ z, f z ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [expanded]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum, characters]
  rw [sum_eq_single i]
  · rw [if_pos rfl, Complex.ofReal_pow]
    ring
  · intro j _ hj
    rw [if_neg (Ne.symm hj), mul_zero]
  · simp

theorem density_parseval (p : Fin m → ℝ) :
    ∑ χ : AddChar (Fin m) ℂ, ‖spectrum p χ / (m:ℂ)‖^2 =
      residueMean (fun z => p z ^ 2) := by
  simp_rw [norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, mass_parseval]
  unfold residueMean
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp <;> ring

/-- Prefix masses α, weights w, retained frequencies keep, and the
conditional transform T. Vanishing on the complement allows a bound
on T only on the frequencies which survive the projection. -/
def WeightedProjection (x : ℝ) (p : Fin m → ℝ) : Prop :=
  ∃ (B s : ℕ) (w : Fin B → ℝ) (α : Fin B → Fin m → ℝ)
    (keep : AddChar (Fin m) ℂ → Prop) (T : Fin B → AddChar (Fin m) ℂ → ℂ),
    (s:ℝ) ≤ 164/1000 * Real.exp x ∧
    (∀ b, 0 < w b) ∧
    (∑ b, 1 / w b) ≤ 1 + Real.pi * Real.sqrt s ∧
    AtomBounds (Reserve.a x) w α ∧
    (∀ χ, ¬keep χ → spectrum p χ = 0) ∧
    (∀ χ, keep χ → spectrum p χ / (m:ℂ) = ∑ b, spectrum (α b) χ * T b χ) ∧
    (∀ χ, keep χ → ∀ b, ‖T b χ‖ ≤ Real.exp (-Reserve.a x))

private theorem weighted_mode {B : ℕ} (w : Fin B → ℝ) (hw : ∀ b, 0 < w b)
    (A T : Fin B → ℂ) (a : ℝ) (ht : ∀ b, ‖T b‖ ≤ Real.exp (-a)) :
    ‖∑ b, A b * T b‖ ^ 2 ≤
      (∑ b, 1 / w b) * (∑ b, w b * ‖A b‖ ^ 2) * Real.exp (-a) ^ 2 := by
  have h₁ : ‖∑ b, A b * T b‖ ≤ (∑ b, ‖A b‖) * Real.exp (-a) := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum ?_
    intro b _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ht b) (norm_nonneg _)
  have h₂ : (∑ b, ‖A b‖)^2 ≤ (∑ b, 1 / w b) * (∑ b, w b * ‖A b‖^2) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun b _ => div_nonneg zero_le_one (hw b).le)
      (fun b _ => mul_nonneg (hw b).le (sq_nonneg _)) ?_
    intro b _
    rw [← mul_assoc, one_div, inv_mul_cancel₀ (hw b).ne', one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

private theorem projected_energy {B : ℕ} (w : Fin B → ℝ) (hw : ∀ b, 0 < w b)
    (α : Fin B → Fin m → ℝ) (p : Fin m → ℝ) (a : ℝ)
    (keep : AddChar (Fin m) ℂ → Prop) (T : Fin B → AddChar (Fin m) ℂ → ℂ)
    (hz : ∀ χ, ¬keep χ → spectrum p χ = 0)
    (hd : ∀ χ, keep χ → spectrum p χ / (m:ℂ) = ∑ b, spectrum (α b) χ * T b χ)
    (ht : ∀ χ, keep χ → ∀ b, ‖T b χ‖ ≤ Real.exp (-a)) :
    residueMean (fun z => p z ^ 2) ≤ (∑ b, 1 / w b) *
      (∑ b, w b * ((m:ℝ) * ∑ z, α b z ^ 2)) * Real.exp (-a)^2 := by
  have hw' : 0 ≤ ∑ b, 1 / w b :=
    sum_nonneg fun b _ => div_nonneg zero_le_one (hw b).le
  have he : (∑ χ : AddChar (Fin m) ℂ, ∑ b, w b * ‖spectrum (α b) χ‖ ^ 2) =
      ∑ b, w b * ((m:ℝ) * ∑ z, α b z ^ 2) := by
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro b _
    rw [← mul_sum, mass_parseval]
  rw [← density_parseval, ← he, mul_sum, sum_mul]
  refine sum_le_sum ?_
  intro χ _
  by_cases hk : keep χ
  · rw [hd χ hk]
    exact weighted_mode w hw (fun b => spectrum (α b) χ) (fun b => T b χ) a (ht χ hk)
  · rw [hz χ hk, zero_div, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg hw'
      (sum_nonneg fun b _ => mul_nonneg (hw b).le (sq_nonneg _))) (sq_nonneg _)

end Cyclic

private theorem masks {s x : ℝ} (hx : 55/2 ≤ x) (hs : s ≤ 164/1000 * Real.exp x) :
    1 + Real.pi * Real.sqrt s ≤ 7/5 * Real.exp (x/2) := by
  have hr : Real.sqrt s ≤ 41/100 * Real.exp (x/2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow,sq (Real.exp _),← Real.exp_add,show x/2+x/2 = x by ring]
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  have he : 10 ≤ Real.exp (x/2) := by
    linarith only [hx,Real.add_one_le_exp (x/2)]
  have hp : Real.pi * Real.sqrt s ≤ (315/100) * (41/100 * Real.exp (x/2)) :=
    mul_le_mul (by linarith only [Real.pi_lt_d2]) hr (Real.sqrt_nonneg _) (by norm_num)
  linarith only [he,hp]

private theorem envelope {x s : ℝ} (hx : 55/2 ≤ x) (hs : s ≤ 164/1000 * Real.exp x) :
    (1 + Real.pi * Real.sqrt s) * (2 * (152/100) * (2 + 18 * Reserve.a x)) *
      Real.exp (-Reserve.a x)^2 ≤ (projectionCost x)^2 := by
  have ha : 34 ≤ Reserve.a x := by
    unfold Reserve.a
    nlinarith only [hx,sq_nonneg (x-55/2)]
  have ha₀ : 0 ≤ Reserve.a x := by linarith only [ha]
  have hc : 2 * (152/100) * (2 + 18 * Reserve.a x) ≤ 56 * Reserve.a x := by
    linarith only [ha]
  have he : (projectionCost x)^2 =
      81 * (Real.exp (x/2) * Reserve.a x) * Real.exp (-Reserve.a x)^2 := by
    unfold projectionCost
    rw [sub_eq_add_neg,Real.exp_add,mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha₀,
      sq (Real.exp (x/4)),← Real.exp_add,show x/4+x/4 = x/2 by ring]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (7/5 * Real.exp (x/2)) * (56 * Reserve.a x) :=
      mul_le_mul (masks hx hs) hc (by positivity) (by positivity)
    _ = (7/5 * 56) * (Real.exp (x/2) * Reserve.a x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem retained_bound {m : ℕ} [NeZero m] {x : ℝ} {p : Fin m → ℝ}
    (hx : 55/2 ≤ x) (h : WeightedProjection x p) :
    residueMean (fun z => p z ^ 2) ≤ (projectionCost x)^2 := by
  obtain ⟨B,s,w,α,keep,T,hs,hw,hi,ha,hz,hd,ht⟩ := h
  have hc := atom_energy (Nat.pos_of_ne_zero (NeZero.ne m)) hw ha
  have he := projected_energy w hw α p (Reserve.a x) keep T hz hd ht
  have h₀ : 0 ≤ ∑ b, w b * ((m:ℝ) * ∑ z, α b z ^ 2) :=
    sum_nonneg fun b _ => mul_nonneg (hw b).le
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  have hi₀ : 0 ≤ 1 + Real.pi * Real.sqrt s :=
    (sum_nonneg (fun b _ => div_nonneg zero_le_one (hw b).le)).trans hi
  exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hi hc h₀ hi₀)
    (sq_nonneg _)).trans (envelope hx hs))

/-- The arithmetic data used by the local pairing proof, with the
retained mean square replaced by the corresponding Fourier data. -/
def FourierPairingAt (x v d : ℝ) : Prop :=
  ∃ (n m : ℕ) (hm : 0 < m) (W P B : Fin n → Fin m → ℝ),
    (n : ℝ) ≤ 490 * Real.sqrt x * Real.exp (x/2) ∧
    (∀ i z, 0 ≤ W i z ∧ W i z ≤ 8) ∧
    (∑ i, residueMean (W i)) ≤ 1001/1000 * v ∧
    (∀ i, @WeightedProjection m ⟨hm.ne'⟩ x (P i)) ∧
    (∀ i, residueMean (fun z => |B i z|) ≤ removedCost x) ∧
    |d - ∑ i, residueMean (fun z => W i z * (P i z + B i z))| ≤
      4 * Real.exp (-5*x)

def FourierPairingBounds (g : ℕ → ℝ) : Prop :=
  ∀ r t : ℕ, Real.exp shifted ≤ (r : ℝ) → r ≤ t → 100*t ≤ 101*r →
    FourierPairingAt (Real.log r) (g (805*r/1000)) (g t-g r)

theorem pairing_of_fourier {g : ℕ → ℝ} (h : FourierPairingBounds g) :
    PairingBounds g := by
  intro r t hr hrt ht
  obtain ⟨n,m,hm,W,P,B,hn,hw,hs,hp,hb,hd⟩ := h r t hr hrt ht
  letI : NeZero m := ⟨hm.ne'⟩
  have hr₀ := (Real.exp_pos _).trans_le hr
  have hx : 55/2 ≤ Real.log r := by
    have hh := (Real.le_log_iff_exp_le hr₀).mpr hr
    unfold shifted at hh
    linarith only [Reserve.x₀_bounds.1,hh]
  exact ⟨n,m,W,P,B,hm,hn,hw,hs,fun i => retained_bound hx (hp i),hb,hd⟩

end CollatzDeltaOne.Positive.Single.Steering
end
