import RRHerglotzFrontier.Spine.Lift
import RRHerglotzFrontier.Spine.Control

/-!
BX33–34. Transfer the uniform grid perturbation bound through the exact
rational certificate. The arithmetic comparison is isolated in GridBound.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open scoped BigOperators

def GridBound : Prop :=
  ∀ (L : Input) (M m : ℕ), eligible L M → m ≤ M → ∀ x : Fin m → ℝ,
    |quad (realGrid L.code M) m x - quad (exactGrid L) m x -
      (1 / (M : ℝ)^2) * normSq x| ≤ 23 / (100*(M : ℝ)^2) * normSq x

private theorem rrNormNonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x := by
  unfold normSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem rrNormPos {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < normSq x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  unfold normSq
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private theorem rrCastNe {n : ℕ} (x : Fin n → ℚ) (hx : x ≠ 0) :
    (fun i => (x i : ℝ)) ≠ 0 := by
  intro h
  apply hx
  funext i
  have hi : (x i : ℝ) = 0 := congrFun h i
  change x i = 0
  exact_mod_cast hi

private theorem rrCastLt {a b : ℚ} (h : (a : ℝ) < (b : ℝ)) : a < b := by
  exact_mod_cast h

private def rrPad {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  if h : i.val < n then x ⟨i.val, h⟩ else 0

private def rrEmbed {n m : ℕ} (h : n ≤ m) : Fin n ↪ Fin m where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  inj' := by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val m) he)

private theorem rrPadEmbed {n m : ℕ} (h : n ≤ m) (x : Fin n → ℝ) (i : Fin n) :
    rrPad m x (rrEmbed h i) = x i := by
  change (if hi : i.val < n then x ⟨i.val, hi⟩ else 0) = x i
  rw [dif_pos i.isLt]

private theorem rrSumEmbed {n m : ℕ} (h : n ≤ m) (g : Fin m → ℝ)
    (hg : ∀ i : Fin m, n ≤ i.val → g i = 0) :
    (∑ i, g i) = ∑ i : Fin n, g (rrEmbed h i) := by
  have hs : (∑ i ∈ Finset.univ.map (rrEmbed h), g i) = ∑ i : Fin m, g i := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    apply hg
    by_contra! hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [← hs, Finset.sum_map]

private theorem rrPadNorm {n m : ℕ} (h : n ≤ m) (x : Fin n → ℝ) :
    normSq (rrPad m x) = normSq x := by
  unfold normSq
  rw [rrSumEmbed h (fun i => (rrPad m x i)^2) (by
    intro i hi
    simp [rrPad, not_lt.mpr hi])]
  simp only [rrPadEmbed]

private theorem rrPadQuad {n m : ℕ} (h : n ≤ m)
    (A : ℕ → ℕ → ℝ) (x : Fin n → ℝ) :
    quad A m (rrPad m x) = quad A n x := by
  unfold quad
  rw [rrSumEmbed h (fun i => ∑ j : Fin m, rrPad m x i * A i.val j.val * rrPad m x j)
    (by intro i hi; simp [rrPad, not_lt.mpr hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rrSumEmbed h (fun j => rrPad m x (rrEmbed h i) *
    A (rrEmbed h i).val j.val * rrPad m x j) (by
      intro j hj
      simp [rrPad, not_lt.mpr hj])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rrPadEmbed, rrPadEmbed]
  <;> rfl

private theorem rrScale (a b t u : ℝ) :
    a / (b*t^2) * u = (a/b) * (u/t^2) := by ring

private theorem rrRatio {n m k : ℕ} (x : Fin k → ℝ) (hn : 0 < n) (hnm : n ≤ m) :
    normSq x / (m : ℝ)^2 ≤ normSq x / (n : ℝ)^2 := by
  exact div_le_div_of_nonneg_left (rrNormNonneg x) (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)) (by exact_mod_cast hnm) 2)

private theorem rrWord (hb : GridBound) (L : Input) (M n : ℕ)
    (he : eligible L M) (hn : n ≤ M) (x : Fin n → ℝ) :
    |quad (realGrid L.code M) n x - quad (exactGrid L) n x -
      normSq x / (M : ℝ)^2| ≤ 23/100 * (normSq x / (M : ℝ)^2) := by
  have h := hb L M n he hn x
  rw [rrScale 23 100, show 1 / (M : ℝ)^2 * normSq x = normSq x / (M : ℝ)^2 by ring] at h
  exact h

private theorem rrInputError (hc : E09) (L : Input) (m : ℕ)
    (he : eligible L m) (x : Fin m → ℝ) (hx : x ≠ 0) :
    |quad (exactGrid L) m x - approxQuad L m x| <
      21/100 * (normSq x / (m : ℝ)^2) := by
  have h := (hc L m he).2.2.2.2.2 x hx
  rw [rrScale 21 100] at h
  exact h

private theorem rrTau (m : ℕ) (u : ℝ) :
    (tau m : ℝ) * u = 54/100 * (u / (m : ℝ)^2) := by
  unfold tau
  push_cast
  ring

private theorem rrSuccessKernel (hc : E09) (L : Input) (m : ℕ)
    (he : eligible L m) (hp : Check L m) (x : Fin m → ℝ) :
    -(75/100 : ℝ) * (normSq x / (m : ℝ)^2) ≤ quad (exactGrid L) m x := by
  by_cases hx : x = 0
  · subst x
    simp [normSq, quad]
  have hcert := cert_nonneg_real L m hp x
  rw [rrTau] at hcert
  have heq := (abs_lt.mp (rrInputError hc L m he x hx)).1
  linarith only [hcert, heq]

private theorem rrSuccessMargin (hc : E09) (hb : GridBound) (L : Input) (m : ℕ)
    (he : eligible L m) (hp : Check L m) (n : ℕ) (hn : eligible L n)
    (hnm : n ≤ m) (x : Fin n → ℝ) :
    normSq x / (50*(n : ℝ)^2) ≤ quad (realGrid L.code n) n x := by
  have hn0 : 0 < n := by unfold eligible at hn; omega
  have hk := rrSuccessKernel hc L m he hp (rrPad m x)
  rw [rrPadNorm hnm, rrPadQuad hnm] at hk
  have hr := rrRatio x hn0 hnm
  have hw := (abs_le.mp (rrWord hb L n n hn le_rfl x)).1
  rw [show normSq x / (50*(n : ℝ)^2) = 1/50 * (normSq x / (n : ℝ)^2) by ring]
  linarith only [hk, hr, hw]

private theorem rrPassOfMargin (L : Input) (n : ℕ) (hn : eligible L n)
    (h : ∀ x : Fin n → ℝ,
      normSq x / (50*(n : ℝ)^2) ≤ quad (realGrid L.code n) n x) :
    Pass L.code n := by
  have hn0 : 0 < n := by unfold eligible at hn; omega
  refine (S01Core.pass_iff_strict L.code n).mpr ⟨hn0, ?_⟩
  intro v hv
  have hp := rrNormPos _ (rrCastNe v hv)
  have ht := lt_of_lt_of_le (div_pos hp (by positivity : 0 < 50*(n : ℝ)^2))
    (h (fun i => (v i : ℝ)))
  apply rrCastLt
  simpa only [S01Core.form, Rat.cast_zero, Rat.cast_sum, Rat.cast_mul, quad, realGrid] using ht

private theorem rrEnergyScale (L : Input) (m : ℕ) (v w : Fin m → ℚ) (d : ℚ)
    (hd : ∀ i, w i = d * v i) :
    certEnergy L m w = d^2 * certEnergy L m v := by
  have hf : (∑ i, ∑ j, w i * reconstructed L m i j * w j) =
      d^2 * (∑ i, ∑ j, v i * reconstructed L m i j * v j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun j _ => by rw [hd i, hd j]; ring
  have hs : (∑ i, (w i)^2) = d^2 * ∑ i, (v i)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hd i]; ring
  unfold certEnergy
  rw [hf, hs]
  ring

private theorem rrNegativeKernel (hc : E09) (L : Input) (m : ℕ)
    (he : eligible L m) (u : Fin m → ℤ)
    (hu : (fun i => (u i : ℚ)) ≠ 0)
    (h : certEnergy L m (fun i => (u i : ℚ)) ≤ 0) :
    quad (exactGrid L) m (fun i => ((u i : ℚ) : ℝ)) <
      -(33/100 : ℝ) * (normSq (fun i => ((u i : ℚ) : ℝ)) / (m : ℝ)^2) := by
  have hh : (certEnergy L m (fun i => (u i : ℚ)) : ℝ) ≤ 0 := by exact_mod_cast h
  have hcert : approxQuad L m (fun i => ((u i : ℚ) : ℝ)) +
      (tau m : ℝ) * normSq (fun i => ((u i : ℚ) : ℝ)) ≤ 0 := by
    simpa only [certEnergy, approxQuad, normSq, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_pow] using hh
  rw [rrTau] at hcert
  have heq := (abs_lt.mp (rrInputError hc L m he _ (rrCastNe _ hu))).2
  linarith only [heq, hcert]

private theorem rrNegativeWord (hb : GridBound) (L : Input) (m M : ℕ)
    (he : eligible L m) (hM : 2*m ≤ M) (x : Fin m → ℝ)
    (hk : quad (exactGrid L) m x < -(33/100 : ℝ) * (normSq x / (m : ℝ)^2)) :
    quad (realGrid L.code M) m x < -(9 : ℝ)*normSq x / (400*(m : ℝ)^2) := by
  have hm0 : 0 < m := by unfold eligible at he; omega
  have hmM : m ≤ M := by omega
  have heM : eligible L M := le_trans he hmM
  have hr := rrRatio x (by omega : 0 < 2*m) hM
  have hw := (abs_le.mp (rrWord hb L M m heM hmM x)).2
  rw [show normSq x / (((2*m : ℕ) : ℝ)^2) =
    1/4 * (normSq x / (m : ℝ)^2) by push_cast; ring] at hr
  rw [show -(9 : ℝ)*normSq x / (400*(m : ℝ)^2) =
    -(9/400 : ℝ) * (normSq x / (m : ℝ)^2) by ring]
  linarith only [hr, hw, hk]

private theorem rrWitness (hc : E09) (hb : GridBound) (L : Input) (m : ℕ)
    (he : eligible L m) (z : Node L m → ℚ) (hz : z ≠ 0) (hs : score L m z ≤ 0) :
    ∃ (D : ℕ) (u : Fin m → ℤ), 0 < D ∧ Mixed u ∧
      (∀ i, (u i : ℚ) = (D : ℚ) * liftVec L m z i) ∧
      ∀ M : ℕ, 2*m ≤ M →
        extendedScore L.code u M ≤
          -(9 : ℚ) * (∑ i, (u i : ℚ)^2) / (400*(m : ℚ)^2) ∧ ¬ Pass L.code M := by
  have hm : 2 ≤ m := (max_le_iff.mp he).1
  have hW := (hc L m he).2.2.2.2.1
  have hx := liftVec_ne_zero L m hW z hz
  obtain ⟨D, u, hD, hu⟩ := clear_vector_nat (liftVec L m z)
  have hz' : (fun i => (u i : ℚ)) ≠ 0 := by
    intro h0
    apply hx
    funext i
    have hi : (D : ℚ) * liftVec L m z i = 0 := (hu i).symm.trans (congrFun h0 i)
    exact (mul_eq_zero.mp hi).resolve_left (by positivity)
  have hcert : certEnergy L m (fun i => (u i : ℚ)) ≤ 0 := by
    rw [rrEnergyScale L m (liftVec L m z) (fun i => (u i : ℚ)) D hu,
      ← score_lift]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs
  have hk := rrNegativeKernel hc L m he u hz' hcert
  have htail (M : ℕ) (hM : 2*m ≤ M) :
      extendedScore L.code u M <
        -(9 : ℚ) * (∑ i, (u i : ℚ)^2) / (400*(m : ℚ)^2) := by
    have ht := rrNegativeWord hb L m M he hM _ hk
    apply rrCastLt
    unfold extendedScore
    unfold quad realGrid normSq at ht
    push_cast at ht ⊢
    exact ht
  have hneg (M : ℕ) (hM : 2*m ≤ M) : extendedScore L.code u M < 0 := by
    apply lt_of_lt_of_le (htail M hM)
    rw [div_eq_mul_inv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  refine ⟨D, u, hD, mixed_of_negative L u (2*m) (by omega) (hneg _ le_rfl),
    hu, ?_⟩
  intro M hM
  exact ⟨(htail M hM).le, rejects L.code u M (by omega) (hneg M hM)⟩

/-- The strict, quantitative forward implication from (C24). -/
theorem score_margin (hc : E09) (hb : GridBound) (L : Input) (m M : ℕ)
    (he : eligible L m) (hM : 2*m ≤ M) (hp : Pass L.code M)
    (z : Node L m → ℚ) (hz : z ≠ 0) :
    9 * (∑ i, (liftVec L m z i)^2) / (400*(m : ℚ)^2) < score L m z := by
  let v := liftVec L m z
  let x : Fin m → ℝ := fun i => (v i : ℝ)
  have hx : x ≠ 0 := rrCastNe v (liftVec_ne_zero L m (hc L m he).2.2.2.2.1 z hz)
  have hm0 : 0 < m := by unfold eligible at he; omega
  have hmM : m ≤ M := by omega
  have hpos : 0 ≤ quad (realGrid L.code M) m x := by
    have hu : 0 ≤ (S01Core.block L.code M v : ℝ) :=
      Rat.cast_nonneg.mpr (S01Core.block_nonneg hp hmM v)
    simpa only [S01Core.block, quad, realGrid, x, Rat.cast_sum, Rat.cast_mul] using hu
  have hr := rrRatio x (by omega : 0 < 2*m) hM
  rw [show normSq x / (((2*m : ℕ) : ℝ)^2) =
    1/4 * (normSq x / (m : ℝ)^2) by push_cast; ring] at hr
  have hw := (abs_le.mp (rrWord hb L M m (le_trans he hmM) hmM x)).2
  have heq := (abs_lt.mp (rrInputError hc L m he x hx)).2
  rw [score_lift]
  apply rrCastLt
  have hs : (certEnergy L m v : ℝ) = approxQuad L m x + (tau m : ℝ) * normSq x := by
    simp only [certEnergy, approxQuad, normSq, x, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_pow]
  have hl : ((9 * (∑ i, (v i)^2) / (400*(m : ℚ)^2) : ℚ) : ℝ) =
      9/400 * (normSq x / (m : ℝ)^2) := by
    unfold normSq x
    push_cast
    ring
  change ((9 * (∑ i, (v i)^2) / (400*(m : ℚ)^2) : ℚ) : ℝ) < (certEnergy L m v : ℝ)
  rw [hl, hs, rrTau]
  linarith only [hpos, hw, hr, heq]

/-- Assemble the four clauses of the frozen E10. -/
theorem certificate (hc : E09) (hb : GridBound) : E10 := by
  intro L m he
  refine ⟨score_lift L m, ?_, ?_, rrWitness hc hb L m he⟩
  · intro M hM hp z hz
    by_contra! hbad
    obtain ⟨D, u, _, _, _, htail⟩ := rrWitness hc hb L m he z hz hbad
    exact (htail M hM).2 hp
  · intro hp n hn hnm
    have h := rrSuccessMargin hc hb L m he hp n hn hnm
    exact ⟨rrPassOfMargin L n hn h, h⟩

end URHConditional.RRHerglotzFrontier
end
