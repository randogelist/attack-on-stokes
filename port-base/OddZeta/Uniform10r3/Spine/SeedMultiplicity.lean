import OddZeta.Uniform10r3.Spine.Reflections

/-! The two reflections control the orders of one generator of the annihilator
ideal. The exceptional order at zero is resolved by an even test polynomial. -/
noncomputable section
namespace UniformOddZeta
open Polynomial

private theorem seed_generator (L : DualP) (hf : FiniteP L) :
    ∃ P : Poly, P ≠ 0 ∧ KillsP L P ∧ ∀ Q : Poly, KillsP L Q → P ∣ Q := by
  let I : Ideal Poly :=
    { carrier := {P | KillsP L P}
      zero_mem' := by
        intro Q
        rw [zero_mul, map_zero]
      add_mem' := by
        intro P R hP hR Q
        change KillsP L P at hP
        change KillsP L R at hR
        rw [add_mul, map_add, hP Q, hR Q, add_zero]
      smul_mem' := by
        intro a P hP Q
        change KillsP L P at hP
        change L (a * P * Q) = 0
        rw [mul_comm a P, mul_assoc]
        exact hP _ }
  let P := Submodule.IsPrincipal.generator I
  have div : ∀ Q : Poly, KillsP L Q → P ∣ Q := fun Q h =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp h
  obtain ⟨Q, hQ, hk⟩ := hf
  refine ⟨P, ?_, Submodule.IsPrincipal.generator_mem I, div⟩
  intro he
  have hd := div Q hk
  rw [he, zero_dvd_iff] at hd
  exact hQ hd

private theorem seed_mirror_le (L : DualP) (P : Poly)
    (div : ∀ Q : Poly, KillsP L Q → P ∣ Q)
    (A R : Poly) (hA : A ≠ 0) (hR : R ≠ 0) (b : ℝ)
    (hflip : ∀ Q : Poly, L (A * Q.comp (-X + Polynomial.C b)) = - L (A * Q))
    (hk : KillsP L (A * R)) (x : ℝ) :
    P.rootMultiplicity x ≤ A.rootMultiplicity x + R.rootMultiplicity (-x + b) := by
  let Z : Poly := -X + Polynomial.C b
  have hz : Z.comp Z = X := by
    change (-X + Polynomial.C b).comp Z = X
    rw [add_comp, neg_comp, X_comp, C_comp]
    unfold Z
    ring
  have hn : R.comp Z ≠ 0 := by
    intro he
    have hh := congrArg (fun Q : Poly => Q.comp Z) he
    change (R.comp Z).comp Z = (0 : Poly).comp Z at hh
    rw [comp_assoc, hz, comp_X, zero_comp] at hh
    exact hR hh
  have hd : P ∣ A * R.comp Z := by
    apply div
    intro Q
    have hh := hflip (R * Q.comp Z)
    change L (A * (R * Q.comp Z).comp Z) = -L (A * (R * Q.comp Z)) at hh
    rw [mul_comp, comp_assoc, hz, comp_X, ← mul_assoc, ← mul_assoc, hk, neg_zero] at hh
    exact hh
  have hne := mul_ne_zero hA hn
  have hm := rootMultiplicity_le_rootMultiplicity_of_dvd hne hd x
  rw [rootMultiplicity_mul hne] at hm
  have hc : (R.comp Z).rootMultiplicity x = R.rootMultiplicity (-x + b) := by
    simpa [Z] using rootMultiplicity_comp_C_mul_X_add_C R (-1) b x (by simp)
  rwa [hc] at hm

private theorem seed_mirror (L : DualP) (P : Poly) (hp : P ≠ 0) (hk : KillsP L P)
    (div : ∀ Q : Poly, KillsP L Q → P ∣ Q) (ho : IsOddP L) (x : ℝ) :
    P.rootMultiplicity (-x) = P.rootMultiplicity x := by
  have h : ∀ y : ℝ, P.rootMultiplicity y ≤ P.rootMultiplicity (-y) := by
    intro y
    have ht := seed_mirror_le L P div 1 P one_ne_zero hp 0
      (fun Q => by simpa using ho Q) (by simpa using hk) y
    have h1 : (1 : Poly).rootMultiplicity y = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot])
    simpa [h1] using ht
  exact le_antisymm (by simpa using h (-x)) (h x)

private theorem seed_zero_parity (L : DualP) (P : Poly) (hp : P ≠ 0)
    (hk : KillsP L P) (div : ∀ Q : Poly, KillsP L Q → P ∣ Q)
    (ho : IsOddP L) (r : ℕ) (hr : Odd r) :
    P.rootMultiplicity 0 ≠ r + 2 := by
  intro he
  obtain ⟨S, hS, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp 0
  rw [he, map_zero, sub_zero] at hS
  rw [map_zero, sub_zero] at hnd
  let R : Poly := X ^ (r + 1) * S
  have hpr : P = X * R := by
    unfold R
    rw [hS, pow_succ _ (r+1)]
    ring
  have hR : KillsP L (R + R.comp (-X)) := by
    have hX : KillsP L (X * (R + R.comp (-X))) := by
      intro Q
      have hh := ho (P * Q.comp (-X))
      rw [mul_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, hk, neg_zero] at hh
      have e : P.comp (-X) = -(X * R.comp (-X)) := by
        rw [hpr, mul_comp, X_comp, neg_mul]
      rw [e, neg_mul, map_neg, neg_eq_zero] at hh
      rw [mul_add, ← hpr, add_mul, map_add, hk, hh, zero_add]
    intro Q
    obtain ⟨T, ht⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := (0 : ℝ))
    rw [map_zero, sub_zero] at ht
    have hzero : L (R + R.comp (-X)) = 0 := by
      rw [map_add, ho R, add_neg_cancel]
    rw [show Q = X * T + Polynomial.C (Q.eval 0) from (sub_eq_iff_eq_add.mp ht),
      mul_add, map_add, ← mul_assoc, mul_comm _ (X : Poly), hX, zero_add, mul_comm,
      ← Polynomial.smul_eq_C_mul, map_smul, hzero, smul_zero]
  have hev : Even (r + 1) := by
    obtain ⟨k, hk'⟩ := hr
    exact ⟨k + 1, by omega⟩
  have hh : R + R.comp (-X) = X ^ (r + 1) * (S + S.comp (-X)) := by
    unfold R
    rw [mul_comp, X_pow_comp, hev.neg_pow, mul_add]
  obtain ⟨W, hw⟩ := div _ hR
  rw [hh, hS, pow_succ _ (r+1)] at hw
  have heq : S + S.comp (-X) = X * (S * W) := by
    apply mul_left_cancel₀ (pow_ne_zero (r+1) (X_ne_zero (R := ℝ)))
    rw [hw]
    ring
  have h0 := congrArg (fun Q : Poly => Q.eval 0) heq
  change (S + S.comp (-X)).eval 0 = (X * (S * W)).eval 0 at h0
  rw [eval_add, eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_X, zero_mul] at h0
  apply hnd
  have hv : S.eval 0 = 0 := by linarith
  simpa using (dvd_iff_isRoot.mpr (show IsRoot S 0 from hv))

private theorem seed_regular (r m : ℕ) (x : ℝ)
    (hx : x ≠ 0) (hy : x + ((m:ℝ)+1) ≠ 0) (hz : x - (m:ℝ) ≠ 0) :
    (seedA r m).rootMultiplicity x = 0 := by
  apply rootMultiplicity_eq_zero
  unfold IsRoot seedA
  simp only [eval_mul, eval_X, eval_pow, eval_add, eval_C, eval_sub]
  exact mul_ne_zero (mul_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hz)

private theorem seed_left_end (r m : ℕ) (hm : 0 < m) :
    (seedA r m).rootMultiplicity 0 = 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let T : Poly := (X + Polynomial.C ((m:ℝ)+1))^r * (X - Polynomial.C (m:ℝ))^(r+1)
  have ht : ¬ IsRoot T 0 := by
    unfold IsRoot T
    simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X]
    exact mul_ne_zero (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (by linarith))
  have htn : T ≠ 0 := by
    intro he
    exact ht (by rw [he]; simp [IsRoot])
  have hx : (X : Poly).rootMultiplicity 0 = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (0 : ℝ)))
  rw [show seedA r m = X * T by unfold seedA T; ring,
    rootMultiplicity_mul (mul_ne_zero X_ne_zero htn), hx, rootMultiplicity_eq_zero ht, add_zero]

private theorem seed_right_end (r m : ℕ) (hm : 0 < m) :
    (seedA r m).rootMultiplicity (m:ℝ) = r+1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let T : Poly := X * (X + Polynomial.C ((m:ℝ)+1))^r
  have ht : ¬ IsRoot T (m:ℝ) := by
    unfold IsRoot T
    simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X]
    exact mul_ne_zero hm'.ne' (pow_ne_zero _ (by linarith))
  have htn : T ≠ 0 := by
    intro he
    exact ht (by rw [he]; simp [IsRoot])
  change (T * (X - Polynomial.C (m:ℝ))^(r+1)).rootMultiplicity (m:ℝ) = r+1
  rw [rootMultiplicity_mul_X_sub_C_pow htn, rootMultiplicity_eq_zero ht, zero_add]

theorem seed_orders (L : DualP) (r m : ℕ) (hr : Odd r) (hm : 0 < m)
    (ho : IsOddP L) (hf : FiniteP L) (ha : Tests L (seedA r m)) :
    ∃ P : Poly, P ≠ 0 ∧ KillsP L P ∧ P.rootMultiplicity (m:ℝ) ≤ r ∧
      P.eval (-(m:ℝ) - 1) ≠ 0 := by
  obtain ⟨P, hp, hk, div⟩ := seed_generator L hf
  have mir := seed_mirror L P hp hk div ho
  have ha0 : seedA r m ≠ 0 := by
    intro he
    have hh := seed_left_end r m hm
    rw [he, rootMultiplicity_zero] at hh
    omega
  have flip : ∀ Q : Poly,
      L (seedA r m * Q.comp (-X + Polynomial.C (-1:ℝ))) = -L (seedA r m * Q) := by
    intro Q
    simpa only [map_neg, map_one, sub_eq_add_neg] using test_flip L (seedA r m) ha Q
  have hkA : KillsP L (seedA r m * P) := by
    intro Q
    rw [mul_comm _ P, mul_assoc]
    exact hk _
  have bound : ∀ x : ℝ, P.rootMultiplicity x ≤
      (seedA r m).rootMultiplicity x + P.rootMultiplicity (x+1) := by
    intro x
    have h := seed_mirror_le L P div (seedA r m) P ha0 hp (-1) flip hkA x
    rwa [show -x + -1 = -(x+1) by ring, mir] at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have step : ∀ j : ℕ, 0 < j → j ≠ m →
      P.rootMultiplicity (j:ℝ) = P.rootMultiplicity ((j:ℝ)+1) := by
    intro j hj hjm
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hjm' : (j:ℝ) ≠ (m:ℝ) := by exact_mod_cast hjm
    have h1 := bound j
    rw [seed_regular r m j (by linarith) (by linarith) (sub_ne_zero.mpr hjm'), zero_add] at h1
    have h2 := bound (-((j:ℝ)+1))
    rw [seed_regular r m (-((j:ℝ)+1)) (by linarith) (by intro h; apply hjm'; linarith)
      (by linarith), zero_add, show -((j:ℝ)+1)+1 = -(j:ℝ) by ring, mir, mir] at h2
    exact le_antisymm h1 h2
  have tail : ∀ j : ℕ, m+1 ≤ j →
      P.rootMultiplicity (j:ℝ) = P.rootMultiplicity ((m:ℝ)+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Nat.cast_succ, ← step j (by omega) (by omega), ih]
  have hend : P.rootMultiplicity ((m:ℝ)+1) = 0 := by
    obtain ⟨B,hB⟩ := P.exists_max_root hp
    obtain ⟨j,hj⟩ := exists_nat_gt B
    have hle : B < ((m+1+j : ℕ) : ℝ) := by push_cast; linarith
    rw [← tail (m+1+j) (by omega)]
    exact rootMultiplicity_eq_zero (fun he => (not_le.mpr hle) (hB _ he))
  have before : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      P.rootMultiplicity (j:ℝ) = P.rootMultiplicity 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hle
      rw [Nat.cast_succ, ← step j hj (by omega)]
      exact ih (by omega)
  refine ⟨P, hp, hk, ?_, ?_⟩
  · have hmle := bound m
    rw [seed_right_end r m hm, hend, add_zero] at hmle
    have h01 := bound 0
    rw [seed_left_end r m hm, zero_add] at h01
    have h1 := before m hm le_rfl
    by_contra! hbad
    have hd : (X : Poly) ∣ P := by
      by_contra hh
      have hno : ¬IsRoot P 0 := by
        intro he
        exact hh (by simpa using (dvd_iff_isRoot.mpr he))
      have h0 := rootMultiplicity_eq_zero hno
      have hh' := bound (-1)
      rw [seed_regular r m (-1) (by norm_num) (by linarith) (by linarith),
        neg_add_cancel, mir, h0] at hh'
      omega
    obtain ⟨R, he⟩ := hd
    have hn : R ≠ 0 := by
      intro hh
      exact hp (by rw [he, hh, mul_zero])
    have hkr : KillsP L (seedA r m * R) := by
      intro Q
      have heq : seedA r m * R * Q =
          P * ((X + Polynomial.C ((m:ℝ)+1))^r * (X - Polynomial.C (m:ℝ))^(r+1) * Q) := by
        unfold seedA
        rw [he]
        ring
      rw [heq]
      exact hk _
    have hh' := seed_mirror_le L P div (seedA r m) R ha0 hn (-1) flip hkr (-1)
    rw [seed_regular r m (-1) (by norm_num) (by linarith) (by linarith),
      show -(-1:ℝ) + -1 = 0 by norm_num, mir, zero_add] at hh'
    have hdrop : P.rootMultiplicity 0 = 1 + R.rootMultiplicity 0 := by
      have hx : (X : Poly).rootMultiplicity 0 = 1 := by
        simpa using (rootMultiplicity_X_sub_C_self (x := (0 : ℝ)))
      rw [he, rootMultiplicity_mul (mul_ne_zero X_ne_zero hn), hx]
    exact seed_zero_parity L P hp hk div ho r hr (by omega)
  · intro he
    have hh := (rootMultiplicity_pos hp (x := -(m:ℝ)-1)).mpr he
    rw [show -(m:ℝ)-1 = -((m:ℝ)+1) by ring, mir, hend] at hh
    omega

end UniformOddZeta
