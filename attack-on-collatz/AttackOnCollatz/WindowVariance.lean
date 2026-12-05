import AttackOnCollatz.ArithmeticFinite

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

def backwardWindow (X H n : ℕ) : Finset ℕ :=
  (starts X).filter (fun m => m<n ∧ n≤m+H)

theorem mangoldtWindow_eq_backward_sum (X H n : ℕ) :
    mangoldtWindow X H n =
      (∑ m ∈ backwardWindow X H n, ArithmeticFunction.vonMangoldt m) /
        ((X : ℝ)*(H : ℝ)) := by
  classical
  unfold mangoldtWindow arithmeticPush
  calc
    _ = ∑ m ∈ starts X, if m<n ∧ n≤m+H then
          (ArithmeticFunction.vonMangoldt m : ℝ)/((X : ℝ)*(H : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hw : m<n ∧ n≤m+H
      · simp only [arithmeticShiftKernel, if_pos hw, mangoldtInputWeight,
          div_eq_mul_inv, mul_inv_rev]
        ring
      · simp [arithmeticShiftKernel, hw]
    _ = ∑ m ∈ backwardWindow X H n,
          (ArithmeticFunction.vonMangoldt m : ℝ)/((X : ℝ)*(H : ℝ)) := by
      rw [backwardWindow, Finset.sum_filter]
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

theorem backwardWindow_card_le (X H n : ℕ) :
    (backwardWindow X H n).card ≤ H := by
  have hsub : backwardWindow X H n ⊆ Finset.Icc (n-H) (n-1) := by
    intro m hm
    have hh := (Finset.mem_filter.mp hm).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  by_cases hn : n=0
  · have hempty : backwardWindow X H n = ∅ := by
      ext m
      simp [backwardWindow, hn]
    simp [hempty]
  · omega

/-- A pointwise bound valid including the truncated boundary windows. -/
theorem mangoldtWindow_bounds (X H n : ℕ) (hX : 2≤X) (hH : 0<H) :
    0 ≤ mangoldtWindow X H n ∧
      mangoldtWindow X H n ≤ Real.log (X : ℝ)/(X : ℝ) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0<X by omega)
  have hh : 0 < (H : ℝ) := by exact_mod_cast hH
  have hlog : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  rw [mangoldtWindow_eq_backward_sum]
  constructor
  · exact div_nonneg (Finset.sum_nonneg
      (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (mul_nonneg hx.le hh.le)
  · have hsum : (∑ m ∈ backwardWindow X H n, ArithmeticFunction.vonMangoldt m) ≤
        (H : ℝ)*Real.log (X : ℝ) := by
      calc
        _ ≤ ∑ _m ∈ backwardWindow X H n, Real.log (X : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (show 0<m by omega))
              (by exact_mod_cast hm'.2))
        _ = ((backwardWindow X H n).card : ℝ)*Real.log (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (backwardWindow_card_le X H n)) hlog
    apply (div_le_iff₀ (mul_pos hx hh)).mpr
    calc
      _ ≤ (H : ℝ)*Real.log (X : ℝ) := hsum
      _ = Real.log (X : ℝ)/(X : ℝ)*((X : ℝ)*(H : ℝ)) := by
        field_simp [hx.ne'] <;> ring

theorem uniformMass_bounds (X n : ℕ) :
    0≤uniformMass X n ∧ uniformMass X n≤(X : ℝ)⁻¹ := by
  by_cases hn : n ∈ starts X
  · simp only [uniformMass, if_pos hn]
    exact ⟨by positivity, le_rfl⟩
  · simp only [uniformMass, if_neg hn]
    exact ⟨le_rfl, by positivity⟩

theorem window_boundary_point (X H n : ℕ) (hX : 2≤X) (hH : 0<H) :
    |mangoldtWindow X H n-uniformMass X n| ≤
      (1+Real.log (X : ℝ))/(X : ℝ) := by
  obtain ⟨h0,h1⟩ := mangoldtWindow_bounds X H n hX hH
  obtain ⟨hu0,hu1⟩ := uniformMass_bounds X n
  calc
    _ ≤ |mangoldtWindow X H n|+|-uniformMass X n| := by
      simpa only [sub_eq_add_neg] using abs_add_le (mangoldtWindow X H n) (-uniformMass X n)
    _ = mangoldtWindow X H n+uniformMass X n := by
      rw [abs_neg, abs_of_nonneg h0, abs_of_nonneg hu0]
    _ ≤ Real.log (X : ℝ)/(X : ℝ)+(X : ℝ)⁻¹ := add_le_add h1 hu1
    _ = _ := by ring

/-- Exact subtraction of the initial segment in a von Mangoldt window. -/
theorem psi_interval_difference (a H : ℕ) :
    chebyshevPsi (a+H)-chebyshevPsi a =
      ∑ m ∈ Finset.Icc (a+1) (a+H), ArithmeticFunction.vonMangoldt m := by
  classical
  have hs : starts a ⊆ starts (a+H) := by
    intro m hm
    have hh := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨hh.1, by omega⟩
  have hdiff : starts (a+H) \ starts a = Finset.Icc (a+1) (a+H) := by
    ext m
    simp only [Finset.mem_sdiff, starts, Finset.mem_Icc]
    omega
  have hsum : (∑ m ∈ starts (a+H) \ starts a, ArithmeticFunction.vonMangoldt m) +
      (∑ m ∈ starts a, ArithmeticFunction.vonMangoldt m) =
      ∑ m ∈ starts (a+H), ArithmeticFunction.vonMangoldt m := Finset.sum_sdiff hs
  rw [hdiff] at hsum
  unfold chebyshevPsi
  linarith

def intervalError (H a : ℕ) : ℝ :=
  chebyshevPsi (a+H)-chebyshevPsi a-(H : ℝ)

theorem window_interior_point (X H n : ℕ)
    (hX : 2≤X) (hH : 0<H) (hn₁ : H+2≤n) (hn₂ : n≤X) :
    |mangoldtWindow X H n-uniformMass X n| =
      |intervalError H (n-H-1)|/((X : ℝ)*(H : ℝ)) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0<X by omega)
  have hh : 0 < (H : ℝ) := by exact_mod_cast hH
  let a := n-H-1
  have hw : backwardWindow X H n = Finset.Icc (a+1) (a+H) := by
    ext m
    simp only [backwardWindow, Finset.mem_filter, starts, Finset.mem_Icc, a]
    omega
  rw [mangoldtWindow_eq_backward_sum, hw, ← psi_interval_difference]
  have hn : n ∈ starts X := Finset.mem_Icc.mpr ⟨by omega, hn₂⟩
  rw [uniformMass, if_pos hn]
  change |(chebyshevPsi (a+H)-chebyshevPsi a)/((X : ℝ)*(H : ℝ)) -
      (X : ℝ)⁻¹| = |intervalError H a|/((X : ℝ)*(H : ℝ))
  have he : (chebyshevPsi (a+H)-chebyshevPsi a)/((X : ℝ)*(H : ℝ)) -
      (X : ℝ)⁻¹ = intervalError H a/((X : ℝ)*(H : ℝ)) := by
    unfold intervalError
    field_simp [hx.ne', hh.ne'] <;> ring
  rw [he, abs_div, abs_of_nonneg (mul_nonneg hx.le hh.le)]

/-- Finite Cauchy–Schwarz plus the boundary budget. No RH premise here. -/
theorem native_mangoldtWindowVarianceBound : MangoldtWindowVarianceBound := by
  intro X H hX hH hHX
  classical
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0<X by omega)
  have hh : 0 < (H : ℝ) := by exact_mod_cast hH
  let I := Finset.Icc (H+2) X
  let S := starts (X+H)
  let B := S \ I
  let f : ℕ → ℝ := fun n => |mangoldtWindow X H n-uniformMass X n|
  let g : ℕ → ℕ := fun n => n-H-1
  let V := mangoldtWindowVariance X H
  have hI : I ⊆ S := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcardI : I.card ≤ X := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hcardB : B.card ≤ 2*H+1 := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset hI, starts_card]
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hg : Set.InjOn g (I : Set ℕ) := by
    intro a ha b hb he
    have ha' := Finset.mem_Icc.mp (show a∈I from ha)
    have hb' := Finset.mem_Icc.mp (show b∈I from hb)
    dsimp [g] at he
    omega
  have hsub : I.image g ⊆ starts X := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩
  have hvar : (∑ n ∈ I, (intervalError H (g n))^2) ≤ V := by
    calc
      _ = ∑ a ∈ I.image g, (intervalError H a)^2 :=
        (Finset.sum_image hg).symm
      _ ≤ _ := by
        change (∑ a ∈ I.image g, (intervalError H a)^2) ≤
          ∑ a ∈ starts X, (intervalError H a)^2
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => sq_nonneg _)
  have hV : 0 ≤ V := by
    dsimp [V, mangoldtWindowVariance]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun n => |intervalError H (g n)|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul] at hcs
  have hsq : (∑ n ∈ I, |intervalError H (g n)|)^2 ≤ (X : ℝ)*V := by
    calc
      _ ≤ (∑ n ∈ I, (intervalError H (g n))^2) * (I.card : ℝ) := hcs
      _ ≤ V * (I.card : ℝ) := mul_le_mul_of_nonneg_right hvar (by positivity)
      _ ≤ V * (X : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcardI) hV
      _ = _ := mul_comm _ _
  have hi : (∑ n ∈ I, f n) ≤ Real.sqrt (V/((X : ℝ)*(H : ℝ)^2)) := by
    calc
      _ = ∑ n ∈ I, |intervalError H (g n)|/((X : ℝ)*(H : ℝ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        exact window_interior_point X H n hX hH hn'.1 hn'.2
      _ = (∑ n ∈ I, |intervalError H (g n)|)/((X : ℝ)*(H : ℝ)) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ Real.sqrt (V/((X : ℝ)*(H : ℝ)^2)) := by
        apply Real.le_sqrt_of_sq_le
        rw [div_pow]
        apply (div_le_div_iff₀ (by positivity : 0<((X : ℝ)*(H : ℝ))^2)
          (by positivity : 0<(X : ℝ)*(H : ℝ)^2)).mpr
        have hmul := mul_le_mul_of_nonneg_right hsq
          (by positivity : 0≤(X : ℝ)*(H : ℝ)^2)
        calc
          _ ≤ ((X : ℝ)*V)*((X : ℝ)*(H : ℝ)^2) := hmul
          _ = _ := by ring
  have hc : 0 ≤ (1+Real.log (X : ℝ))/(X : ℝ) := by
    have hl := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
    positivity
  have hb : (∑ n ∈ B, f n) ≤
      (2*(H : ℝ)+1)*(1+Real.log (X : ℝ))/(X : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ B, (1+Real.log (X : ℝ))/(X : ℝ) :=
        Finset.sum_le_sum (fun n _ => window_boundary_point X H n hX hH)
      _ = (B.card : ℝ)*((1+Real.log (X : ℝ))/(X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2*(H : ℝ)+1)*((1+Real.log (X : ℝ))/(X : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardB) hc
      _ = _ := by ring
  have hsplit : (∑ n ∈ B, f n)+(∑ n ∈ I, f n) = ∑ n ∈ S, f n :=
    Finset.sum_sdiff hI
  change (∑ n ∈ S, f n) ≤ _
  rw [← hsplit]
  calc
    _ ≤ (2*(H : ℝ)+1)*(1+Real.log (X : ℝ))/(X : ℝ) +
        Real.sqrt (V/((X : ℝ)*(H : ℝ)^2)) := add_le_add hb hi
    _ = _ := by dsimp [V]; ring

/-- Entire finite arithmetic window budget, without either former finite
reindexing / variance-bound assumption. -/
theorem native_windowDefect_le_budget (X H : ℕ)
    (hX : 2≤X) (hH : 0<H) (hHX : H<X) :
    windowDefect X H ≤
      |1-chebyshevTheta X/(X : ℝ)| +
      2*primeLogDeficit X/(X : ℝ) + nonPrimeMangoldtMass X/(X : ℝ) +
      (Real.sqrt (mangoldtWindowVariance X H/((X : ℝ)*(H : ℝ)^2)) +
        (2*(H : ℝ)+1)*(1+Real.log (X : ℝ))/(X : ℝ)) :=
  (windowDefect_le_variance_budget native_primeWindowKernelIdentity
    native_mangoldtWindowVarianceBound X H hX hH hHX).trans
      (add_le_add_right (primeMangoldtDefect_le_log_budget X hX) _)

end AttackOnCollatz
