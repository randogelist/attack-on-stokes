import CollatzReciprocal20.Spine.CarryRecords

/-!
For fixed pair counts and modulus a signed record of g carries
determines the incoming state modulo 4^g. No bound on the final
state, counts or carry sizes is needed for this implication.
-/

namespace CollatzRS20
set_option maxHeartbeats 1500000

private theorem carry_bezout (g : ℕ) : ∃ z : ℤ, (4 : ℤ)^g = 1 + 3*z := by
  induction g with
  | zero => exact ⟨0, by norm_num⟩
  | succ g ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨1 + 4*z, by rw [pow_succ, hz]; ring⟩

private theorem carry_cancel_three (g n : ℕ) (x : ℤ)
    (h : (4 : ℤ)^g ∣ 3^n * x) : (4 : ℤ)^g ∣ x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ' (3 : ℤ) n, mul_assoc] at h
    obtain ⟨q,hq⟩ := h
    obtain ⟨z,hz⟩ := carry_bezout g
    apply ih
    refine ⟨3^n * x - z*q, ?_⟩
    calc
      _ = (4 : ℤ)^g * (3^n*x) - z * (3 * (3^n*x)) := by rw [hz]; ring
      _ = _ := by rw [hq]; ring

/-- Two paths with the same pair counts and signed record have the
same initial residue. The interval is half-open and may be empty. -/
theorem carryRecordOf_congruence (x y : ℕ → ℤ) (c : ℕ → ℕ) (f h : ℕ → ℤ)
    (D u g : ℕ)
    (hx : ∀ t : ℕ, u ≤ t → t < u+g → 4*x (t+1) = 3^(c t)*x t + (D : ℤ)*f t)
    (hy : ∀ t : ℕ, u ≤ t → t < u+g → 4*y (t+1) = 3^(c t)*y t + (D : ℤ)*h t)
    (hr : carryRecordOf f u g = carryRecordOf h u g) :
    (4 : ℤ)^g ∣ x u - y u := by
  induction g generalizing u with
  | zero => simp
  | succ g ih =>
    rw [carryRecordOf, carryRecordOf] at hr
    obtain ⟨he,hr'⟩ := List.cons.inj hr
    have ht : (4 : ℤ)^g ∣ x (u+1) - y (u+1) :=
      ih (u+1) (fun t hl hu => hx t (by omega) (by omega))
        (fun t hl hu => hy t (by omega) (by omega)) hr'
    have hstep : (3 : ℤ)^(c u) * (x u - y u) = 4 * (x (u+1) - y (u+1)) := by
      have h₁ := hx u le_rfl (by omega)
      have h₂ := hy u le_rfl (by omega)
      rw [he] at h₁
      rw [mul_sub, mul_sub, h₁, h₂]
      ring
    apply carry_cancel_three _ (c u)
    obtain ⟨q,hq⟩ := ht
    exact ⟨q, by rw [hstep, hq, pow_succ' (4 : ℤ) g, mul_assoc]⟩

/-- Choose one witness for each realized record. The result is a single
decoder independent of the path. A fixed sign σ allows either sign of
the initial coefficient. Unused records may take arbitrary values. -/
theorem carry_decoder_exists (D u g : ℕ) (c : ℕ → ℕ) (σ : ℤ) :
    ∃ decode : List ℤ → ℕ, ∀ (x f : ℕ → ℤ) (p : ℕ),
      (∀ t : ℕ, u ≤ t → t < u+g → 4*x (t+1) = 3^(c t)*x t + (D : ℤ)*f t) →
      σ * x u = (p : ℤ) → decode (carryRecordOf f u g) = p % 4^g := by
  classical
  let P (w : List ℤ) (y : ℕ → ℤ) : Prop := ∃ h : ℕ → ℤ,
    (∀ t : ℕ, u ≤ t → t < u+g → 4*y (t+1) = 3^(c t)*y t + (D : ℤ)*h t) ∧
      carryRecordOf h u g = w
  have ho (w : List ℤ) : ∃ y : ℕ → ℤ, (∃ z, P w z) → P w y := by
    by_cases hw : ∃ z, P w z
    · obtain ⟨z,hz⟩ := hw
      exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => 0, fun h => (hw h).elim⟩
  choose rep hrep using ho
  refine ⟨fun w => ((↑(σ * rep w u) : ZMod (4^g))).val, ?_⟩
  intro x f p hx hp
  let w := carryRecordOf f u g
  obtain ⟨h,hy,hr⟩ := hrep w ⟨x, f, hx, rfl⟩
  have hd := carryRecordOf_congruence (rep w) x c h f D u g hy hx hr
  have hm : (↑((4 : ℕ)^g) : ℤ) ∣ σ * (rep w u - x u) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact dvd_mul_of_dvd_right hd _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, mul_sub, hp, Int.cast_sub,
    Int.cast_natCast, sub_eq_zero] at hm
  change ((↑(σ * rep w u) : ZMod (4^g))).val = p % 4^g
  rw [hm, ZMod.val_natCast]

/-- In the short-block bound the decoder hypothesis is discharged by
the concrete recurrences on one common interval and one fixed sequence
of pair counts there. Each word may supply its own path and carries. -/
theorem carry_block_budget_of_paths {g K J b : ℕ} (hg : 27 * K * 24^J ≤ g+3)
    (hb : ¬ 4 ∣ b) (D u : ℕ) (c : ℕ → ℕ) (σ : ℤ)
    (s : Finset (BWord (2 * 4^g)))
    (h : ∀ w ∈ s, ∃ x f : ℕ → ℤ,
      (∀ t : ℕ, u ≤ t → t < u+(g+3) → 4*x (t+1) = 3^(c t)*x t + (D : ℤ)*f t) ∧
      σ * x u = (↑(b * 3 ^ wordOnes w) : ℤ) ∧
      (∀ t < g+3, |f (u+t)| ≤ 6) ∧
      (∑ t ∈ Finset.range (g+3), if f (u+t) = 0 then 0 else 1) ≤ J) :
    K * s.card ≤ 4^(4^g) := by
  obtain ⟨decode,hdecode⟩ := carry_decoder_exists D u (g+3) c σ
  apply carry_block_budget hg hb decode s
  intro w hw
  obtain ⟨x,f,hx,hp,ha,hj⟩ := h w hw
  exact ⟨f,u,ha,hj,hdecode x f _ hx hp⟩

end CollatzRS20
