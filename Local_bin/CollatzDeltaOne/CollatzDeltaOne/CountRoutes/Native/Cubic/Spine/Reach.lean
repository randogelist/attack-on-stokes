import CollatzDeltaOne.CountRoutes.Native.Cubic.Spine.Blocks

/-! Match the first s+1 digits by a terminal doubling, then fill
the other 2s−1 digits by the affine blocks. -/
namespace CollatzDeltaOne.CountRoutes.Native.Cubic
open CollatzDeltaOne.Positive CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem correct {A B c u v : ℕ} (hc : c % 3 ≠ 0)
    (h : A ≡ B [MOD 3^u]) :
    ∃ w < (3:ℕ)^v, A ≡ B + 3^u*c*w [MOD 3^(u+v)] := by
  let N := 3^(u+v)
  let m := 3^v
  have hn : 0 < N := by unfold N; positivity
  have hm : 0 < m := by unfold m; positivity
  have hN : A+N*B ≡ A [MOD N] := by
    rw [Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
  have hb : B ≤ A+N*B :=
    (Nat.le_mul_of_pos_left B hn).trans (Nat.le_add_left _ _)
  have he : B ≡ A+N*B [MOD 3^u] :=
    h.symm.trans (hN.symm.of_dvd (pow_dvd_pow _ (Nat.le_add_right u v)))
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hb).mp he
  obtain ⟨i,_,hi⟩ := Shortcut.turn hc (by decide : (1:ℕ) % 3 ≠ 0)
    (show m = 3^v from rfl)
  let w := (2^i*t) % m
  have hw : c*w ≡ t [MOD m] := by
    refine ((Nat.mod_modEq _ m).mul_left c).trans ?_
    rw [← Nat.mul_assoc]
    have h₁ := (hi.of_dvd (dvd_mul_left m 3)).mul_right t
    rw [Nat.one_mul] at h₁
    exact h₁
  refine ⟨w, Nat.mod_lt _ hm, hN.symm.trans ?_⟩
  rw [ht, Nat.mul_assoc (3^u) c]
  change B + 3^u*t ≡ B + 3^u*(c*w) [MOD 3^(u+v)]
  rw [pow_add (3:ℕ) u v]
  exact (hw.symm.mul_left' (3^u)).add_left B

private theorem terminal {s h S₀ : ℕ} (hh : 0 < h) (hu : S₀ % 3 ≠ 0)
    (l y : ℕ) :
    ∃ k, l ≤ k ∧ k < l+4*3^s ∧ 4*2^k ≡ S₀+3^(4*h)*y [MOD 3^(s+1)] := by
  have hp (j : ℕ) : 4*2^j % 3 ≠ 0 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, ← Nat.mul_assoc]; omega
  have hd : 3 ∣ 3^(4*h)*y :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : 4*h ≠ 0)) y
  have hx : (S₀+3^(4*h)*y) % 3 ≠ 0 := by omega
  obtain ⟨i,hi,he⟩ := Shortcut.turn (hp l) hx (show 3^s = 3^s from rfl)
  refine ⟨l+i, Nat.le_add_right _ _, Nat.add_lt_add_left hi _, ?_⟩
  rw [pow_add (2:ℕ) l i, ← Nat.mul_assoc 4, pow_succ' (3:ℕ) s]
  exact he

/-- Cover all residue classes at the given precision, including nonunits. -/
theorem reach {s b h R : ℕ} (hs : 0 < s) (hh : 0 < h)
    (hr : 4*h+R ≤ 3*s) (hq : (3:ℕ)^(2*s-1) ≤ (radix b)^h) (y : ℕ) :
    ∃ z, z ≡ y [MOD 3^R] ∧ ∃ k < width s b h + 4*3^s, orbit k z = 4 := by
  obtain ⟨c,hc,ha⟩ := phase hs
  obtain ⟨S₀,hu,fill⟩ := digits ha b h
  obtain ⟨k,hk,hk',he⟩ := terminal (s := s) hh (hu hh) (width s b h) y
  obtain ⟨w,hw,hw'⟩ := correct (v := 2*s-1) hc he
  rw [show s+1+(2*s-1) = 3*s by omega] at hw'
  obtain ⟨S,ht,hS⟩ := fill w (hw.trans_le hq)
  have heq : 4*2^k ≡ S+3^(4*h)*y [MOD 3^(3*s)] := by
    rw [Nat.add_right_comm S₀] at hw'
    exact hw'.trans (hS.symm.add_right _)
  obtain ⟨z,hz,ho⟩ := (ht.extend hk).realize (heq.of_dvd (pow_dvd_pow _ hr))
  exact ⟨z,hz,k,hk',ho⟩

end CollatzDeltaOne.CountRoutes.Native.Cubic
