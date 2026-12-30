import CollatzDeltaOne.PrimeTransfer.Progressions.Lift

/-! Uniformly bounded forward routes from an arbitrary fixed progression. -/
namespace CollatzDeltaOne.PrimeTransfer.Progressions
open CollatzAP CollatzDensity Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Routes (A : ℕ → ℕ) : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, n%2=1 → ∃ j ≤ D, ∃ t : ℕ, orbit j (A t) = H n

lemma pivot_lb (j n : ℕ) : j ≤ pivot j n := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => rw [pivot]; omega

lemma pivot_home (n : ℕ) (ho : n%2 = 1) (j : ℕ) :
    orbit (2*j+1) (pivot j n) = H n := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [show 2*(j+1)+1 = (2*j+2)+1 by omega,orbit_succ,Component.even_route n ho,
      h_double]

theorem bounded {q : ℕ} (hq : 0 < q) (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    {A : ℕ → ℕ} {a : ℕ} (ha : Reach A q a) : Routes A := by
  obtain ⟨s,r,hr,hd⟩ := choose_stride hq
  choose h c hs hl he hu using fun x : Fin q => suffix hq h2 h3 ha s x.val
  unfold Line at hl
  choose i hi using hl
  let f (x : Fin q) := c x + i x + 3^(h x)*r
  let B := univ.sup f
  refine ⟨B+2*(B+3^s+B)+1,?_⟩
  intro n hn
  obtain ⟨j,hj,hz⟩ := bounded_pivot_residue s (3^s-1) (pivot B n)
  let z := pivot j (pivot B n)
  let x : Fin q := ⟨z%q,Nat.mod_lt _ hq⟩
  have hb : c x + i x + 3^(h x)*r ≤ B := le_sup (f := f) (mem_univ x)
  have hz' : z ≡ c x [MOD 3^s] := by
    have hh : z ≡ 3^s-1 [MOD 3^s] := hz
    have hh' := hh.add_right 1
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 3))] at hh'
    have h₀ : 3^s ≡ 0 [MOD 3^s] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    exact Nat.ModEq.add_right_cancel' 1
      (hh'.trans (h₀.trans (Nat.modEq_zero_iff_dvd.mpr (hu x)).symm))
  obtain ⟨k,hk,hc,hm⟩ := lift_residue h2 h3 hr hd z (c x) hz' (h x) (hs x)
  have hq' : pivot k z ≡ c x [MOD q] :=
    hm.trans ((Nat.mod_modEq z q).symm.trans (he x).symm)
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul (h3.pow_left (h x))).mp ⟨hc,hq'⟩
  have lb : c x ≤ pivot k z :=
    (show c x ≤ B by omega).trans
      ((pivot_lb B n).trans ((pivot_ge j _).trans (pivot_ge k _)))
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' lb).mp hmod.symm
  obtain ⟨u,hut⟩ := hi x t
  rw [← ht,Nat.sub_add_cancel lb] at hut
  refine ⟨(2*(k+(j+B))+1)+i x,by omega,u,?_⟩
  rw [orbit_add,hut]
  unfold z
  rw [← pivot_add,← pivot_add, Nat.add_assoc k j B,pivot_home n hn]

theorem all_routes (m b : ℕ) (hm : 0 < m) : Routes (fun t => m*t+b) := by
  obtain ⟨u,w,hw,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have hw' : w ≠ 0 := by intro h; rw [h,mul_zero] at he; omega
  obtain ⟨v,q,hq,hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw' 3 (by decide)
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr hq
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr hw
  rw [hf] at h2
  have hpos : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega,mul_zero] at hf
    exact hw' hf
  rw [he,hf]
  exact bounded hpos (Nat.coprime_mul_iff_right.mp h2).2 h3
    (a := orbit u b) ⟨_,_,first_line u v q b,Nat.ModEq.refl _⟩

#print axioms all_routes
end CollatzDeltaOne.PrimeTransfer.Progressions
