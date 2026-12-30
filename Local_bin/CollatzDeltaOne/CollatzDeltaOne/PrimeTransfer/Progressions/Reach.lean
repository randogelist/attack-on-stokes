import CollatzDeltaOne.PrimeTransfer.Residue

/-! Reach complete affine families by a fixed forward time. The part q
of the modulus coprime to six is handled by finite permutations. -/
namespace CollatzDeltaOne.PrimeTransfer.Progressions
open CollatzAP CollatzDensity
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Line (A : ℕ → ℕ) (D c : ℕ) : Prop :=
  ∃ i : ℕ, ∀ t : ℕ, ∃ u : ℕ, orbit i (A u) = D*t + c

variable {A : ℕ → ℕ} {q : ℕ}

lemma first_line (u v q b : ℕ) :
    Line (fun t => 2^u*(3^v*q)*t + b) (3^(oddSteps u b + v)*q) (orbit u b) := by
  refine ⟨u,fun t => ⟨t,?_⟩⟩
  dsimp only
  rw [mul_assoc (2^u), orbit_affine_lift, pow_add]
  ring

lemma next_line {h c : ℕ} (hl : Line A (3^h*q) c) (h2 : Nat.Coprime 2 q)
    (e : ℕ) (he : e ≤ 1) :
    ∃ z, Line A (3^(e+h)*q) z ∧ 2*z ≡ 3^e*c+e [MOD q] ∧
      (∀ s ≤ h, 3^s ∣ c+1 → e = 1 → 3^(s+1) ∣ z+1) := by
  let D := 3^h*q
  have hd : D % 2 = 1 := by
    have hh : Nat.Coprime 2 D :=
      ((show Nat.Coprime 2 3 by decide).pow_right h).mul_right h2
    exact Nat.odd_iff.mp (Nat.coprime_two_left.mp hh)
  obtain ⟨b,hb⟩ : ∃ b : ℕ, (D*b+c)%2 = e := by
    by_cases h : c%2 = e
    · exact ⟨0,by simpa⟩
    · exact ⟨1,by rw [mul_one]; omega⟩
  let x := D*b+c
  let z := H x
  have eq : 2*z = 3^e*x + e := by
    change x%2 = e at hb
    change 2*H x = _
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · have heq := Nat.mod_add_div x 2
      rw [H,if_pos hb,pow_zero,one_mul]
      omega
    · have heq : (3*x+1)%2 = 0 := by omega
      rw [H,if_neg (by omega),pow_one]
      exact Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr heq)
  have odd : oddSteps 1 x = e := by
    change x%2 = e at hb
    simp [oddSteps,hb]
    split <;> omega
  obtain ⟨i,hi⟩ := hl
  refine ⟨z,⟨1+i,?_⟩,?_,?_⟩
  · intro t
    obtain ⟨u,hu⟩ := hi (2*t+b)
    refine ⟨u,?_⟩
    rw [orbit_add, hu, show 3^h*q*(2*t+b)+c = 2^1*(D*t)+x by dsimp [x,D]; ring,
        orbit_affine_lift, odd, pow_add]
    change 3^e*(D*t) + z = _
    dsimp [D]
    ring
  · have hm : x ≡ c [MOD q] := by
      have hh : q ∣ D*b := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact (Nat.modEq_zero_iff_dvd.mpr hh).add_right c |>.trans (by rw [zero_add])
    rw [eq]
    exact (hm.mul_left _).add_right _
  · intro s hs hc he
    have hh : 3^s ∣ x+1 := by
      change 3^s ∣ D*b+c+1
      rw [add_assoc]
      exact dvd_add ((pow_dvd_pow 3 hs).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) hc
    have eq' : 2*(z+1) = 3*(x+1) := by rw [he,pow_one] at eq; omega
    have hp : Nat.Coprime (3^(s+1)) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
    apply hp.dvd_of_dvd_mul_left
    rw [eq', pow_succ']
    exact Nat.mul_dvd_mul_left _ hh

def Reach (A : ℕ → ℕ) (q r : ℕ) : Prop :=
  ∃ h c, Line A (3^h*q) c ∧ c ≡ r [MOD q]

lemma reach_congr {x y : ℕ} (hx : Reach A q x) (h : x ≡ y [MOD q]) :
    Reach A q y := by
  obtain ⟨k,c,hl,hc⟩ := hx
  exact ⟨k,c,hl,hc.trans h⟩

/-- On a finite set a one-to-one choice of next state is onto. -/
lemma reverse_step {R : ℕ → Prop} (hq : 0 < q)
    (hc : ∀ {x y}, R x → x ≡ y [MOD q] → R y)
    {k l d : ℕ} (hl : Nat.Coprime l q)
    (hf : ∀ x, R x → ∃ y, R y ∧ k*y ≡ l*x+d [MOD q]) :
    ∀ y, R y → ∃ x, R x ∧ k*y ≡ l*x+d [MOD q] := by
  let S := {a : Fin q // R a.val}
  have ex (x : S) : ∃ y : S, k*y.val.val ≡ l*x.val.val+d [MOD q] := by
    obtain ⟨z,hz,he⟩ := hf x.val.val x.property
    exact ⟨⟨⟨z%q,Nat.mod_lt _ hq⟩,hc hz (Nat.mod_modEq z q).symm⟩,
      ((Nat.mod_modEq z q).mul_left k).trans he⟩
  choose f h using ex
  have inj : Function.Injective f := by
    intro x y he
    have he' := h x
    rw [he] at he'
    have hm := Nat.ModEq.add_right_cancel' d (he'.symm.trans (h y))
    have hr := Nat.ModEq.cancel_left_of_coprime hl.symm.gcd_eq_one hm
    exact Subtype.ext (Fin.ext (hr.eq_of_lt_of_lt x.val.isLt y.val.isLt))
  intro y hy
  let z : S := ⟨⟨y%q,Nat.mod_lt _ hq⟩,hc hy (Nat.mod_modEq y q).symm⟩
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj z
  have he := h x
  rw [hx] at he
  exact ⟨x.val.val,x.property,((Nat.mod_modEq y q).symm.mul_left k).trans he⟩

lemma forward (h2 : Nat.Coprime 2 q) (e : ℕ) (he : e ≤ 1)
    (x : ℕ) (hx : Reach A q x) :
    ∃ y, Reach A q y ∧ 2*y ≡ 3^e*x+e [MOD q] := by
  obtain ⟨h,c,hl,hc⟩ := hx
  obtain ⟨z,hz,hm,_⟩ := next_line hl h2 e he
  exact ⟨z,⟨_,_,hz,Nat.ModEq.refl _⟩,hm.trans ((hc.mul_left _).add_right _)⟩

lemma all_reached (hq : 0 < q) (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    {r : ℕ} (hr : Reach A q r) : ∀ a, Reach A q a := by
  have twice (x : ℕ) (hx : Reach A q x) : Reach A q (2*x) := by
    obtain ⟨y,hy,he⟩ := reverse_step hq (@reach_congr A q) (k := 2) (l := 3^0)
      (d := 0) (h3.pow_left _) (forward h2 0 (by decide)) x hx
    rw [pow_zero,one_mul,add_zero] at he
    exact reach_congr hy he.symm
  have triple (x : ℕ) (hx : Reach A q x) : Reach A q (3*x+1) := by
    obtain ⟨y,hy,he⟩ := forward h2 1 (by decide) x hx
    exact reach_congr (twice y hy) he
  have step (x : ℕ) (hx : Reach A q x) : Reach A q (x+1) := by
    obtain ⟨y,hy,he⟩ := reverse_step hq (@reach_congr A q) (k := 1) (d := 1) h3
      (fun z hz => ⟨_,triple z hz,by rw [one_mul]⟩) x hx
    rw [one_mul] at he
    -- The words 3*(2*u)+1 and 2*(3*u+1) differ by one.
    obtain ⟨u,hu,heu⟩ := reverse_step hq (@reach_congr A q) (k := 1) (d := 0) h2
      (fun z hz => ⟨_,twice z hz,by rw [one_mul,add_zero]⟩) y hy
    rw [one_mul,add_zero] at heu
    refine reach_congr (twice _ (triple u hu)) ?_
    have hm := (he.trans ((heu.mul_left 3).add_right 1)).add_right 1
    rw [show 3*(2*u)+1+1 = 2*(3*u+1) by ring] at hm
    exact hm.symm
  have after (i : ℕ) : Reach A q (r+i) := by
    induction i with
    | zero => exact hr
    | succ i ih => exact step _ ih
  intro a
  have le : r ≤ q*r+a := (Nat.le_mul_of_pos_left _ hq).trans (by omega)
  have hh := after (q*r+a-r)
  rw [Nat.add_sub_of_le le] at hh
  exact reach_congr hh (by unfold Nat.ModEq; rw [Nat.mul_add_mod])

/-- Prescribe a residue modulo q and a common suffix of s ones in parity.
The suffix forces the output to be -1 modulo 3^s. -/
theorem suffix (hq : 0 < q) (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    {r : ℕ} (hr : Reach A q r) (s a : ℕ) :
    ∃ h c, s ≤ h ∧ Line A (3^h*q) c ∧ c ≡ a [MOD q] ∧ 3^s ∣ c+1 := by
  induction s generalizing a with
  | zero =>
    obtain ⟨h,c,hl,hc⟩ := all_reached hq h2 h3 hr a
    exact ⟨h,c,Nat.zero_le _,hl,hc,by simp⟩
  | succ s ih =>
    obtain ⟨x,_,hx⟩ := reverse_step hq (@reach_congr A q) (k := 2) (l := 3^1)
      (d := 1) (h3.pow_left _) (forward h2 1 (by decide)) a (all_reached hq h2 h3 hr a)
    obtain ⟨h,c,hs,hl,hc,hd⟩ := ih x
    obtain ⟨z,hz,hm,hu⟩ := next_line hl h2 1 (by decide)
    have he := hm.trans (((hc.mul_left (3^1)).add_right 1).trans hx.symm)
    exact ⟨1+h,z,by omega,hz,Nat.ModEq.cancel_left_of_coprime h2.symm.gcd_eq_one he,
      hu s hs hd rfl⟩

#print axioms suffix
end CollatzDeltaOne.PrimeTransfer.Progressions
