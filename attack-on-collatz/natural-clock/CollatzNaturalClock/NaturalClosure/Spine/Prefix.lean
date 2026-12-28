import CollatzNaturalClock.NaturalClosure.Spine.Parity

namespace CollatzNaturalClock.BX106a

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 1000000

def valid (n a w : ℕ) : Prop :=
  oddCount w (2*n) + a = n ∧ ∀ i : ℕ, i ≤ n → oddCount w (2*i) ≤ i

noncomputable def completions (n a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (4^n)).filter (valid n a)

/-- Solve the odd affine change of coordinates one binary digit at a time. -/
theorem affine_lift (b q l z : ℕ) (hz : z < 2^l) :
    ∃ t : ℕ, t < 2^l ∧ (b + 3^q*t) % 2^l = z := by
  have ho : (3:ℕ)^q % 2 = 1 := by
    induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ, Nat.mul_mod, ih] <;> rfl
  induction l generalizing b z with
  | zero =>
    rw [pow_zero] at hz
    refine ⟨0, by decide, ?_⟩
    rw [pow_zero, Nat.mod_one]
    omega
  | succ l ih =>
    rw [pow_succ] at hz ⊢
    obtain ⟨u,hu,he⟩ : ∃ u : ℕ, u ≤ 1 ∧ (b+3^q*u)%2 = z%2 := by
      by_cases hh : b%2=z%2
      · exact ⟨0,by decide,by simpa using hh⟩
      · exact ⟨1,by decide,by rw [mul_one]; omega⟩
    obtain ⟨t,ht,hr⟩ := ih ((b+3^q*u)/2) (z/2) (by omega)
    refine ⟨u+2*t,by omega,?_⟩
    let x := (b+3^q*u)/2 + 3^q*t
    have hh := Nat.mod_add_div x (2^l)
    change x % 2^l = z/2 at hr
    rw [hr] at hh
    have heq : b + 3^q*(u+2*t) = z + (2^l*2)*(x/2^l) := by
      have hb := Nat.mod_add_div (b+3^q*u) 2
      rw [he] at hb
      calc
        _ = (b+3^q*u) + 2*(3^q*t) := by ring
        _ = z%2 + 2*x := by unfold x; omega
        _ = z%2 + 2*(z/2 + 2^l*(x/2^l)) := by rw [hh]
        _ = (z%2 + 2*(z/2)) + (2^l*2)*(x/2^l) := by ring
        _ = _ := by rw [Nat.mod_add_div]
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

theorem site_add (x r i : ℕ) : site x (r+i) = site (site x r) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg shortcut ih

theorem odd_add (x r i : ℕ) :
    oddCount x (r+i) = oddCount x r + oddCount (site x r) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change oddCount x (r+i) + site x (r+i) % 2 =
      oddCount x r + (oddCount (site x r) i + site (site x r) i % 2)
    rw [ih, site_add, add_assoc]

/-- Splice one early completion w to any prescribed final cylinder z.
    Both coordinates are recovered from x, so no mass is counted twice. -/
theorem splice {w z n k : ℕ} (hw : w < 4^n) (hz : z < 4^k) :
    ∃ x : ℕ, x < 4^(n+k) ∧ x % 4^n = w ∧ site x (2*n) % 4^k = z ∧
      (∀ i : ℕ, i ≤ 2*n → oddCount x i = oddCount w i) ∧
      (∀ i : ℕ, i ≤ 2*k → oddCount x (2*n+i) = oddCount w (2*n) + oddCount z i) ∧
      site x (2*(n+k)) % 3^oddCount z (2*k) = site z (2*k) % 3^oddCount z (2*k) := by
  have h₀ : (2:ℕ)^(2*n) = 4^n := pow_mul 2 2 n
  have h₁ : (2:ℕ)^(2*k) = 4^k := pow_mul 2 2 k
  obtain ⟨t,ht,he⟩ := affine_lift (site w (2*n)) (oddCount w (2*n)) (2*k) z (by rw [h₁]; exact hz)
  rw [h₁] at ht he
  let x := w + 2^(2*n)*t
  have hw' (i : ℕ) (hi : i ≤ 2*n) : oddCount x i = oddCount w i :=
    (lift_sites w t (2*n) hi).1
  have hx : site x (2*n) % 4^k = z := by
    unfold x
    rw [(lift_sites w t (2*n) (i := 2*n) le_rfl).2,Nat.sub_self,pow_zero,one_mul]
    exact he
  let u := site x (2*n) / 4^k
  have hz' : site x (2*n) = z + 2^(2*k)*u := by
    unfold u
    rw [h₁, ← hx, Nat.mod_add_div]
  refine ⟨x,?_,?_,hx,hw',?_,?_⟩
  · unfold x
    rw [h₀,pow_add]
    have := Nat.mul_le_mul_left (4^n) (show t+1 ≤ 4^k from ht)
    rw [mul_add,mul_one] at this
    omega
  · unfold x
    rw [h₀,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]
  · intro i hi
    rw [odd_add,hw' (2*n) le_rfl,hz',(lift_sites z u (2*k) hi).1]
  · rw [mul_add, site_add,hz',(lift_sites z u (2*k) (i := 2*k) le_rfl).2,
      Nat.sub_self,pow_zero,one_mul,Nat.add_mul_mod_self_left]

theorem odd_bound (z k : ℕ) : oddCount z (2*k) ≤ 2*k := by
  simpa only [show oddCount z 0 = 0 by rfl, Nat.sub_zero, zero_add] using
    odd_lip z (show 0 ≤ 2*k by omega)

noncomputable def fiber (e B n k d z : ℕ) : Finset ℕ :=
  (words e B (n+k) d k).filter (fun x => site x (2*n) % 4^k = z)

theorem completion_injection {e B n k d z v : ℕ} (hd : k ≤ d) (hu : d+k ≤ n)
    (hz : z ∈ fairWords B k)
    (hv : 2^e % 3^(2*k) = v % 3^(2*k))
    (hmatch : site z (2*k) % 3^oddCount z (2*k) = v % 3^oddCount z (2*k)) :
    (completions n (d + oddCount z (2*k) - k)).card ≤ (fiber e B n k d z).card := by
  classical
  rw [fairWords, Finset.mem_filter, Finset.mem_range] at hz
  have hq := odd_bound z k
  have hc : site z (2*k) % 3^oddCount z (2*k) = 2^e % 3^oddCount z (2*k) := by
    have hg := congrArg (fun y : ℕ => y % 3^oddCount z (2*k)) hv
    have ht : 3^oddCount z (2*k) ∣ (3:ℕ)^(2*k) := pow_dvd_pow 3 hq
    change (2^e % 3^(2*k)) % 3^oddCount z (2*k) =
      (v % 3^(2*k)) % 3^oddCount z (2*k) at hg
    rw [Nat.mod_mod_of_dvd (2^e) ht, Nat.mod_mod_of_dvd v ht] at hg
    exact hmatch.trans hg.symm
  apply Finset.card_le_card_of_surjOn (fun x => x % 4^n)
  intro w hw
  change w ∈ completions n (d + oddCount z (2*k) - k) at hw
  change ∃ x ∈ fiber e B n k d z, x % 4^n = w
  rw [completions, Finset.mem_filter, Finset.mem_range] at hw
  obtain ⟨hw,ha,hpre⟩ := hw
  obtain ⟨x,hx,hxw,hxz,hfront,hend,hres⟩ := splice hw hz.1
  have htotal : oddCount x (2*(n+k)) = oddCount w (2*n) + oddCount z (2*k) := by
    rw [mul_add]; exact hend _ le_rfl
  have htail (i : ℕ) (hi : i ≤ k) : tailOnes (n+k) i x = tailOnes k i z := by
    unfold tailOnes
    rw [htotal,show 2*(n+k-i) = 2*n+2*(k-i) by omega,hend (2*(k-i)) (by omega)]
    omega
  unfold fiber
  refine ⟨x,Finset.mem_filter.mpr ⟨?_,hxz⟩,hxw⟩
  rw [words,Finset.mem_filter,Finset.mem_range]
  refine ⟨hx,by omega,?_,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ n
    · rw [hfront (2*i) (by omega)]
      exact hpre i h
    · have hgap := odd_lip z (show 2*(i-n) ≤ 2*k by omega)
      have hmon := odd_mono z (show 2*(i-n) ≤ 2*k by omega)
      rw [show 2*i = 2*n + 2*(i-n) by omega, hend (2*(i-n)) (by omega)]
      omega
  · intro i hi
    rw [htail i (by omega)]
    exact hz.2.2.2 i hi
  · rw [htail k le_rfl]
    simp only [tailOnes,Nat.sub_self,mul_zero,show oddCount z 0 = 0 by rfl,Nat.sub_zero]
    exact hres.trans hc

theorem fiber_weight {e B n k d z x : ℕ} (hz : z ∈ fairWords B k)
    (hx : x ∈ fiber e B n k d z) : tailOnes (n+k) k x = oddCount z (2*k) := by
  have he := (Finset.mem_filter.mp hx).2
  have hm := Nat.mod_add_div (site x (2*n)) (4^k)
  rw [he] at hm
  let t := site x (2*n) / 4^k
  have he' : site x (2*n) = z + 2^(2*k)*t := by
    rw [pow_mul]
    exact hm.symm
  unfold tailOnes
  rw [Nat.add_sub_cancel,mul_add,odd_add,he',(lift_sites z t (2*k) (i := 2*k) le_rfl).1]
  omega

private theorem disjoint_sum (e B n k d : ℕ) :
    (∑ z ∈ fairWords B k, (fiber e B n k d z).card * 3^oddCount z (2*k)) ≤
    mass e B (n+k) d k := by
  classical
  have hs (z : ℕ) (hz : z ∈ fairWords B k) :
      (fiber e B n k d z).card * 3^oddCount z (2*k) =
      ∑ x ∈ words e B (n+k) d k,
        if site x (2*n) % 4^k = z then 3^tailOnes (n+k) k x else 0 := by
    rw [← Finset.sum_filter]
    calc
      _ = ∑ _x ∈ fiber e B n k d z, 3^oddCount z (2*k) := by
        rw [Finset.sum_const,smul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun x hx => congrArg (fun y => (3:ℕ)^y)
        (fiber_weight hz hx).symm
  rw [Finset.sum_congr rfl hs,Finset.sum_comm]
  unfold mass
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : site x (2*n) % 4^k ∈ fairWords B k
  · rw [Finset.sum_eq_single_of_mem _ hx]
    · simp
    · intro z _ hne
      exact if_neg (Ne.symm hne)
  · have hzero : (∑ z ∈ fairWords B k,
        if site x (2*n) % 4^k = z then 3^tailOnes (n+k) k x else (0:ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      apply if_neg
      intro he
      exact hx (he.symm ▸ hz)
    rw [hzero]
    exact Nat.zero_le _

/-- Only a lower bound for the unweighted reflected walk is needed here.
    The scalar m can include a shift, as in the uniform-anchor theorem. -/
theorem prefix_compare {n k d e B v C m : ℕ} (hd : k ≤ d) (hu : d+k ≤ n)
    (hv : 2^e % 3^(2*k) = v % 3^(2*k))
    (h : ∀ a : ℕ, d ≤ a+k → a ≤ d+k →
      4^n ≤ C*m*(completions n a).card) :
    4^(n+k)*fairMass B k v ≤ C*4^k*(m*mass e B (n+k) d k) := by
  have ht : 4^n*fairMass B k v ≤ C*m*mass e B (n+k) d k := by
    refine le_trans ?_ (Nat.mul_le_mul_left (C*m) (disjoint_sum e B n k d))
    unfold fairMass
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    by_cases hc : site z (2*k) % 3^oddCount z (2*k) = v % 3^oddCount z (2*k)
    · rw [if_pos hc,← mul_assoc (C*m)]
      have hq := odd_bound z k
      exact Nat.mul_le_mul_right _ ((h (d + oddCount z (2*k) - k) (by omega) (by omega)).trans
        (Nat.mul_le_mul_left _ (completion_injection hd hu hz hv hc)))
    · rw [if_neg hc,mul_zero]
      exact Nat.zero_le _
  rw [pow_add]
  calc
    _ = 4^k * (4^n*fairMass B k v) := by ring
    _ ≤ 4^k * (C*m*mass e B (n+k) d k) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

end CollatzNaturalClock.BX106a
