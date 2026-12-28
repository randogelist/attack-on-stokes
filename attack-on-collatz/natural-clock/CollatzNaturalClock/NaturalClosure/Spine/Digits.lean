import CollatzNaturalClock.NaturalClosure.Spine.Cut

namespace CollatzNaturalClock.BX106d

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- An unnormalized ternary cylinder and its mean-zero one-digit difference. -/
def cylinder (h x v : ℕ) : ℕ :=
  if x % 3^h = v % 3^h then 3^h else 0

def digit (h x v : ℕ) : ℝ := (cylinder h x v:ℝ) - cylinder (h+1) x v

theorem cylinder_period (h x r : ℕ) (hr : h ≤ r) :
    (∑ v ∈ Finset.range (3^r), cylinder h x v) = 3^r := by
  induction r, hr using Nat.le_induction with
  | base =>
    have hm := Nat.mod_lt x (show 0 < (3:ℕ)^h by positivity)
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hm)]
    · unfold cylinder
      rw [Nat.mod_eq_of_lt hm, if_pos rfl]
    · intro v hv hne
      unfold cylinder
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hv),if_neg (Ne.symm hne)]
  | succ r hr ih =>
    have hs (v t : ℕ) : cylinder h x (3^r*t+v) = cylinder h x v := by
      obtain ⟨b,hb⟩ := pow_dvd_pow (3:ℕ) hr
      have hh : 3^r*t+v = v+3^h*(b*t) := by rw [hb]; ring
      unfold cylinder
      rw [hh,Nat.add_mul_mod_self_left]
    have he (v : ℕ) : cylinder h x (3^r+v) = cylinder h x v := by
      simpa only [mul_one] using hs v 1
    have he' (v : ℕ) : cylinder h x (3^r+3^r+v) = cylinder h x v := by
      rw [add_assoc,he,he]
    rw [pow_succ (3:ℕ) r,show (3:ℕ)^r*3 = 3^r+3^r+3^r by ring,
      Finset.sum_range_add,Finset.sum_range_add]
    simp only [he',he,ih]

theorem digit_cancel (h x r : ℕ) (hr : h < r) :
    ∑ v ∈ Finset.range (3^r), digit h x v = 0 := by
  unfold digit
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,
    cylinder_period h x r hr.le,cylinder_period (h+1) x r hr,sub_self]

/-- Count and both old barriers, without any restriction on the terminal site. -/
def pool (B m d k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (4^m)).filter fun z =>
    oddCount z (2*m) = m-d ∧ (∀ i : ℕ, i ≤ m → oddCount z (2*i) ≤ i) ∧ upper B m k z

theorem pool_mass (e B m d k : ℕ) :
    mass e B m d k =
      ∑ z ∈ pool B m d k, cylinder (tailOnes m k z) (site z (2*m)) (2^e) := by
  classical
  unfold cylinder mass
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.ext
  intro z
  rw [words, Finset.mem_filter, Finset.mem_filter, pool, Finset.mem_filter]
  simp only [test, upper, and_assoc]

theorem pool_star (e B m d k : ℕ) :
    starMass e B m d k =
      ∑ z ∈ pool B m d k, cylinder (tailOnes m (k+1) z) (site z (2*m)) (2^e) := by
  classical
  unfold cylinder starMass
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.ext
  intro z
  rw [exposed, Finset.mem_filter, Finset.mem_filter, pool, Finset.mem_filter]
  simp only [and_assoc]

theorem count_change (m k z : ℕ) :
    tailOnes m k z ≤ tailOnes m (k+1) z ∧ tailOnes m (k+1) z ≤ tailOnes m k z + 2 := by
  have hd : 2*(m-(k+1)) ≤ 2*(m-k) := by omega
  have ha := odd_mono z hd
  have hb := odd_lip z hd
  unfold tailOnes
  omega

def pairDefect (m k z v : ℕ) : ℝ :=
  let h := tailOnes m k z
  let q := tailOnes m (k+1) z
  (if h < q then digit h (site z (2*m)) v else 0) +
  (if h+1 < q then digit (h+1) (site z (2*m)) v else 0)

theorem pair_formula (m k z v : ℕ) :
    pairDefect m k z v = (cylinder (tailOnes m k z) (site z (2*m)) v:ℝ) -
      cylinder (tailOnes m (k+1) z) (site z (2*m)) v := by
  obtain ⟨hh,hq⟩ := count_change m k z
  rcases (show tailOnes m (k+1) z = tailOnes m k z ∨
      tailOnes m (k+1) z = tailOnes m k z + 1 ∨
      tailOnes m (k+1) z = tailOnes m k z + 1 + 1 by omega) with he|he|he
  · simp [pairDefect,he]
  · simp [pairDefect,he,digit]
  · simp only [pairDefect,he,digit,if_pos (show tailOnes m k z < tailOnes m k z+1+1 by omega),
      if_pos (show tailOnes m k z+1 < tailOnes m k z+1+1 by omega)]
    ring

def oscillation (B m d k v : ℕ) : ℝ := ∑ z ∈ pool B m d k, pairDefect m k z v

theorem oscillation_eq (e B m d k : ℕ) :
    oscillation B m d k (2^e) = (mass e B m d k:ℝ) - starMass e B m d k := by
  unfold oscillation
  simp only [pool_mass,pool_star,pair_formula,Nat.cast_sum,Finset.sum_sub_distrib]

theorem mean_zero (B m d k : ℕ) :
    ∑ v ∈ Finset.range (3^(2*m)), oscillation B m d k v = 0 := by
  unfold oscillation
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z _
  have hb := BX106a.odd_bound z m
  have hc (j : ℕ) : tailOnes m j z ≤ 2*m := (Nat.sub_le _ _).trans hb
  simp only [pair_formula,Finset.sum_sub_distrib,← Nat.cast_sum,
    cylinder_period _ _ _ (hc k),cylinder_period _ _ _ (hc (k+1)),sub_self]

end
end CollatzNaturalClock.BX106d
