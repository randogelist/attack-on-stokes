import CollatzDeltaOne.Positive.Trimmed.Check

/-! Every positive orbit meets a nonreturning node in a prescribed
ternary residue. Two bounded pivot searches suffice, even for cycles. -/
namespace CollatzDeltaOne.PrimeTransfer.Component
open CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Returns (x : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ orbit k x = x

lemma repeat_orbit {p x : ℕ} (h : orbit p x = x) (t : ℕ) :
    orbit (t*p) x = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, orbit_add, h, ih]

lemma return_inj {x y : ℕ} (hx : Returns x) (hy : Returns y) (e : H x = H y) :
    x = y := by
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  have ha := repeat_orbit hx q
  have hb := repeat_orbit hy p
  have he : 0 < p*q := Nat.mul_pos hp hq
  rw [Nat.mul_comm] at ha
  have ee : orbit (p*q) x = orbit (p*q) y := by
    conv => lhs; rw [← Nat.sub_add_cancel he, orbit_succ_first, e]
    rw [← orbit_succ_first, Nat.sub_add_cancel he]
  exact ha.symm.trans (ee.trans hb)

lemma forward_return {x : ℕ} (hx : Returns x) (t : ℕ) : Returns (orbit t x) := by
  obtain ⟨p,hp,h⟩ := hx
  exact ⟨p,hp,by rw [← orbit_add, Nat.add_comm, orbit_add, h]⟩

lemma even_route (n : ℕ) (hn : n%2=1) (k : ℕ) :
    orbit (2*k+2) (pivot (k+1) n) = 2*H n := by
  induction k with
  | zero =>
    change H (H (4*n+1)) = 2*H n
    unfold H
    split_ifs <;> omega
  | succ k ih =>
    let x := pivot (k+1) n
    have ex : H (4*x+1) = 4*H x := by
      have hh : x%2=1 := pivot_odd (k+1) n hn
      unfold H
      split_ifs <;> omega
    rw [show 2*(k+1)+2 = 2*k+1+3 by omega, pivot]
    change orbit (2*k+1+3) (4*x+1) = 2*H n
    rw [orbit_succ_first, ex, show 4*H x = 2*(2*H x) by omega,
      orbit_succ_first, h_double, orbit_succ_first, h_double]
    rw [orbit_succ_first] at ih
    exact ih

lemma pivot_free {n : ℕ} (hn : n%2=1) (hr : Returns n) (k : ℕ) :
    ¬Returns (pivot (k+1) n) := by
  intro h
  have hh := forward_return h (2*k+2)
  rw [even_route n hn k] at hh
  have e := return_inj hh hr (h_double (H n))
  omega

lemma odd_representative (n : ℕ) (hn : 0 < n) :
    ∃ x ≤ n, x%2=1 ∧ Meets n x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨x,hx,ho,hm⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨x, by omega,ho, meets_trans ⟨1,0,by change H n = n/2; simp [H,h]⟩ hm⟩
    · exact ⟨n,le_rfl,by omega,meets_refl n⟩

theorem free_residue (n : ℕ) (hn : 0 < n) (T a : ℕ) :
    ∃ y : ℕ, 0 < y ∧ Meets n y ∧ ¬ Returns y ∧ y ≡ a [MOD 3^T] ∧
      y ≤ 5^(2*3^T) * n := by
  obtain ⟨x,hx,ho,hm⟩ := odd_representative n hn
  obtain ⟨j,hj,hj'⟩ := CollatzDensity.bounded_pivot_residue T a x
  let z := pivot j x
  have hz : z%2 = 1 := pivot_odd _ _ ho
  have mz : Meets n z := meets_trans hm (pivot_meets j x ho)
  have bound (i : ℕ) (hi : i ≤ 2*3^T) : pivot i x ≤ 5^(2*3^T)*n :=
    (CollatzDensity.pivot_growth i x (by omega)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) hx)
  by_cases hr : Returns z
  · obtain ⟨l,hl,hr'⟩ := CollatzDensity.bounded_pivot_residue T a (pivot 1 z)
    rw [← CollatzDensity.pivot_add] at hr'
    refine ⟨pivot (l+1) z, ?_,meets_trans mz (pivot_meets _ _ hz),
      pivot_free hz hr l,hr',?_⟩
    · have := pivot_ge (l+1) z
      omega
    · unfold z
      rw [← CollatzDensity.pivot_add]
      exact bound _ (by omega)
  · exact ⟨z,by omega,mz,hr,hj',bound j (by omega)⟩

#print axioms free_residue
end CollatzDeltaOne.PrimeTransfer.Component
