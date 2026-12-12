import OddZeta.Uniform10r3.Spine.Boundary
import OddZeta.Uniform10r3.Spine.Summability

/-! The harmonic corrections for the local arithmetic must stop at a−j.
Starting the moment at a+1 gives the same sum because the derivative order
is strictly smaller than the multiplicity at each intervening integer. -/
noncomputable section
namespace UniformOddZeta

private theorem remove_linear (b n j : ℕ) (hj : 0 < j) (hb : j ≤ b) :
    ∃ G : ℝ → ℝ, ContDiff ℝ n G ∧ ∀ x : ℝ, D b x = (x - (j:ℝ)) * G x := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hb with he|hl
    · subst j
      refine ⟨fun x => D b x * (x + (↑(b+1):ℝ)), ?_, ?_⟩
      · have := smooth_D b n
        fun_prop
      · intro x
        rw [D_succ]
        ring
    obtain ⟨G,hG,hg⟩ := ih (Nat.le_of_lt_succ hl)
    refine ⟨fun x => G x * ((x - (↑(b+1):ℝ)) * (x + (↑(b+1):ℝ))), by fun_prop, ?_⟩
    intro x
    rw [D_succ, hg, mul_assoc]

theorem inner_vanish (r t e j : ℕ) (hr : 0 < r) (ha : poleEnd t < j) (hm : j ≤ M t) :
    iteratedDeriv (r-1) (fun x : ℝ => weight r t x * (x^2)^e) (j:ℝ) = 0 := by
  obtain ⟨G,hG,hg⟩ := remove_linear (M t) (r-1) j (by omega) hm
  let F := fun x : ℝ => x * G x ^ r / D (poleEnd t) x ^ cutoff r * (x^2)^e
  have he : (fun x : ℝ => weight r t x * (x^2)^e) =
      fun x => (x - (j:ℝ)) ^ r * F x := by
    funext x
    unfold F weight
    rw [hg, mul_pow]
    ring
  rw [he]
  refine endpoint_vanish j (r-1) r (by omega) F ?_
  have hd := ((smooth_D (poleEnd t) (r-1)).contDiffAt (x := (j:ℝ))).pow (cutoff r)
  have hn := pow_ne_zero (cutoff r) (D_pos (poleEnd t) (j:ℝ) (by exact_mod_cast ha)).ne'
  have hu : ContDiffAt ℝ (↑(r-1:ℕ)) (fun x => x * G x ^ r) (j:ℝ) := by fun_prop
  exact (hu.div hd hn).mul (by fun_prop)

def innerTerm (r t e m : ℕ) : ℝ :=
  iteratedDeriv (r-1) (fun x : ℝ => weight r t x * (x^2)^e)
    (↑(poleEnd t+1+m):ℝ) / (Nat.factorial (r-1):ℝ)

theorem inner_sum (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (he : e ≤ 2 * halfDegree r t) :
    HasSum (innerTerm r t e) (moment r t e) := by
  let L := M t - poleEnd t
  have hs : ∑ i ∈ Finset.range L, innerTerm r t e i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < M t - poleEnd t := Finset.mem_range.mp hi
    rw [innerTerm, inner_vanish r t e (poleEnd t+1+i) (by omega) (by omega) (by omega), zero_div]
  have hx : (fun m => innerTerm r t e (m + L)) = summand r t e := by
    funext m
    unfold innerTerm summand
    have ha : poleEnd t ≤ M t := by unfold poleEnd M; omega
    rw [show poleEnd t+1+(m+L) = M t+1+m by unfold L; omega]
  have h : HasSum (fun m => innerTerm r t e (m + L)) (moment r t e) := by
    rw [hx]
    exact hasSum_moment r t e hr h3 he
  rw [hasSum_nat_add_iff L, hs, zero_add] at h
  exact h

#print axioms UniformOddZeta.inner_sum
end UniformOddZeta
