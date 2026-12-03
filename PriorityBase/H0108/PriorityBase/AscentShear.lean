import ModifiedNSE.GalerkinCoefficientLimit

/-! A high transverse Fourier pair feeds the same retained base mode, at
arbitrarily large transverse frequency, in every dimension with three axes. -/
namespace PriorityBase.AscentShear
open Filter ModifiedNSE
noncomputable section

variable {d : ℕ}

private def pair (p r : Mode d) : ℂ := if r = p ∨ r = -p then 1 else 0

private def polarized (a b : Fin d) (p q : Mode d) (r : Mode d) (j : Fin d) : ℂ :=
  (if j = a then pair p r else 0) + (if j = b then pair q r else 0)

private theorem pair_real (p r : Mode d) : pair p (-r) = star (pair p r) := by
  simp only [pair, neg_eq_iff_eq_neg,neg_neg]
  split <;> split <;> simp_all

private theorem pair_zero_mul {p : Mode d} {j : Fin d} (hp : p j = 0) (r : Mode d) :
    (r j : ℂ) * pair p r = 0 := by
  unfold pair
  split_ifs with h
  · rcases h with rfl | rfl <;> simp [hp]
  · simp

private theorem polarized_solenoidal {p q : Mode d} {a b : Fin d} (hp : p a = 0) (hq : q b = 0)
    (r : Mode d) : (∑ j, (r j : ℂ) * polarized a b p q r j) = 0 := by
  simp [polarized, mul_add, Finset.sum_add_distrib, mul_ite, pair_zero_mul hp, pair_zero_mul hq]

/-- Every input coefficient is hidden outside a prescribed transverse slab.
For all sufficiently large Galerkin cutoffs, the derivative of the same unit
horizontal mode is −2πi. The input is real and solenoidal. -/
theorem hidden_transverse_pair (c a b : Fin d) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (ν : ℝ) (m : ℤ) (hm : 0 < m) :
    ∃ v : Coeff d,
      (∀ r j, v (-r) j = star (v r j)) ∧
      (∀ r, (∑ j, (r j : ℂ) * v r j) = 0) ∧
      (∀ r, |r c| ≠ m → ∀ j, v r j = 0) ∧
      ∀ᶠ N : ℕ in atTop,
        let k : Mode d := fun j => if j = a then 1 else 0
        k ∈ unitModes d N ∧ (∀ r, r ∉ unitModes d N → ∀ j, v r j = 0) ∧
          periodicGalerkinRhs ν N v k b = -((2 * Real.pi : ℝ) * Complex.I) := by
  classical
  let k : Mode d := fun j => if j = a then 1 else 0
  let p : Mode d := fun j => if j = c then m else 0
  let q := k-p
  have kc : k c = 0 := by simp [k,hca]
  have ka : k a = 1 := by simp [k]
  have kb : k b = 0 := by simp [k,hab.symm]
  have pc : p c = m := by simp [p]
  have pa : p a = 0 := by simp [p,hca.symm]
  have pb : p b = 0 := by simp [p,hcb.symm]
  have qc : q c = -m := by simp [q,kc,pc]
  have qa : q a = 1 := by simp [q,ka,pa]
  have qb : q b = 0 := by simp [q,kb,pb]
  have pk : p ≠ 0 := fun h => hm.ne' (pc.symm.trans (congrFun h c))
  have kk : k ≠ 0 := fun h => one_ne_zero (α := ℤ) (ka.symm.trans (congrFun h a))
  have qk : q ≠ 0 := fun h => one_ne_zero (α := ℤ) (qa.symm.trans (congrFun h a))
  let v := polarized a b p q
  have support (r : Mode d) (hp : r ≠ p) (hnp : r ≠ -p) (hq : r ≠ q) (hnq : r ≠ -q) (j : Fin d) :
      v r j = 0 := by simp [v,polarized,pair,hp,hnp,hq,hnq]
  have hidden (r : Mode d) (hr : |r c| ≠ m) : ∀ j, v r j = 0 := by
    apply support <;> rintro rfl <;> simp [pc,qc,abs_of_pos hm] at hr
  refine ⟨v, ?_, polarized_solenoidal pa qb, hidden, ?_⟩
  · intro r j
    by_cases hja : j = a <;> by_cases hjb : j = b <;> simp [v,polarized,hja,hjb,hab,hab.symm,pair_real]
  have mem := @GalerkinCoefficientLimit.eventually_mem_unitModes d
  filter_upwards [mem pk,mem (neg_ne_zero.mpr pk),mem qk,mem (neg_ne_zero.mpr qk),mem kk]
    with N hp hnp hq hnq hk
  refine ⟨hk,fun r h => support r (fun e => h (e ▸ hp)) (fun e => h (e ▸ hnp))
    (fun e => h (e ▸ hq)) (fun e => h (e ▸ hnq)),?_⟩
  have vb (r : Mode d) : v r b = pair q r := by simp [v,polarized,hab.symm]
  have dot (r : Mode d) :
      (∑ j, v r j * ((k j - r j : ℤ) : ℂ)) = pair p r := by
    have component (g : Fin d → ℂ) :
        (∑ j, v r j * g j) = pair p r * g a + pair q r * g b := by
      simp [v,polarized,add_mul,Finset.sum_add_distrib,ite_mul]
    rw [component,ka,kb]
    push_cast
    linear_combination -(pair_zero_mul pa r) - (pair_zero_mul qb r)
  have mfilter : k-(-p) ≠ q := by
    intro h
    have := congrFun h c
    simp [kc,pc,qc] at this
    omega
  have nfilter : k-(-p) ≠ -q := by
    intro h
    have := congrFun h a
    simp [ka,pa,qa] at this
  have proj : transportMode N v k b = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    unfold transportMode
    simp_rw [dot, vb]
    rw [Finset.sum_eq_single p]
    · simp [pair,q]
    · intro r _ hr
      by_cases hn : r = -p
      · subst r
        have hz : pair q (k-(-p)) = 0 := if_neg (not_or.mpr ⟨mfilter,nfilter⟩)
        rw [hz,mul_zero]
      · simp [pair,hr,hn]
    · exact fun hn => False.elim (hn hp)
  change periodicGalerkinRhs ν N v k b = _
  rw [periodicGalerkinRhs, hidden k (by simpa [kc] using hm.ne) b, mul_zero,zero_sub]
  simp [lerayMode,kk,kb,proj]

end
end PriorityBase.AscentShear
