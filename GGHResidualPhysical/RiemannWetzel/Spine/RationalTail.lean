import RiemannWetzel.Spine.Cardinal

/-!
# BX14. Countability from rational quotients on the positive ray

The degree may depend on the member of the family. For a common degree
bound d, the 2d+1 samples suffice even if a representation is unreduced.
The passage from agreement on a ray to equality uses the entire functions
themselves, so no regularity of the reference function is needed.
-/

noncomputable section
namespace RiemannWetzel
open Set
set_option autoImplicit false

/-- A subfamily distinguished by finitely many samples is countable. -/
theorem pc_finite_samples {S T : Set Fn} (hpc : PC S) (hsub : T ⊆ S)
    {ι : Type} [Finite ι] (w : ι → ℂ)
    (hsep : ∀ f ∈ T, ∀ g ∈ T, (∀ i, f (w i) = g (w i)) → f = g) :
    T.Countable := by
  let V (i : ι) : Set ℂ := (fun f : Fn => f (w i)) '' S
  letI : ∀ i : ι, Countable ↥(V i) := fun i => (hpc (w i)).to_subtype
  let code : ↥T → ∀ i : ι, ↥(V i) :=
    fun f i => ⟨f.val (w i), f.val, hsub f.property, rfl⟩
  have hi : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    apply hsep f.val f.property g.val g.property
    intro i
    exact congrArg (fun y : ↥(V i) => y.val) (congrFun he i)
  exact countable_coe_iff.mp hi.countable

/-- A positive ray can be parametrized by any injection into the plane. -/
private theorem entire_eq_along {f g : Fn} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {arg : ℝ → ℂ} (ha : InjOn arg (Ioi 0))
    (he : ∀ x : ℝ, 0 < x → f (arg x) = g (arg x)) : f = g := by
  by_contra hne
  have hm : MapsTo arg (Ioi 0) {z : ℂ | f z = g z} := fun x hx => he x hx
  have hc := hm.countable_of_injOn ha (coincidence_countable hf hg hne)
  have hsmall := Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Ioi_real] at hsmall
  exact Cardinal.aleph0_lt_continuum.not_ge hsmall

/-- A rational representation along `arg`, in the polynomial variable `key`. -/
def RationalFit (E f : Fn) (arg key : ℝ → ℂ) (d : ℕ) : Prop :=
  ∃ p q : Polynomial ℂ, p.natDegree ≤ d ∧ q.natDegree ≤ d ∧
    ∀ x : ℝ, 0 < x → q.eval (key x) ≠ 0 ∧
      f (arg x) / E (arg x) = p.eval (key x) / q.eval (key x)

/-- Cross multiplication gives polynomials of degree at most 2d. -/
theorem rational_fit_eq {E f g : Fn} {arg key : ℝ → ℂ} {d : ℕ}
    (ha : InjOn arg (Ioi 0)) (hk : InjOn key (Ioi 0))
    (hE : ∀ x : ℝ, 0 < x → E (arg x) ≠ 0)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (rf : RationalFit E f arg key d) (rg : RationalFit E g arg key d)
    (hs : ∀ i : Fin (2*d+1), f (arg ((i.val : ℝ) + 1)) = g (arg ((i.val : ℝ) + 1))) :
    f = g := by
  obtain ⟨p, q, hp, hq, hpf⟩ := rf
  obtain ⟨r, s, hr, hsd, hrg⟩ := rg
  let t (i : Fin (2*d+1)) : ℝ := (i.val : ℝ) + 1
  have ht (i : Fin (2*d+1)) : 0 < t i := by
    unfold t
    positivity
  have hi : Function.Injective (fun i => key (t i)) := by
    intro i j hij
    have he : t i = t j := hk (ht i) (ht j) hij
    unfold t at he
    have hv : (i.val : ℝ) = (j.val : ℝ) := add_right_cancel he
    apply Fin.ext
    exact_mod_cast hv
  have hcross : p * s = r * q := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hi ?_ ?_
    · intro i
      obtain ⟨hq0, hef⟩ := hpf _ (ht i)
      obtain ⟨hs0, heg⟩ := hrg _ (ht i)
      rw [Polynomial.eval_mul, Polynomial.eval_mul]
      apply (div_eq_div_iff hq0 hs0).mp
      exact hef.symm.trans ((congrArg (fun z => z / E (arg (t i))) (hs i)).trans heg)
    · have h₁ : (p * s).natDegree ≤ d + d := Polynomial.natDegree_mul_le_of_le hp hsd
      have h₂ : (r * q).natDegree ≤ d + d := Polynomial.natDegree_mul_le_of_le hr hq
      rw [Fintype.card_fin]
      omega
  apply entire_eq_along hf hg ha
  intro x hx
  obtain ⟨hq0, hef⟩ := hpf x hx
  obtain ⟨hs0, heg⟩ := hrg x hx
  have hquot : f (arg x) / E (arg x) = g (arg x) / E (arg x) := by
    rw [hef, heg, div_eq_div_iff hq0 hs0]
    rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, hcross]
  calc
    f (arg x) = f (arg x) / E (arg x) * E (arg x) := (div_mul_cancel₀ _ (hE x hx)).symm
    _ = g (arg x) / E (arg x) * E (arg x) := by rw [hquot]
    _ = g (arg x) := div_mul_cancel₀ _ (hE x hx)

/-- The parameter used for the samples can differ from the polynomial
variable. Only injectivity on the positive half-line is required. -/
theorem bx14_along {S : Set Fn} {E : Fn} {arg key : ℝ → ℂ}
    (hpc : PC S) (he : ∀ f ∈ S, Differentiable ℂ f)
    (ha : InjOn arg (Ioi 0)) (hk : InjOn key (Ioi 0))
    (hE : ∀ x : ℝ, 0 < x → E (arg x) ≠ 0)
    (hrat : ∀ f ∈ S, ∃ d : ℕ, RationalFit E f arg key d) :
    S.Countable := by
  let T (d : ℕ) : Set Fn := {f | f ∈ S ∧ RationalFit E f arg key d}
  have hc (d : ℕ) : (T d).Countable := by
    have hsub : T d ⊆ S := fun _ h => h.1
    apply pc_finite_samples hpc hsub (fun i : Fin (2*d+1) => arg ((i.val : ℝ) + 1))
    intro f hf g hg hs
    exact rational_fit_eq ha hk hE (he f hf.1) (he g hg.1) hf.2 hg.2 hs
  apply (countable_iUnion hc).mono
  intro f hf
  obtain ⟨d, hd⟩ := hrat f hf
  exact mem_iUnion.mpr ⟨d, hf, hd⟩

/-- The centered quotient in (26), with no common degree bound. -/
theorem bx14 {S : Set Fn} {E : Fn}
    (hpc : PC S) (he : ∀ f ∈ S, Differentiable ℂ f)
    (hE : ∀ x : ℝ, 0 < x → E (half + (x : ℂ)) ≠ 0)
    (hrat : ∀ f ∈ S, ∃ p q : Polynomial ℂ, ∀ x : ℝ, 0 < x →
      q.eval ((x : ℂ)^2) ≠ 0 ∧
      f (half + (x : ℂ)) / E (half + (x : ℂ)) =
        p.eval ((x : ℂ)^2) / q.eval ((x : ℂ)^2)) :
    S.Countable := by
  refine bx14_along (arg := fun x => half + (x : ℂ)) (key := fun x => (x : ℂ)^2)
    hpc he ?_ ?_ hE ?_
  · intro x _ y _ hxy
    exact Complex.ofReal_injective (add_left_cancel hxy)
  · intro x hx y hy hxy
    have hp : x ^ 2 = y ^ 2 := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_pow] using hxy
    change 0 < x at hx
    change 0 < y at hy
    rcases lt_trichotomy x y with h | h | h
    · nlinarith [mul_pos (sub_pos.mpr h) (add_pos hx hy)]
    · exact h
    · nlinarith [mul_pos (sub_pos.mpr h) (add_pos hx hy)]
  · intro f hf
    obtain ⟨p, q, h⟩ := hrat f hf
    exact ⟨max p.natDegree q.natDegree, p, q, le_max_left _ _, le_max_right _ _, h⟩

end RiemannWetzel
end
