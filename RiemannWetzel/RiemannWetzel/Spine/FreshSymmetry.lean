import RiemannWetzel.Spine.Replacement
import RiemannWetzel.Spine.Construction

/-!
Symmetries of one interpolation task. The derivatives at a reflected
point differ by a parity sign. Conjugation of the argument conjugates
the derivative. These two observations also handle all real squared nodes.
-/
noncomputable section
namespace RiemannWetzel.Spectrum
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem conjugate_half : conj half = half := by
  simp only [half, map_div₀, map_one, map_ofNat]

private theorem conjugate_square (z : ℂ) :
    conj ((z-half)^2) = (conj z-half)^2 := by
  rw [map_pow, map_sub, conjugate_half]

private theorem same_square {s t : ℂ} (h : (s-half)^2 = (t-half)^2) :
    s = t ∨ s = 1-t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · left
    linear_combination he
  · right
    unfold half at he
    linear_combination he

private theorem square_orbit {s t : ℂ}
    (h : (s-half)^2 = (t-half)^2 ∨ (s-half)^2 = conj ((t-half)^2)) :
    s = t ∨ s = 1-t ∨ s = conj t ∨ s = 1-conj t := by
  rcases h with h | h
  · exact (same_square h).imp_right Or.inl
  · rw [conjugate_square] at h
    exact Or.inr (Or.inr (same_square h))

private theorem jet_reflection {f : Fn} (h : RealEven f) (k : ℕ) (s : ℂ) :
    iteratedDeriv k f (1-s) = (-1 : ℂ)^k * iteratedDeriv k f s := by
  have he : (fun z : ℂ => f (1-z)) = f := funext h.1
  have hd := iteratedDeriv_comp_const_sub k f (1 : ℂ)
  rw [he] at hd
  simpa only [sub_sub_cancel, smul_eq_mul] using congrFun hd (1-s)

private theorem jet_conjugation {f : Fn} (h : RealEven f) (k : ℕ) (s : ℂ) :
    iteratedDeriv k f (conj s) = conj (iteratedDeriv k f s) := by
  induction k generalizing s with
  | zero => rw [iteratedDeriv_zero]; exact h.2 s
  | succ k ih =>
    have he : (starRingEnd ℂ) ∘ iteratedDeriv k f ∘ (starRingEnd ℂ) = iteratedDeriv k f := by
      funext z
      change conj (iteratedDeriv k f (conj z)) = iteratedDeriv k f z
      rw [ih, starRingEnd_self_apply]
    have hd : deriv (iteratedDeriv k f) =
        (starRingEnd ℂ) ∘ deriv (iteratedDeriv k f) ∘ (starRingEnd ℂ) :=
      (congrArg (fun u : Fn => deriv u) he.symm).trans deriv_conj_conj
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_apply, starRingEnd_self_apply] using congrFun hd (conj s)

private theorem gaussian_conjugate {x : ℂ} (h : Gaussian x) : Gaussian (conj x) := by
  obtain ⟨p,q,rfl⟩ := h
  refine ⟨p, -q, ?_⟩
  apply Complex.ext
  · rw [Complex.conj_re]
    simp [Complex.mul_re]
  · rw [Complex.conj_im]
    simp [Complex.mul_im]

private theorem gaussian_sign (k : ℕ) {x : ℂ} (h : Gaussian x) :
    Gaussian ((-1 : ℂ)^k * x) := by
  rcases Nat.even_or_odd k with he | ho
  · rwa [he.neg_one_pow, one_mul]
  · rw [ho.neg_one_pow, neg_one_mul]
    obtain ⟨p,q,rfl⟩ := h
    refine ⟨-p, -q, ?_⟩
    rw [Rat.cast_neg, Rat.cast_neg]
    ring

theorem orbit_gaussian {f : Fn} (_hf : Differentiable ℂ f) (hr : RealEven f) {s t : ℂ}
    (h : (s-half)^2 = (t-half)^2 ∨ (s-half)^2 = conj ((t-half)^2)) {k : ℕ}
    (hg : Gaussian (iteratedDeriv k f t)) : Gaussian (iteratedDeriv k f s) := by
  rcases square_orbit h with rfl | rfl | rfl | rfl
  · exact hg
  · rw [jet_reflection hr]
    exact gaussian_sign _ hg
  · rw [jet_conjugation hr]
    exact gaussian_conjugate hg
  · rw [jet_reflection hr, jet_conjugation hr]
    exact gaussian_sign _ (gaussian_conjugate hg)

theorem orbit_zero {f : Fn} (_hf : Differentiable ℂ f) (hr : RealEven f) {s t : ℂ}
    (h : (s-half)^2 = (t-half)^2 ∨ (s-half)^2 = conj ((t-half)^2)) {k : ℕ}
    (hg : iteratedDeriv k f t = 0) : iteratedDeriv k f s = 0 := by
  rcases square_orbit h with rfl | rfl | rfl | rfl
  · exact hg
  · rw [jet_reflection hr, hg, mul_zero]
  · rw [jet_conjugation hr, hg, map_zero]
  · rw [jet_reflection hr, jet_conjugation hr, hg, map_zero, mul_zero]

theorem central_even {f : Fn} (_hf : Differentiable ℂ f) (hr : RealEven f) {k : ℕ}
    (hn : iteratedDeriv k f half ≠ 0) : Even k := by
  rcases Nat.even_or_odd k with he | ho
  · exact he
  · have hh := jet_reflection hr k half
    rw [show 1-half = half by unfold half; ring, ho.neg_one_pow, neg_one_mul] at hh
    exfalso
    apply hn
    linear_combination hh / 2

/-- At a real squared node, conjugation fixes the node or reflects it.
In the latter case the parity of the order chooses the real or imaginary axis. -/
theorem jet_directions {f g : Fn} (_hf : Differentiable ℂ f) (hr : RealEven f)
    (_hg : Differentiable ℂ g) (hs : RealEven g) (s : ℂ) (k : ℕ)
    (hn : iteratedDeriv k g s ≠ 0) :
    AdmissibleDirections (iteratedDeriv k f s) (iteratedDeriv k g s) ((s-half)^2) := by
  refine ⟨hn, ?_⟩
  by_cases hx : ((s-half)^2).im = 0
  · right
    have hx' := Complex.conj_eq_iff_im.mpr hx
    rw [conjugate_square] at hx'
    rcases same_square hx' with hfix | hflip
    · have hreal (u : Fn) (hu : RealEven u) : (iteratedDeriv k u s).im = 0 := by
        apply Complex.conj_eq_iff_im.mp
        rw [← jet_conjugation hu, hfix]
      exact Or.inl ⟨hreal f hr, hreal g hs⟩
    · have he (u : Fn) (hu : RealEven u) :
          conj (iteratedDeriv k u s) = (-1 : ℂ)^k * iteratedDeriv k u s := by
        rw [← jet_conjugation hu, hflip, jet_reflection hu]
      rcases Nat.even_or_odd k with heven | hodd
      · have hreal (u : Fn) (hu : RealEven u) : (iteratedDeriv k u s).im = 0 := by
          apply Complex.conj_eq_iff_im.mp
          simpa only [heven.neg_one_pow, one_mul] using he u hu
        exact Or.inl ⟨hreal f hr, hreal g hs⟩
      · have himag (u : Fn) (hu : RealEven u) : (iteratedDeriv k u s).re = 0 := by
          have hr' := congrArg Complex.re (he u hu)
          rw [Complex.conj_re, hodd.neg_one_pow, neg_one_mul, Complex.neg_re] at hr'
          linarith
        exact Or.inr ⟨himag f hr, himag g hs⟩
  · exact Or.inl hx

end RiemannWetzel.Spectrum
end
