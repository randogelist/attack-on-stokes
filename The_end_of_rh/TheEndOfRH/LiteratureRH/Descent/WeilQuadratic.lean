import TheEndOfRH.LiteratureRH.Descent.ProviderRH21

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.WeilQuadratic

theorem norm_of_root (z : ℂ) (a t : ℝ)
    (h : z * z + (t : ℂ) = (a : ℂ) * z) (bound : a ^ 2 ≤ 4 * t) :
    ‖z‖ ^ 2 = t := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] at hr hi
  have prod : (2 * z.re - a) * z.im = 0 := by linarith
  have center : 2 * z.re - a = 0 := by
    rcases mul_eq_zero.mp prod with hc | hz
    · exact hc
    · rw [hz] at hr
      nlinarith [sq_nonneg (2 * z.re - a)]
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hmul := congrArg (fun x : ℝ => x * z.re) center
  change (2 * z.re - a) * z.re = 0 * z.re at hmul
  linarith

def Quadratic (G : WeilFamily) : Prop :=
  Nonempty G.Object ∧ ∀ L, ∃ a : ℝ,
    G.eigenvalue L * G.eigenvalue L + (((G.q L : ℝ) ^ G.degree L : ℝ) : ℂ) =
      (a : ℂ) * G.eigenvalue L ∧ a ^ 2 ≤ 4 * (G.q L : ℝ) ^ G.degree L

theorem purity {G : WeilFamily} (p : Quadratic G) : CX_RH21 G := by
  apply ProviderRH21.descent.mpr
  refine ⟨p.1, ?_⟩
  intro L
  obtain ⟨a, h, ha⟩ := p.2 L
  exact norm_of_root _ a _ h ha

/-- All roots with a certified real trace bound. This is a restricted family. -/
structure Root where
  q : ℕ
  degree : ℕ
  qge : 2 ≤ q
  z : ℂ
  traceValue : ℝ
  polynomial : z * z + (((q : ℝ) ^ degree : ℝ) : ℂ) = (traceValue : ℂ) * z
  traceBound : traceValue ^ 2 ≤ 4 * (q : ℝ) ^ degree

def family : WeilFamily where
  Object := Root
  q := Root.q
  degree := Root.degree
  eigenvalue := Root.z
  q_ge_two := Root.qge

theorem quadratic_family : CX_RH21 family := by
  apply purity
  refine ⟨?_, ?_⟩
  · exact ⟨(⟨4, 1, by decide, 2, 4, by norm_num, by norm_num⟩ : Root)⟩
  · intro L
    change Root at L
    exact ⟨L.traceValue, L.polynomial, L.traceBound⟩

#print axioms norm_of_root
#print axioms purity
#print axioms quadratic_family
end TheEndOfRH.LiteratureRH.Descent.WeilQuadratic
