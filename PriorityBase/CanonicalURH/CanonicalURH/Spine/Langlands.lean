import CanonicalURH.Spine.Public

/-! UL-WX01–03 as a parameterized specification. The interpretation supplies
the fields, places (including the infinite places), allowed inductions,
and the entire transfer catalogue. No transfer or lift is postulated here. -/
set_option autoImplicit false
noncomputable section

namespace CanonicalURH

/-- External data are independent of RH. A literal application must furnish
all intended objects and requests. The matching predicates encode arithmetic
provenance, ranks, base fields, conductors and normalization. -/
structure LiftData (D : Type*) where
  Place : Type
  localFactor : D → Place → ℂ → ℂ
  admissible : D → (n : ℕ) → (Fin n → D) → Prop
  requiresCusp : D → Prop
  Request : Type
  Parameter : Type
  wanted : Request → Place → Parameter
  output : (n : ℕ) → (Fin n → D) → Place → Parameter
  compatible : Request → (n : ℕ) → (Fin n → D) → Prop
end CanonicalURH

namespace URH.Langlands
variable {D : Type*} (R : URH.Registry D) (A : CanonicalURH.LiftData D)

/-- Each descriptor has a completion and a nonempty isobaric list. Compare
the local factors at every place and the normalized germs on a half-plane. -/
def Realization : Prop :=
  ∀ d : D, ∃ (j : URH.Completion R) (n : ℕ) (p : Fin n → D),
    R.descriptor j = d ∧ 0 < n ∧ A.admissible d n p ∧
    (A.requiresCusp d → n = 1) ∧ (∀ i, R.sector (p i) = .cusp) ∧
    (∀ v, A.localFactor d v = ∏ i, A.localFactor (p i) v) ∧
    ∃ b : ℝ, ∀ s : ℂ, b < s.re → R.germ d s = ∏ i, R.germ (p i) s

/-- The output must match every requested local parameter, including at
the ramified places. Completeness of Request is an interpretation obligation. -/
def Functoriality : Prop :=
  ∀ t : A.Request, ∃ (n : ℕ) (p : Fin n → D),
    0 < n ∧ A.compatible t n p ∧ (∀ i, R.sector (p i) = .cusp) ∧
    ∀ v, A.output n p v = A.wanted t v

def Statement : Prop :=
  URH.Arithmetic R ∧ Realization R A ∧ Functoriality R A

/-- Realization supplies analytic totality for the very same registry. -/
theorem to_urh (h : Statement R A) : URH.Canonical R := by
  refine ⟨(URH.total_iff R).mpr ?_, h.1⟩
  intro d
  obtain ⟨j,_,_,hj,_⟩ := h.2.1 d
  exact ⟨j,hj⟩

end URH.Langlands
end
