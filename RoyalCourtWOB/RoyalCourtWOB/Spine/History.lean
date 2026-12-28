import RoyalCourtWOB.Spine.ExactBase

/-! The diagonal of a coded sequence is a fixed operation on one real.
Only the prescribed predecessor lists for the canonical tower are used. -/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u v w

def rowCode (x : ℕ → Set ℕ) : Set ℕ :=
  {n | ∃ i j : ℕ, j ∈ x i ∧ Encodable.encode (i,j) = n}

def rowAt (z : Set ℕ) (i : ℕ) : Set ℕ :=
  {j | Encodable.encode (i,j) ∈ z}

theorem rowAt_code (x : ℕ → Set ℕ) : rowAt (rowCode x) = x := by
  funext i
  ext j
  constructor
  · rintro ⟨a, b, hb, he⟩
    have hh : (a,b) = (i,j) := Encodable.encode_injective he
    have ha : a = i := congrArg Prod.fst hh
    have hbj : b = j := congrArg Prod.snd hh
    subst a
    subst b
    exact hb
  · exact fun h => ⟨i, j, h, rfl⟩

def DiagonalClosed (old : Family) : Prop :=
  ∀ z, old z → old (GroundDiagonal.diagonal (rowAt z))

namespace Agenda

variable {κ : Type u} [LinearOrder κ] {Q : Type v} {N : Type w}
    (A : Agenda κ Q N) (P : DigitOrder Q N) (old : Family) (r : BaseRel)

/-- The old histories that must be recognized in the extension. -/
def CodedHistory (L : InitialListings κ) : Prop :=
  ∀ i : κ, old (rowCode (fun n =>
    GroundDiagonal.entrySet (i := i) (fun j _ => A.levels P old r j) (L.entry i n)))

theorem prefixClosure_of_codes (L : InitialListings κ)
    (diag : DiagonalClosed old) (hist : A.CodedHistory P old r L) :
    A.PrefixClosure P old r := by
  intro i p hp _ hinf hdesc
  have he : p = (fun j (_ : j < i) => A.levels P old r j) := by
    funext j hj
    exact A.follows_unique P old r i p hp j hj
  have hm := diag _ (hist i)
  rw [rowAt_code] at hm
  obtain ⟨hi, hsub⟩ := GroundDiagonal.prefix_spec L i p hinf hdesc
  refine ⟨GroundDiagonal.prefixDiagonal L i p, ?_, hi, hsub⟩
  rw [he]
  exact hm

end Agenda

namespace Codes
noncomputable section

/-- Data shared by the ground calculation and its interpretation.
Ground codes are needed for the restricted order and the range alone.
No ultrafilter, preservation theorem or tower decision is a field. -/
structure AgendaModel (M : Z → Prop) {κ : Type u} [LinearOrder κ]
    {Q : Type v} {N : Type w} (A : Agenda κ Q N) (P : DigitOrder Q N)
    (old : Family) (r : BaseRel) (G : DigitInterpretation P)
    (L : InitialListings κ) : Prop where
  order : OrdersBase old r
  diag : DiagonalClosed old
  histories : A.CodedHistory P old r L
  coded : ∀ a, G.coded (decisionSet P (A.levels P old r) a)
  range_mem : M (familyCode (levelBase (A.levels P old r)))
  order_mem : M (orderCode (levelBase (A.levels P old r)) r)

variable {M : Z → Prop} {κ : Type u} [LinearOrder κ] {Q : Type v} {N : Type w}
    {A : Agenda κ Q N} {P : DigitOrder Q N} {old : Family} {r : BaseRel}
    {G : DigitInterpretation P} {L : InitialListings κ}

theorem AgendaModel.schedule (d : AgendaModel M A P old r G L)
    (thin : P.Thinning old) : Scheduled A P old r G :=
  ⟨d.order, A.prefixClosure_of_codes P old r L d.diag d.histories, thin, d.coded⟩

theorem AgendaModel.positive (d : AgendaModel M A P old r G L)
    (cl : ProjectionClosed M) (thin : P.Thinning old) : ObjectWob M :=
  (d.schedule thin).object_wob cl d.range_mem d.order_mem

end
end Codes
end RoyalCourtWOB
