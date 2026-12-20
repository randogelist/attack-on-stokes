import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03ZeroLevels
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cover

/-!
# WX-03. A countable family of strip functions with cyclotomic zero covers

For the seven fields of the record, assume a single cyclotomic zero
cover per function. Increase the levels to separate different strip
functions. The auxiliary reading only changes on assigned strips.
No factorization of that reading as the literal value is asserted.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH
open scoped Classical

def restriction (H : StripLFamily) (L : H.Object) (z : {s : ℂ // InCriticalStrip s}) :=
  H.value L z.val

def CountableStrip (H : StripLFamily) : Prop := Countable ↥(Set.range (restriction H))

def CyclotomicZeros (H : StripLFamily) : Prop :=
  ∀ L : H.Object, ∃ (n : ℕ) (hn : NeZero n),
    ∀ s, InCriticalStrip s → H.value L s = 0 → @Cyclotomic.total n hn s = 0

structure ZeroAssignment (H : StripLFamily) where
  level : H.Object → ℕ
  nz : ∀ L, NeZero (level L)
  separate : ∀ L K, (level L).totient = (level K).totient → restriction H L = restriction H K
  covers : ∀ L s, InCriticalStrip s → H.value L s = 0 →
    @Cyclotomic.total (level L) (nz L) s = 0

namespace ZeroAssignment

variable {H : StripLFamily}

theorem exists_of_cover (hc : CountableStrip H) (h : CyclotomicZeros H) :
    Nonempty (ZeroAssignment H) := by
  let I := ↥(Set.range (restriction H))
  let _ : Countable I := hc
  let index : H.Object → I := fun L => ⟨restriction H L, L, rfl⟩
  let rep : I → H.Object := fun i => i.property.choose
  have hr (L : H.Object) : restriction H (rep (index L)) = restriction H L :=
    (index L).property.choose_spec
  choose b hb hz using fun i => h (rep i)
  obtain ⟨a, ha, hd, hi⟩ := Cyclotomic.distinct_levels b hb
  refine ⟨⟨fun L => a (index L), fun L => ha (index L), ?_, ?_⟩⟩
  · intro L K he
    exact congrArg Subtype.val (hi he)
  · intro L s hs hL
    let _ := ha (index L)
    let _ := hb (index L)
    have he : H.value (rep (index L)) s = H.value L s := congrFun (hr L) ⟨s, hs⟩
    exact Cyclotomic.multiple_zero (hd (index L)) (hz (index L) s hs (he.trans hL))

variable (A : ZeroAssignment H)

def field (L : H.Object) : LiteralDedekindValue :=
  (@Cyclotomic.continuation (A.level L) (A.nz L)).toLiteralValue

theorem same {L K : H.Object} (he : A.field L = A.field K) :
    restriction H L = restriction H K := by
  let _ := A.nz L
  let _ := A.nz K
  apply A.separate L K
  exact Cyclotomic.degree_eq (A.level L) (A.level K) fun s _ =>
    congrArg (fun d : LiteralDedekindValue => d.val s) he

def reading (d : LiteralDedekindValue) (s : ℂ) : ℂ :=
  if h : ∃ L, A.field L = d then
    if InCriticalStrip s then H.value h.choose s else d.val s
  else d.val s

theorem assigned (L : H.Object) {s : ℂ} (hs : InCriticalStrip s) :
    A.reading (A.field L) s = H.value L s := by
  have h : ∃ K, A.field K = A.field L := ⟨L, rfl⟩
  rw [reading, dif_pos h, if_pos hs]
  exact congrFun (A.same h.choose_spec) ⟨s, hs⟩

theorem outside (d : LiteralDedekindValue) (s : ℂ)
    (h : (¬ ∃ L, A.field L = d) ∨ ¬ InCriticalStrip s) :
    A.reading d s = d.val s := by
  rcases h with h | h <;> simp [reading, h]

def record : FiniteHeckeDedekindProduct literalDedekindFamily H where
  extension := A.field
  dedekindValue := A.reading
  count _ := 1
  factor L _ := L
  contains _ := ⟨0, rfl⟩
  product_identity L s hs := by
    rw [Fin.prod_univ_one]
    exact A.assigned L hs
  zero_readout := by
    intro d s hs hz
    change LiteralDedekindValue at d
    change A.reading d s = 0 at hz
    refine ⟨hs, ?_⟩
    by_cases h : ∃ L, A.field L = d
    · obtain ⟨L, rfl⟩ := h
      rw [A.assigned L hs] at hz
      exact A.covers L s hs hz
    · rwa [A.outside d s (Or.inl h)] at hz

/-- Characterization restricted to extensions which are the given
cyclotomic continuations. The reading is the one in the project record. -/
theorem record_iff (hc : CountableStrip H) :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H, ∀ L,
      ∃ (n : ℕ) (hn : NeZero n), P.extension L = (@Cyclotomic.continuation n hn).toLiteralValue) ↔
      CyclotomicZeros H := by
  constructor
  · rintro ⟨P, hp⟩ L
    obtain ⟨n, hn, he⟩ := hp L
    refine ⟨n, hn, fun s hs hz => ?_⟩
    have h := extension_zero P L hs hz
    rw [he] at h
    exact h
  · intro h
    obtain ⟨B⟩ := exists_of_cover hc h
    exact ⟨B.record, fun L => ⟨B.level L, B.nz L, rfl⟩⟩

end ZeroAssignment

end Secondgen.Admission.OddURH.WX03

end
