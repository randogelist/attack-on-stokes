import RoyalCourtWOB.Spine.Codes

/-!
Statements using membership in ZFSet. These are local interpretations of
the two set-theoretic assertions, not a syntax or a satisfaction relation
for arbitrary first-order sentences.
-/
namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

structure SharedReals (M : Z → Prop) : Prop where
  transit : ∀ x y, M x → y ∈ x → M y
  power : M (ZFSet.powerset omegaSet)

theorem SharedReals.real {M : Z → Prop} (h : SharedReals M) (s : Set ℕ) :
    M (realCode s) :=
  h.transit _ _ h.power (ZFSet.mem_powerset.mpr (realCode_in_omega s))

structure ObjectFilter (M : Z → Prop) (F : Z) : Prop where
  typed : FamilyObject F
  top : omegaSet ∈ F
  bottom : (∅ : Z) ∉ F
  up : ∀ x y : Z, x ∈ F → M y → y ⊆ omegaSet → x ⊆ y → y ∈ F
  both : ∀ x y : Z, x ∈ F → y ∈ F → x ∩ y ∈ F

structure ObjectUltra (M : Z → Prop) (U : Z) : Prop extends ObjectFilter M U where
  decides : ∀ x : Z, M x → x ⊆ omegaSet → x ∈ U ∨ omegaSet \ x ∈ U

/-- All objects quantified as proposed extensions must themselves lie in M. -/
def ObjectBPI (M : Z → Prop) : Prop :=
  ∀ F, M F → ObjectFilter M F → ∃ U, M U ∧ ObjectUltra M U ∧ F ⊆ U

structure ObjectOrder (M : Z → Prop) (B R : Z) : Prop where
  typed : R ⊆ ZFSet.prod B B
  total : ∀ x y, x ∈ B → y ∈ B → ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R
  antisymm : ∀ x y, x ∈ B → y ∈ B → ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y
  trans : ∀ x y z, x ∈ B → y ∈ B → z ∈ B →
    ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R
  least : ∀ C : Z, M C → C ⊆ B → (∃ x, x ∈ C) →
    ∃ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R

/-- For an ultrafilter on omega, freeness is exclusion of every singleton. -/
def ObjectWob (M : Z → Prop) : Prop :=
  ∃ U B R, M U ∧ M B ∧ M R ∧ ObjectUltra M U ∧
    (∀ n : ℕ, ({numeral n} : Z) ∉ U) ∧ B ⊆ U ∧
    (∀ x ∈ U, ∃ y ∈ B, y ⊆ x) ∧ ObjectOrder M B R

theorem realCode_empty : realCode ∅ = ∅ := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, _⟩ := mem_realCode.mp hx
    exact False.elim (show False from hn)
  · exact fun h => (ZFSet.notMem_empty x h).elim

theorem realCode_univ : realCode Set.univ = omegaSet := by
  apply ZFSet.ext
  intro x
  unfold omegaSet
  rw [mem_realCode, ZFSet.mem_range]
  simp

theorem realCode_singleton (n : ℕ) : realCode {n} = ({numeral n} : Z) := by
  apply ZFSet.ext
  intro x
  rw [mem_realCode, ZFSet.mem_singleton]
  simp [eq_comm]

theorem realCode_inter (s t : Set ℕ) :
    realCode (s ∩ t) = realCode s ∩ realCode t := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_inter]
  constructor
  · intro hx
    exact ⟨realCode_subset.mpr (Set.inter_subset_left) hx,
      realCode_subset.mpr (Set.inter_subset_right) hx⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨n, hn, he⟩ := mem_realCode.mp hs
    subst x
    exact numeral_mem.mpr ⟨hn, numeral_mem.mp ht⟩

theorem realCode_compl (s : Set ℕ) :
    realCode (sᶜ) = omegaSet \ realCode s := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_sdiff]
  constructor
  · intro hx
    obtain ⟨n, hn, he⟩ := mem_realCode.mp hx
    subst x
    exact ⟨realCode_in_omega _ hx, fun h => hn (numeral_mem.mp h)⟩
  · rintro ⟨ho, hs⟩
    have hm : x ∈ ZFSet.range numeral := ho
    obtain ⟨n, hn⟩ := ZFSet.mem_range.mp hm
    subst x
    exact numeral_mem.mpr (fun h => hs (numeral_mem.mpr h))

theorem mem_coded_iff {s : Set ℕ} {F : Family} : realCode s ∈ familyCode F ↔ F s := by
  change readFamily (familyCode F) s ↔ F s
  rw [read_code]

theorem encode_filter {M : Z → Prop} {F : Family} (hp : Proper F) :
    ObjectFilter M (familyCode F) where
  typed := coded_object _
  top := by rw [← realCode_univ]; exact mem_coded_iff.mpr hp.top
  bottom := by rw [← realCode_empty]; exact fun h => hp.bottom (mem_coded_iff.mp h)
  up := by
    intro x y hx _ hy hxy
    obtain ⟨s, hs, h₁⟩ := mem_familyCode.mp hx
    obtain ⟨t, h₂⟩ := realCode_surj hy
    subst x
    subst y
    exact mem_coded_iff.mpr (hp.up hs (realCode_subset.mp hxy))
  both := by
    intro x y hx hy
    obtain ⟨s, hs, h₁⟩ := mem_familyCode.mp hx
    obtain ⟨t, ht, h₂⟩ := mem_familyCode.mp hy
    subst x
    subst y
    rw [← realCode_inter]
    exact mem_coded_iff.mpr (hp.both hs ht)

theorem encode_ultra {M : Z → Prop} {U : Family} (hu : Ultra U) :
    ObjectUltra M (familyCode U) where
  toObjectFilter := encode_filter hu.toProper
  decides := by
    intro x _ hx
    obtain ⟨s, hs⟩ := realCode_surj hx
    subst x
    rw [← realCode_compl, mem_coded_iff, mem_coded_iff]
    exact hu.dichotomy s

theorem decode_filter {M : Z → Prop} (ctx : SharedReals M) {F : Z}
    (hp : ObjectFilter M F) : Proper (readFamily F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change realCode Set.univ ∈ F
    rw [realCode_univ]
    exact hp.top
  · change realCode ∅ ∉ F
    rw [realCode_empty]
    exact hp.bottom
  · intro s t hs hst
    exact hp.up (realCode s) (realCode t) hs (ctx.real t)
      (realCode_in_omega t) (realCode_subset.mpr hst)
  · intro s t hs ht
    change realCode (s ∩ t) ∈ F
    rw [realCode_inter]
    exact hp.both (realCode s) (realCode t) hs ht

theorem decode_ultra {M : Z → Prop} (ctx : SharedReals M) {U : Z}
    (hu : ObjectUltra M U) : Ultra (readFamily U) where
  toProper := decode_filter ctx hu.toObjectFilter
  dichotomy := by
    intro s
    change realCode s ∈ U ∨ realCode (sᶜ) ∈ U
    rw [realCode_compl]
    exact hu.decides _ (ctx.real s) (realCode_in_omega s)

theorem bpi_to_house {M : Z → Prop} (ctx : SharedReals M)
    (h : ObjectBPI M) : BPIOmega (house M) := by
  intro F hF hp
  obtain ⟨U, hU, hu, he⟩ := h (familyCode F) hF (encode_filter hp)
  refine ⟨readFamily U, ?_, decode_ultra ctx hu, ?_⟩
  · change M (familyCode (readFamily U))
    rw [code_read hu.typed]
    exact hU
  · intro s hs
    exact he (mem_coded_iff.mpr hs)

/-- Reverse calibration. No extension principle outside the class is used. -/
theorem objectBPI_iff {M : Z → Prop} (ctx : SharedReals M) :
    ObjectBPI M ↔ BPIOmega (house M) := by
  refine ⟨bpi_to_house ctx, ?_⟩
  intro h F hF hp
  have hm : (house M).family (readFamily F) := by
    change M (familyCode (readFamily F))
    rw [code_read hp.typed]
    exact hF
  have hf := decode_filter ctx hp
  obtain ⟨U, hU, hu, he⟩ := h (readFamily F) hm hf
  refine ⟨familyCode U, hU, encode_ultra hu, ?_⟩
  have hsub := code_subset.mpr he
  rw [code_read hp.typed] at hsub
  exact hsub

end
end RoyalCourtWOB.Codes
