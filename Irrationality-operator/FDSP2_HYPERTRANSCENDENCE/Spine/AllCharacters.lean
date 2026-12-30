import FDSP2_HYPERTRANSCENDENCE.main
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Simultaneous primitive-character specialization of FDSP2. -/
noncomputable section
open Filter NumberTheory.Frontdoor
namespace NumberTheory.FrontdoorSpecialisation2.Hyper

abbrev CharacterJet := PrimitiveDirichletCharacter × Jet
abbrev AllCharacterRow := CharacterJet ⊕ Ordinary

def allForget : AllCharacterRow → Row
  | .inl x => .inl x.2
  | .inr u => .inr u

def allCharacter : AllCharacterRow → PrimitiveDirichletCharacter
  | .inl x => x.1
  | .inr u => u.χ

private theorem allForget_inr_iff {i : AllCharacterRow} {u : Ordinary} :
    allForget i = .inr u ↔ i = .inr u := by
  cases i <;> simp [allForget]

private theorem allRow_eq {i k : AllCharacterRow}
    (hf : allForget i = allForget k) (hc : allCharacter i = allCharacter k) : i = k := by
  rcases i with i | i <;> rcases k with k | k
  · have hh : i.2 = k.2 := Sum.inl.inj hf
    exact congrArg Sum.inl (Prod.ext hc hh)
  · simp [allForget] at hf
  · simp [allForget] at hf
  · exact congrArg Sum.inr (Sum.inr.inj hf)

def allRow (b : ℕ) (c : ℕ → ℕ) : AllCharacterRow → ArithmeticFunction ℂ
  | .inl x => twistedRow (characterTwist x.1) b c (.inl x.2)
  | .inr u => rowCoeff b c (.inr u)

def allWeight (r : ℕ) : AllCharacterRow → ℂ
  | .inl x => charValue x.1 r
  | .inr _ => 1

open scoped Classical in
def allCollapse (S : Finset AllCharacterRow) (a : AllCharacterRow → ℂ)
    (r : ℕ) (u : Row) : ℂ :=
  ∑ i ∈ S.filter (fun i => allForget i = u), a i * allWeight r i

private theorem allCollapse_ordinary (S : Finset AllCharacterRow) (a : AllCharacterRow → ℂ)
    (r : ℕ) (u : Ordinary) (hu : Sum.inr u ∈ S) :
    allCollapse S a r (.inr u) = a (.inr u) := by
  classical
  unfold allCollapse
  have E : S.filter (fun i => allForget i = .inr u) = {Sum.inr u} := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_singleton.mpr (allForget_inr_iff.mp (Finset.mem_filter.mp hi).2)
    · intro hi
      have he := Finset.mem_singleton.mp hi
      subst i
      exact Finset.mem_filter.mpr ⟨hu, rfl⟩
  rw [E, Finset.sum_singleton, allWeight, mul_one]

set_option maxHeartbeats 0 in
theorem all_prime_rows_independent {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) :
    LinearIndependent ℂ (fun i (p : Nat.Primes) => allRow b c i p.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro S a ha
  have hp (p : ℕ) (h : p.Prime) : ∑ i ∈ S, a i * allRow b c i p = 0 := by
    let ev : (Nat.Primes → ℂ) →+ ℂ :=
      { toFun := fun g => g ⟨p, h⟩, map_zero' := rfl,
        map_add' := fun _ _ => rfl }
    have heval := congrArg ev ha
    rw [map_sum, map_zero] at heval
    refine Eq.trans (Finset.sum_congr rfl ?_) heval
    intro i _
    rfl
  obtain ⟨Q, hQ, hdiv⟩ := exists_character_level (S.image allCharacter)
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hd (i : AllCharacterRow) (hi : i ∈ S) : (allCharacter i).modulus ∣ Q :=
    hdiv _ (Finset.mem_image_of_mem allCharacter hi)
  let T := S.image allForget
  have hOrd (u : Ordinary) (hu : Sum.inr u ∈ T) : Sum.inr u ∈ S := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hu
    have H := allForget_inr_iff.mp he
    subst i
    exact hi
  have hcompat : CompatibleLevel T Q := fun u hu => hd (.inr u) (hOrd u hu)
  have hcollapsed (r : (ZMod Q)ˣ) : ∀ p : ℕ, p.Prime →
      (p : ZMod Q) = (r : ZMod Q) →
      ∑ u ∈ T, allCollapse S a (r : ZMod Q).val u * rowCoeff b c u p = 0 := by
    intro p hprime hres
    let v := (r : ZMod Q).val
    change ∑ u ∈ T, allCollapse S a v u * rowCoeff b c u p = 0
    calc
      _ = ∑ u ∈ T, ∑ i ∈ S.filter (fun i => allForget i = u),
          (a i * allWeight v i) * rowCoeff b c u p := by
            refine Finset.sum_congr rfl ?_
            intro u _
            rw [allCollapse, Finset.sum_mul]
      _ = ∑ u ∈ T, ∑ i ∈ S.filter (fun i => allForget i = u),
          (a i * allWeight v i) * rowCoeff b c (allForget i) p := by
            refine Finset.sum_congr rfl ?_
            intro u _
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ S, (a i * allWeight v i) * rowCoeff b c (allForget i) p :=
        Finset.sum_fiberwise_of_maps_to (g := allForget)
          (fun i hi => Finset.mem_image_of_mem allForget hi) _
      _ = ∑ i ∈ S, a i * allRow b c i p := by
        refine Finset.sum_congr rfl ?_
        rintro (x | u) hi
        · change (a (.inl x) * charValue x.1 v) * rowCoeff b c (.inl x.2) p =
              a (.inl x) * (charValue x.1 p * rowCoeff b c (.inl x.2) p)
          have he : charValue x.1 p = charValue x.1 v :=
            charValue_eq_unit x.1 (hd (.inl x) hi) r hres
          rw [he, mul_assoc]
        · change (a (.inr u) * 1) * rowCoeff b c (.inr u) p =
            a (.inr u) * rowCoeff b c (.inr u) p
          rw [mul_one]
      _ = 0 := hp p hprime
  have hmode (r : (ZMod Q)ˣ) := collect_modes_at hb hc hcompat r (hcollapsed r)
  have hjet (r : (ZMod Q)ˣ) (j : Jet) (hj : Sum.inl j ∈ T) :
      allCollapse S a (r : ZMod Q).val (.inl j) = 0 :=
    jets_vanish hb hc (hmode r) j hj
  have hCharacterJet (x : CharacterJet) (hx : Sum.inl x ∈ S) : a (.inl x) = 0 := by
    let U := S.filter (fun i => allForget i = .inl x.2)
    have hxU : Sum.inl x ∈ U := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hjT : Sum.inl x.2 ∈ T := Finset.mem_image_of_mem allForget hx
    let χ : U → PrimitiveDirichletCharacter := fun i => allCharacter i.val
    have hdrop (i : U) : allForget i.val = .inl x.2 := (Finset.mem_filter.mp i.property).2
    have hinj : Function.Injective χ := by
      intro i k he
      apply Subtype.ext
      exact allRow_eq ((hdrop i).trans (hdrop k).symm) he
    have hlev (i : U) : (χ i).modulus ∣ Q := hd i.val (Finset.mem_filter.mp i.property).1
    have hrel : ∀ r : (ZMod Q)ˣ,
        ∑ i : U, a i.val * charValue (χ i) (r : ZMod Q).val = 0 := by
      intro r
      calc
        _ = ∑ i ∈ U, a i * charValue (allCharacter i) (r : ZMod Q).val :=
          Finset.sum_coe_sort U _
        _ = allCollapse S a (r : ZMod Q).val (.inl x.2) := by
          unfold allCollapse
          change (∑ i ∈ U, a i * charValue (allCharacter i) (r : ZMod Q).val) =
            ∑ i ∈ U, a i * allWeight (r : ZMod Q).val i
          refine Finset.sum_congr rfl ?_
          intro i hi
          rcases i with y | u
          · rfl
          · have hbad : allForget (.inr u) = .inl x.2 := (Finset.mem_filter.mp hi).2
            simp [allForget] at hbad
        _ = 0 := hjet r x.2 hjT
    exact character_relation χ hinj hlev (fun i => a i.val) hrel ⟨.inl x, hxU⟩
  let a₀ : Row → ℂ := fun u => match u with
    | .inl _ => 0
    | .inr u => a (.inr u)
  have hfull : VanishesByMode b c T a₀ Q := by
    intro r z m
    refine Eq.trans (Finset.sum_congr rfl ?_) (hmode r z m)
    rintro (j | u) hi
    · change 0 * _ = allCollapse S a (r : ZMod Q).val (.inl j) * _
      rw [hjet r j hi]
    · change a (.inr u) * _ = allCollapse S a (r : ZMod Q).val (.inr u) * _
      rw [allCollapse_ordinary S a (r : ZMod Q).val u (hOrd u hi)]
  rintro (x | u) hi
  · exact hCharacterJet x hi
  · exact ordinary_vanish hcompat hfull (fun _ _ => rfl) u
      (Finset.mem_image_of_mem allForget hi)

abbrev AllCharacterGenerator := CharacterJet ⊕ Option Ordinary

def allCharacterJetGerm (b : ℕ) (c : ℕ → ℕ) (x : CharacterJet) : RightGerm :=
  jetGerm (characterTwist x.1) b c x.2

def allCharacterFamily (b : ℕ) (c : ℕ → ℕ) : AllCharacterGenerator → RightGerm :=
  Sum.elim (allCharacterJetGerm b c) baseGerm

private def allReorder : AllCharacterGenerator → Option AllCharacterRow
  | .inl j => some (.inl j)
  | .inr none => none
  | .inr (some u) => some (.inr u)

private theorem allReorder_injective : Function.Injective allReorder := by
  rintro (j | (_ | u)) (k | (_ | v)) <;> simp [allReorder]

private theorem all_shifted_right (h : ℂ) : ∀ᶠ s in rightHalf, 1 < (s+h).re := by
  filter_upwards [re_tendsto.eventually (eventually_gt_atTop (1 - h.re))] with s hs
  rw [Complex.add_re]
  exact sub_lt_iff_lt_add.mp hs

theorem all_rows_converge {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) (i : AllCharacterRow) : ConvergesRight (allRow b c i) := by
  rcases i with x | u
  · exact rows_converge (characterTwist x.1) hb hc (.inl x.2)
  · exact rows_converge untwisted hb hc (.inr u)

set_option maxHeartbeats 0 in
theorem all_character_family_independent {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) : AlgebraicIndependent ℂ (allCharacterFamily b c) := by
  have ha := algebraicIndependent_of_primeCoefficients (allRow b c)
    (all_prime_rows_independent hb hc)
  let f : Option AllCharacterRow → RightGerm := fun o => o.elim argument (series ∘ allRow b c)
  have he : allCharacterFamily b c = f ∘ allReorder := by
    funext j
    rcases j with x | (_ | u)
    · let ω := characterTwist x.1
      let j := x.2
      change germ (jetValue ω (weightFunction b c) j) =
        germ (LSeries (twistedCoeff ω (weightFunction b c) j.h j.t j.m j.l))
      apply (germ_eq_iff _ _).mpr
      filter_upwards [all_shifted_right j.h] with s hs
      exact mixed_eval ω (weight_entire hb hc) j.h j.t j.m j.l hs
    · rfl
    · change germ (ordinary u) = germ (LSeries (ordinaryCoeff u))
      apply (germ_eq_iff _ _).mpr
      filter_upwards [all_shifted_right u.h] with s hs
      exact ordinary_eval u hs
  rw [he]
  exact (series_with_argument (allRow b c) (all_rows_converge hb hc) ha).comp
    allReorder allReorder_injective

abbrev AllCharacterGenerated (b : ℕ) (c : ℕ → ℕ) :=
  ↥(Algebra.adjoin ℂ (Set.range (allCharacterFamily b c)))

abbrev AllCharacterAmbient (b : ℕ) (c : ℕ → ℕ) := FractionRing (AllCharacterGenerated b c)

theorem all_character_generated_domain {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) : IsDomain (AllCharacterGenerated b c) := by
  let e := (all_character_family_independent hb hc).aevalEquiv.symm
  exact Function.Injective.isDomain e e.injective

def allCharacterGenerator (b : ℕ) (c : ℕ → ℕ) (i : AllCharacterGenerator) : AllCharacterGenerated b c :=
  ⟨allCharacterFamily b c i, Algebra.subset_adjoin (Set.mem_range_self i)⟩

def allCharacterInField (b : ℕ) (c : ℕ → ℕ) (i : AllCharacterGenerator) : AllCharacterAmbient b c :=
  algebraMap (AllCharacterGenerated b c) (AllCharacterAmbient b c) (allCharacterGenerator b c i)

def allCharacterJetValue (b : ℕ) (c : ℕ → ℕ) (j : CharacterJet) : AllCharacterAmbient b c :=
  allCharacterInField b c (.inl j)

def allCharacterBaseValue (b : ℕ) (c : ℕ → ℕ) (u : Option Ordinary) : AllCharacterAmbient b c :=
  allCharacterInField b c (.inr u)

def allCharacterCoefficientField (b : ℕ) (c : ℕ → ℕ) [IsDomain (AllCharacterGenerated b c)] :
    IntermediateField ℂ (AllCharacterAmbient b c) :=
  IntermediateField.adjoin ℂ (Set.range (allCharacterBaseValue b c))

/-- For each admissible code the whole primitive-character mixed-jet family is independent. -/
theorem FDSP2_HYPERTRANSCENDENCE_ALL_CHARACTERS
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (AllCharacterGenerated b c.val) := all_character_generated_domain hb c.property
    AlgebraicIndependent (allCharacterCoefficientField b c.val) (allCharacterJetValue b c.val) := by
  letI : IsDomain (AllCharacterGenerated b c.val) := all_character_generated_domain hb c.property
  have ha : AlgebraicIndependent ℂ (allCharacterGenerator b c.val) :=
    algebraicIndependent_adjoin (all_character_family_independent hb c.property)
  let ι := IsScalarTower.toAlgHom ℂ (AllCharacterGenerated b c.val) (AllCharacterAmbient b c.val)
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hf : AlgebraicIndependent ℂ (allCharacterInField b c.val) := ha.map' (f := ι) hi
  have he : allCharacterInField b c.val =
      Sum.elim (allCharacterJetValue b c.val) (allCharacterBaseValue b c.val) := by
    funext i
    cases i <;> rfl
  rw [he] at hf
  exact (IntermediateField.algebraicIndependent_adjoin_iff
      (F := ℂ) (s := Set.range (allCharacterBaseValue b c.val)) (x := allCharacterJetValue b c.val)).mpr
    (AlgebraicIndependent.sumElim_iff.mp hf).2

#print axioms all_prime_rows_independent
#print axioms all_character_family_independent
#print axioms FDSP2_HYPERTRANSCENDENCE_ALL_CHARACTERS

end NumberTheory.FrontdoorSpecialisation2.Hyper
end
