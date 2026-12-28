import RoyalCourtWOB.Spine.WitnessLevels

/-! Reflection into a single set-sized stage. The existential step
uses the bound for all formulas on a small set of environments. -/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

variable {E : Atoms} {a : StageOrd} {e : List Z}

theorem reflect_limit (p : Form)
    (he : Inside (domain (level E (limitStage E a))) e) :
    Sat E (domain (level E (limitStage E a))) p e ↔ Sat E (model E) p e := by
  induction p generalizing e with
  | eq => exact Iff.rfl
  | mem => exact Iff.rfl
  | extra => exact Iff.rfl
  | neg p ih => exact not_congr (ih he)
  | both p q ih iq => exact and_congr (ih he) (iq he)
  | flipTwo p ih => exact ih he.interchange_mem
  | omitSecond p ih => exact ih he.remove_mem
  | same p q ih iq => exact iff_congr (ih he) (iq he)
  | ex p ih =>
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x, ⟨limitStage E a,hx⟩, (ih (e := x :: e) (inside_cons.mpr ⟨hx,he⟩)).mp h⟩
    · intro h
      obtain ⟨x,hx,hs⟩ := limit_witness (p := p) he h
      exact ⟨x,hx,(ih (e := x :: e) (inside_cons.mpr ⟨hx,he⟩)).mpr hs⟩

theorem finite_stage (he : Inside (model E) e) :
    ∃ b, Inside (domain (level E b)) e := by
  induction e with
  | nil => exact ⟨0, by simp [Inside]⟩
  | cons x e ih =>
    obtain ⟨⟨a,ha⟩,ht⟩ := inside_cons.mp he
    obtain ⟨b,hb⟩ := ih ht
    refine ⟨max a b,inside_cons.mpr ⟨?_,?_⟩⟩
    · exact level_mono (le_max_left a b) ha
    · exact hb.weaken (fun _ hz => level_mono (le_max_right a b) hz)

theorem bound_small (E : Atoms) (s : Z) :
    ∃ b, ∀ x ∈ s, model E x → x ∈ level E b := by
  let height : CellIndex s → StageOrd := fun j => leastStage (fun a => uncell s j ∈ level E a)
  refine ⟨⨆ j, height j, ?_⟩
  intro x hx hm
  obtain ⟨j,rfl⟩ := uncell_onto hx
  have h : uncell s j ∈ level E (height j) :=
    leastStage_spec (P := fun a => uncell s j ∈ level E a) hm
  exact level_mono (Ordinal.le_iSup height j) h

/-- Only the external bounding set s is needed. It need not be internal. -/
theorem bounded_set (s : Z) (p : Form) (he : Inside (model E) e)
    (members : ∀ x ∈ s, model E x)
    (rule : ∀ x, model E x → (x ∈ s ↔ Sat E (model E) p (x :: e))) :
    model E s := by
  obtain ⟨b,hb⟩ := bound_small E s
  obtain ⟨c,hc⟩ := finite_stage he
  let a := max b c
  let t := limitStage E a
  have hat : a ≤ t := climb_le E a 0
  have het : Inside (domain (level E t)) e :=
    hc.weaken (fun _ hz => level_mono (le_trans (le_max_right b c) hat) hz)
  have heq : s = slice E (level E t) p e := by
    apply ZFSet.ext
    intro x
    rw [slice, ZFSet.mem_sep]
    have hr (hx : x ∈ level E t) :
        x ∈ s ↔ Sat E (domain (level E t)) p (x :: e) :=
      (rule x ⟨t,hx⟩).trans
        (reflect_limit (E := E) (a := a) (e := x :: e) p (inside_cons.mpr ⟨hx,het⟩)).symm
    constructor
    · intro hx
      have ht := level_mono (le_trans (le_max_left b c) hat) (hb x hx (members x hx))
      exact ⟨ht,(hr ht).mp hx⟩
    · exact fun h => (hr h.1).mpr h.2
  rw [heq]
  exact slice_in_model E t p het

theorem common_limit (he : Inside (model E) e) :
    ∃ a, Inside (domain (level E (limitStage E a))) e := by
  obtain ⟨b,hb⟩ := finite_stage he
  exact ⟨b,hb.weaken (fun _ hz => level_mono (climb_le E b 0) hz)⟩

end
end RoyalCourtWOB.Codes.Ramified
