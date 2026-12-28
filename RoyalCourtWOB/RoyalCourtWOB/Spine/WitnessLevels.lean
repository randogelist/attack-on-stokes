import RoyalCourtWOB.Spine.Hierarchy

/-! Bound all existential witnesses for finite parameter lists from one
level. Minimize ordinal stages without ordering the reals. -/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

def leastStage (P : StageOrd → Prop) : StageOrd := by
  classical
  exact if h : ∃ o, P o then Ordinal.lt_wf.min {o | P o} h else 0

theorem leastStage_spec {P : StageOrd → Prop} (h : ∃ o, P o) : P (leastStage P) := by
  classical
  unfold leastStage
  rw [dif_pos h]
  exact Ordinal.lt_wf.prop_min h

abbrev CellIndex (s : Z) := Shrink.{0} ↥s

def uncell (s : Z) (j : CellIndex s) : Z := ((equivShrink ↥s).symm j).val

theorem uncell_onto {s x : Z} (hx : x ∈ s) : ∃ j, uncell s j = x := by
  refine ⟨equivShrink ↥s ⟨x,hx⟩, ?_⟩
  simp [uncell]

theorem params_onto {s : Z} {e : List Z} (h : Inside (domain s) e) :
    ∃ t : List (CellIndex s), t.map (uncell s) = e := by
  induction e with
  | nil => exact ⟨[], rfl⟩
  | cons x e ih =>
    obtain ⟨hx,he⟩ := inside_cons.mp h
    obtain ⟨j,hj⟩ := uncell_onto (s := s) (x := x) hx
    obtain ⟨t,ht⟩ := ih he
    exact ⟨j :: t, by rw [List.map_cons,hj,ht]⟩

def Possible (E : Atoms) (p : Form) (e : List Z) (o : StageOrd) : Prop :=
  ∃ x ∈ level E o, Sat E (model E) p (x :: e)

def witnessHeight (E : Atoms) (a : StageOrd) :
    Form × List (CellIndex (level E a)) → StageOrd :=
  fun i => leastStage (Possible E i.1 (i.2.map (uncell (level E a))))

def jump (E : Atoms) (a : StageOrd) : StageOrd :=
  max (a + 1) (⨆ i, witnessHeight E a i)

theorem jump_gt (E : Atoms) (a : StageOrd) : a < jump E a :=
  lt_of_lt_of_le (show a < a + 1 by simp) (le_max_left _ _)

theorem witness_jump {E : Atoms} {a : StageOrd} {p : Form} {e : List Z}
    (he : Inside (domain (level E a)) e)
    (h : ∃ x, model E x ∧ Sat E (model E) p (x :: e)) :
    Possible E p e (jump E a) := by
  obtain ⟨t,rfl⟩ := params_onto he
  let i : Form × List (CellIndex (level E a)) := (p,t)
  have hw : Possible E p (t.map (uncell (level E a))) (witnessHeight E a i) := by
    obtain ⟨x,⟨o,ho⟩,hx⟩ := h
    exact leastStage_spec (P := Possible E p (t.map (uncell (level E a)))) ⟨o,x,ho,hx⟩
  have hb : witnessHeight E a i ≤ jump E a :=
    le_trans (Ordinal.le_iSup (witnessHeight E a) i) (le_max_right _ _)
  obtain ⟨x,hx,hs⟩ := hw
  exact ⟨x,level_mono hb hx,hs⟩

def climb (E : Atoms) (a : StageOrd) : ℕ → StageOrd
  | 0 => a
  | n + 1 => jump E (climb E a n)

def limitStage (E : Atoms) (a : StageOrd) : StageOrd := ⨆ n, climb E a n

theorem climb_mono (E : Atoms) (a : StageOrd) : Monotone (climb E a) :=
  monotone_nat_of_le_succ (fun n => (jump_gt E (climb E a n)).le)

theorem climb_le (E : Atoms) (a : StageOrd) (n : ℕ) :
    climb E a n ≤ limitStage E a := Ordinal.le_iSup (climb E a) n

variable {E : Atoms} {a : StageOrd}

theorem mem_climb {x : Z} (hx : x ∈ level E (limitStage E a)) :
    ∃ n, x ∈ level E (climb E a n) := by
  rcases mem_level.mp hx with hr | ⟨i,hi,hu⟩
  · exact ⟨0,mem_level.mpr (Or.inl hr)⟩
  · obtain ⟨n,hn⟩ := (Ordinal.lt_iSup_iff (f := climb E a)).mp hi
    exact ⟨n,mem_level.mpr (Or.inr ⟨i,hn,hu⟩)⟩

theorem params_climb {e : List Z} (he : Inside (domain (level E (limitStage E a))) e) :
    ∃ n, Inside (domain (level E (climb E a n))) e := by
  induction e with
  | nil => exact ⟨0,by simp [Inside]⟩
  | cons x e ih =>
    obtain ⟨hx,ht⟩ := inside_cons.mp he
    obtain ⟨n,hn⟩ := mem_climb (E := E) (a := a) (x := x) hx
    obtain ⟨m,hm⟩ := ih ht
    refine ⟨max n m, inside_cons.mpr ⟨?_,?_⟩⟩
    · exact level_mono (climb_mono E a (le_max_left n m)) hn
    · exact hm.weaken (fun _ hz => level_mono (climb_mono E a (le_max_right n m)) hz)

theorem limit_witness {e : List Z} {p : Form}
    (he : Inside (domain (level E (limitStage E a))) e)
    (h : ∃ x, model E x ∧ Sat E (model E) p (x :: e)) :
    Possible E p e (limitStage E a) := by
  obtain ⟨n,hn⟩ := params_climb he
  obtain ⟨x,hx,hs⟩ := witness_jump hn h
  exact ⟨x,level_mono (climb_le E a (n+1)) hx,hs⟩

end
end RoyalCourtWOB.Codes.Ramified
