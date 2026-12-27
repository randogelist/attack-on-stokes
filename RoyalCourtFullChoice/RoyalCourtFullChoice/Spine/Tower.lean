import RoyalCourtFullChoice.Spine.Definitions

/-! Generate subsets by one selected successor and arbitrary unions. Compare their cuts by induction. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

variable {X : Type u}

def Included (A B : Part X) : Prop := ∀ x, A x → B x

def joinParts (F : Family X) : Part X :=
  fun x => ∃ A, F A ∧ A x

def advance (C : Selector X) (A : Part X) : Part X :=
  fun x => A x ∨ C (fun t => ¬ A t) x

theorem included_eq {A B : Part X} (ab : Included A B)
    (ba : Included B A) : A = B := by
  funext x
  exact propext ⟨ab x, ba x⟩

def Tower (C : Selector X) (A : Part X) : Prop :=
  ∀ P : Family X,
    (∀ B, P B → P (advance C B)) →
    (∀ F : Family X, (∀ B, F B → P B) → P (joinParts F)) →
    P A

variable {C : Selector X}

theorem tower_advance {A : Part X} (ha : Tower C A) :
    Tower C (advance C A) := by
  intro P hs hu
  exact hs A (ha P hs hu)

theorem tower_join {F : Family X} (hf : ∀ B, F B → Tower C B) :
    Tower C (joinParts F) := by
  intro P hs hu
  exact hu F (fun B hb => hf B hb P hs hu)

theorem tower_ind {A : Part X} (ha : Tower C A) (P : Family X)
    (hs : ∀ B, Tower C B → P B → P (advance C B))
    (hu : ∀ F : Family X, (∀ B, F B → Tower C B) →
      (∀ B, F B → P B) → P (joinParts F)) : P A := by
  have hh : Tower C A ∧ P A := by
    apply ha (fun B => Tower C B ∧ P B)
    · intro B hb
      exact ⟨tower_advance hb.1, hs B hb.1 hb.2⟩
    · intro F hf
      have ht : ∀ B, F B → Tower C B := fun B hb => (hf B hb).1
      exact ⟨tower_join ht, hu F ht (fun B hb => (hf B hb).2)⟩
  exact hh.2

def GoodCut (C : Selector X) (A : Part X) : Prop :=
  ∀ B, Tower C B → Included B A → ¬ Included A B → Included (advance C B) A

theorem compare_cut (em : ∀ p : Prop, p ∨ ¬ p)
    {A B : Part X} (ga : GoodCut C A) (tb : Tower C B) :
    Included B A ∨ Included (advance C A) B := by
  apply tower_ind tb (fun D => Included D A ∨ Included (advance C A) D)
  · intro D td ih
    rcases ih with da | ad
    · rcases em (Included A D) with back | proper
      · have eq : D = A := included_eq da back
        subst D
        exact Or.inr (fun _ hx => hx)
      · exact Or.inl (ga D td da proper)
    · exact Or.inr (fun x hx => Or.inl (ad x hx))
  · intro F _ ih
    rcases em (Included (advance C A) (joinParts F)) with ok | no
    · exact Or.inr ok
    · left
      intro x hx
      obtain ⟨D, hd, dx⟩ := hx
      rcases ih D hd with da | ad
      · exact da x dx
      · exact False.elim (no (fun y hy => ⟨D, hd, ad y hy⟩))

theorem all_good (em : ∀ p : Prop, p ∨ ¬ p)
    {A : Part X} (ta : Tower C A) : GoodCut C A := by
  apply tower_ind ta (GoodCut C)
  · intro D _ gd B tb _ proper
    rcases compare_cut em gd tb with bd | db
    · rcases em (Included D B) with back | hne
      · have eq : B = D := included_eq bd back
        subst B
        exact fun _ hx => hx
      · exact fun x hx => Or.inl (gd B tb bd hne x hx)
    · exact False.elim (proper db)
  · intro F _ ih B tb _ proper
    rcases em (Included (advance C B) (joinParts F)) with ok | no
    · exact ok
    · apply False.elim
      apply proper
      intro x hx
      obtain ⟨D, hd, dx⟩ := hx
      have gd : GoodCut C D := ih D hd
      rcases compare_cut em gd tb with bd | db
      · rcases em (Included D B) with back | hne
        · exact back x dx
        · exact False.elim (no (fun y hy => ⟨D, hd, gd B tb bd hne y hy⟩))
      · exact db x (Or.inl dx)

def beforeCut (C : Selector X) (x y : X) : Prop :=
  ∃ A, Tower C A ∧ A x ∧ ¬ A y

theorem selector_first (em : ∀ p : Prop, p ∨ ¬ p) (h : Selects C) :
    FirstOnAll (beforeCut C) := by
  intro D hD
  let F : Family X := fun A => Tower C A ∧ (∀ t, D t → ¬ A t)
  let U := joinParts F
  have tu : Tower C U := tower_join (F := F) (fun _ ha => ha.1)
  have miss : ∀ t, D t → ¬ U t := by
    intro t ht hu
    obtain ⟨A, ha, atPoint⟩ := hu
    exact ha.2 t ht atPoint
  obtain ⟨d, hd⟩ := hD
  let R : Part X := fun t => ¬ U t
  obtain ⟨x, cx⟩ := h.2.1 R ⟨d, miss d hd⟩
  have nx : ¬ U x := h.1 R x cx
  have sx : advance C U x := Or.inr cx
  have dx : D x := by
    rcases em (D x) with yes | no
    · exact yes
    · have hstep : F (advance C U) := by
        refine ⟨tower_advance tu, ?_⟩
        intro t dt st
        rcases st with ut | ct
        · exact miss t dt ut
        · have e : t = x := h.2.2 R t x ct cx
          exact no (e ▸ dt)
      exact False.elim (nx ⟨advance C U, hstep, sx⟩)
  refine ⟨x, dx, ?_, ?_⟩
  · intro y dy hyx
    obtain ⟨A, ta, ay, nax⟩ := hyx
    rcases compare_cut em (all_good em tu) ta with au | ua
    · exact miss y dy (au y ay)
    · exact nax (ua x sx)
  · intro y dy ne
    refine ⟨advance C U, tower_advance tu, sx, ?_⟩
    intro sy
    rcases sy with uy | cy
    · exact miss y dy uy
    · exact ne (h.2.2 R x y cx cy)

end RoyalCourt.FullChoice
