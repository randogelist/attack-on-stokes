import RoyalCourtWOB.Spine.DerivedCodes

/-!
A finite description is a tree of level slices with real leaves.
A node carries its ordinal and its finite formula. No satisfaction
predicate for the entire class is allowed in a node.
-/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

inductive Recipe
  | nil
  | leaf (r : Vertex)
  | join (p q : Recipe)
  | atLevel (o : StageOrd) (p : Form) (args : Recipe)

def Recipe.run (E : Atoms) : Recipe → List Z
  | .nil => []
  | .leaf r => [realCode (vertexCode r)]
  | .join p q => p.run E ++ q.run E
  | .atLevel o p args => [slice E (level E o) p (args.run E)]

def Recipe.inputs : Recipe → List Vertex
  | .nil => []
  | .leaf r => [r]
  | .join p q => p.inputs ++ q.inputs
  | .atLevel _ _ args => args.inputs

theorem recipe_list {E : Atoms} {s : Z} {e : List Z}
    (h : ∀ x ∈ s, ∃ t : Recipe, t.run E = [x]) (he : Inside (domain s) e) :
    ∃ t : Recipe, t.run E = e := by
  induction e with
  | nil => exact ⟨.nil,rfl⟩
  | cons x e ih =>
    obtain ⟨hx,ht⟩ := inside_cons.mp he
    obtain ⟨p,hp⟩ := h x hx
    obtain ⟨q,hq⟩ := ih ht
    exact ⟨.join p q,by simp only [Recipe.run,hp,hq,List.cons_append,List.nil_append]⟩

theorem recipe_level (E : Atoms) (o : StageOrd) :
    ∀ x ∈ level E o, ∃ t : Recipe, t.run E = [x] := by
  refine Ordinal.lt_wf.induction (C := fun b : StageOrd =>
    ∀ x ∈ level E b, ∃ t : Recipe, t.run E = [x]) o ?_
  intro b ih x hx
  rcases mem_level.mp hx with hr | ⟨a,ha,hs⟩
  · obtain ⟨s,rfl⟩ := realCode_surj (ZFSet.mem_powerset.mp hr)
    exact ⟨.leaf (wordOf s),by rw [Recipe.run,code_word]⟩
  · obtain ⟨p,e,he,rfl⟩ := (ZFSet.mem_sep.mp hs).2
    obtain ⟨u,hu⟩ := recipe_list (ih a ha) he
    exact ⟨.atLevel a p u,by rw [Recipe.run,hu]⟩

theorem recipe_exists {E : Atoms} {x : Z} (hx : model E x) :
    ∃ t : Recipe, t.run E = [x] := by
  obtain ⟨o,ho⟩ := hx
  exact recipe_level E o x ho

def Recipe.query (E : Atoms) (t : Recipe) (v : Vertex) : Prop :=
  realCode (positiveTests v) ∈ slot (t.run E) 0

theorem query_recipe {E : Atoms} {U : Family} (hu : model E (familyCode U)) :
    ∃ t : Recipe, t.query E = readColor U := by
  obtain ⟨t,ht⟩ := recipe_exists hu
  refine ⟨t,?_⟩
  funext v
  apply propext
  unfold Recipe.query
  rw [ht]
  exact member_real _ _

end
end RoyalCourtWOB.Codes.Ramified
