import RoyalCourtWOB.Spine.SetModel

/-! Move the same four witnesses to a transitive set. The obstruction
descends because any extension there would already be an extension
in the larger class, and the two domains contain the same reals. -/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

variable {M N : Z → Prop} {U B R F : Z}

theorem ultra_transfer (h : SharedReals M) (hu : ObjectUltra M U) : ObjectUltra N U := by
  have hh : ObjectUltra N (familyCode (readFamily U)) := encode_ultra (decode_ultra h hu)
  rw [code_read hu.typed] at hh
  exact hh

theorem order_down (h : ∀ x, N x → M x) (hr : ObjectOrder M B R) : ObjectOrder N B R where
  typed := hr.typed
  total := hr.total
  antisymm := hr.antisymm
  trans := hr.trans
  least := fun C hc => hr.least C (h C hc)

theorem obstruction_down (h : ∀ x, N x → M x) (hM : SharedReals M) (hN : SharedReals N)
    (hf : N F) (ho : Obstruction M F) : Obstruction N F := by
  have ha : ObjectFilter N (familyCode (readFamily F)) :=
    encode_filter (decode_filter hM ho.2.1)
  rw [code_read ho.2.1.typed] at ha
  exact ⟨hf,ha,fun V hv hu => ho.2.2 V (h V hv) (ultra_transfer hN hu)⟩

def SetSeparation (E : Atoms) (F : Z) : Prop :=
  ∃ S : Z, ZFSet.IsTransitive S ∧ SharedReals (domain S) ∧
    ZFLaws E (domain S) ∧ ObjectWob (domain S) ∧
    Obstruction (domain S) F ∧ ¬ ObjectBPI (domain S)

theorem shrink_witnesses {E : Atoms} (pos : ObjectWob (model E))
    (obs : Obstruction (model E) F) : SetSeparation E F := by
  obtain ⟨U,B,R,hu,hb,hr,ultra,free,sub,base,wo⟩ := pos
  have he : Inside (model E) [U,B,R,F] :=
    inside_cons.mpr ⟨hu,inside_cons.mpr ⟨hb,inside_cons.mpr ⟨hr,
      inside_cons.mpr ⟨obs.1,by simp [Inside]⟩⟩⟩⟩
  obtain ⟨S,ht,hs,hzf,hlist,hsm⟩ := set_with_parameters he
  obtain ⟨hu',h₁⟩ := inside_cons.mp hlist
  obtain ⟨hb',h₂⟩ := inside_cons.mp h₁
  obtain ⟨hr',h₃⟩ := inside_cons.mp h₂
  have hf' := (inside_cons.mp h₃).1
  have hm : SharedReals (model E) :=
    ⟨(model_laws E).transit,all_reals_in_model E⟩
  have inc : ∀ x, domain S x → model E x := hsm
  have hob := obstruction_down inc hm hs hf' obs
  exact ⟨S,ht,hs,hzf,
    ⟨U,B,R,hu',hb',hr',ultra_transfer hm ultra,free,sub,base,order_down inc wo⟩,
    hob,obstruction_not_bpi hob⟩

end
end RoyalCourtWOB.Codes.Ramified
