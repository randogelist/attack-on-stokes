import RoyalCourtHistory.Spine.Cuts

/-! Proper right divisors of weak P sums. No ordinal rank is needed. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

theorem regroup (L : Point) (A : ℕ → Point) (B : Point) :
    cls (rows L (fun i => tensor (A i) B)) = cls (tensor (rows L A) B) := by
  apply cls_eq.mpr
  constructor
  · refine ⟨fun z => pack (fst (fst z)) (pack (snd (fst z)) (snd z)), ?_⟩
    intro p
    change L.large (fun i => (A i).large (fun j => B.large (fun k => p (pack i (pack j k))))) ↔
      L.large (fun i => (A i).large (fun j => B.large (fun k =>
        p (pack (fst (fst (pack (pack i j) k)))
          (pack (snd (fst (pack (pack i j) k))) (snd (pack (pack i j) k)))))))
    simp only [fst_pack, snd_pack]
  · refine ⟨fun z => pack (pack (fst z) (fst (snd z))) (snd (snd z)), ?_⟩
    intro p
    change L.large (fun i => (A i).large (fun j => B.large (fun k => p (pack (pack i j) k)))) ↔
      L.large (fun i => (A i).large (fun j => B.large (fun k =>
        p (pack (pack (fst (pack i (pack j k))) (fst (snd (pack i (pack j k)))))
          (snd (snd (pack i (pack j k))))))))
    simp only [fst_pack, snd_pack]

theorem prod_assoc (x y z : Orbit) : prod (prod x y) z = prod x (prod y z) := by
  obtain ⟨X,rfl⟩ := has_rep x
  obtain ⟨Y,rfl⟩ := has_rep y
  obtain ⟨Z,rfl⟩ := has_rep z
  simp only [prod_cls]
  exact (regroup X (fun _ => Y) Z).symm

theorem fixed_prod {U : Point} {i : ℕ} (hi : U.large (fun j => j = i)) (x : Orbit) :
    prod (cls U) x = x := by
  obtain ⟨X,rfl⟩ := has_rep x
  rw [prod_cls]
  apply cls_eq.mpr
  refine ⟨⟨pack i,?_⟩,⟨snd,tensor_snd U X⟩⟩
  intro p
  exact U.at_value hi (fun j => X.large (fun k => p (pack j k)))

theorem suffix_self (x : Orbit) : Suffix x x := by
  let U : Point :=
    { large := fun p => p 0
      all := True.intro
      mono := fun {_p _q} h k => k 0 h
      both := fun {_p _q} h k => ⟨h,k⟩
      neg := fun _ => Iff.rfl }
  exact ⟨U,(fixed_prod (U := U) (i := 0) rfl x).symm⟩

theorem suffix_cases {x y : Orbit} (h : Suffix x y) : x = y ∨ Proper x y := by
  obtain ⟨U,hu⟩ := h
  rcases free_or_fixed U with hf | ⟨i,hi⟩
  · exact Or.inr ⟨U,hf,hu⟩
  · exact Or.inl ((fixed_prod hi x).symm.trans hu.symm)

theorem Proper.suffix {x y : Orbit} (h : Proper x y) : Suffix x y := by
  obtain ⟨U,_,k⟩ := h
  exact ⟨U,k⟩

theorem Proper.lt {x y : Orbit} (h : Proper x y) : x < y := by
  obtain ⟨U,hu,rfl⟩ := h
  obtain ⟨V,rfl⟩ := has_rep x
  rw [prod_cls]
  exact lt_of_le_not_ge (cls_le.mpr ⟨snd,tensor_snd U V⟩) (tensor_not_right hu V)

theorem suffix_prod (x y : Orbit) : Suffix y (prod x y) :=
  ⟨rep x,by rw [cls_rep]⟩

theorem suffix_extend {t y : Orbit} (x : Orbit) (h : Suffix t y) : Suffix t (prod x y) := by
  obtain ⟨U,rfl⟩ := h
  obtain ⟨X,rfl⟩ := has_rep x
  exact ⟨tensor X U,by rw [← prod_assoc, prod_cls]⟩

theorem sum_congr {L : Point} {a b : ℕ → Orbit} (h : L.large (fun i => a i = b i)) :
    sumType L a = sumType L b :=
  le_antisymm (sum_mono (L.mono h (fun _ e => e.le)))
    (sum_mono (L.mono h (fun _ e => e.ge)))

theorem proper_sum {L : Point} (hl : WeakP L) (a : ℕ → Orbit) (t : Orbit) :
    Proper t (sumType L a) ↔ L.large (fun i => Suffix t (a i)) := by
  obtain ⟨T,rfl⟩ := has_rep t
  constructor
  · rintro ⟨M,hm,he⟩
    rw [prod_cls] at he
    have hc : cls (rows L (fun i => rep (a i))) = cls (rows M (fun _ => T)) := he
    obtain ⟨g,hg⟩ := (cls_eq.mp hc).1
    obtain ⟨f,hf⟩ := (cls_eq.mp hc).2
    obtain ⟨h,hh⟩ := inverse_tag hl hm hf hg
    have hs := suffix_in_rows hf hg hh
    simpa only [cls_rep] using hs
  · intro hs
    letI : Inhabited Point := ⟨L⟩
    obtain ⟨C,hC⟩ := L.choose_ae (r := fun i U => a i = prod (cls U) (cls T)) hs
    refine ⟨rows L C, free_rows hl.free C, ?_⟩
    calc
      sumType L a = sumType L (fun i => cls (tensor (C i) T)) :=
        sum_congr (L.mono hC (fun i hi => hi.trans (prod_cls (C i) T)))
      _ = cls (rows L (fun i => tensor (C i) T)) := sum_cls L _
      _ = cls (tensor (rows L C) T) := regroup L C T
      _ = prod (cls (rows L C)) (cls T) := (prod_cls _ _).symm

end
end RoyalCourtHistory
