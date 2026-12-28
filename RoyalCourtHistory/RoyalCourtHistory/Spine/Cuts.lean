import RoyalCourtHistory.Spine.Compare

/-! Recovering a factor from a pair of mutually inverse reductions. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

def Suffix (t x : Orbit) : Prop := ∃ U : Point, x = prod (cls U) t
def Proper (t x : Orbit) : Prop := ∃ U : Point, Free U ∧ x = prod (cls U) t

variable {L M : Point} {A B : ℕ → Point} {f g h : ℕ → ℕ}

theorem recovered_tag (hf : Push (rows L A) f (rows M B))
    (hg : Push (rows M B) g (rows L A)) (ht : Tagged M B g h) :
    (rows L A).large (fun z => h (fst (f z)) = fst z) := by
  have hh := (hf (fun t => fst (g t) = h (fst t))).mp ht
  exact (rows L A).mono ((rows L A).both hh (fixed_ae (hf.trans hg)))
    (fun _ a => a.1.symm.trans (congrArg fst a.2))

theorem recover_rows (hf : Push (rows L A) f (rows M B))
    (hr : (rows L A).large (fun z => h (fst (f z)) = fst z)) :
    L.large (fun i => RowImage A f i = rows (Tag A f i) B) := by
  apply tests_ext
  intro E
  let p (z : ℕ) := E (h (fst z)) z
  let t (j : ℕ) := (B j).large (fun k => E (h j) (pack j k))
  have hl : L.large (fun i => (RowImage A f i).large (E i)) ↔
      (rows L A).large (fun z => E (fst z) (f z)) := by
    change L.large (fun i => (A i).large (fun k => E i (f (pack i k)))) ↔
      L.large (fun i => (A i).large (fun k => E (fst (pack i k)) (f (pack i k))))
    simp only [fst_pack]
  have hm : (rows M B).large p ↔ M.large t := by
    change M.large (fun j => (B j).large (fun k => p (pack j k))) ↔ M.large t
    simp only [p, t, fst_pack]
  have ha : (rows L A).large (fun z => E (fst z) (f z)) ↔
      (rows L A).large (fun z => p (f z)) := by
    apply Point.congr
    refine (rows L A).mono hr ?_
    intro z hz
    dsimp only [p]
    rw [hz]
  let q (z : ℕ) := (B (fst (f z))).large (fun k => E (fst z) (pack (fst (f z)) k))
  have hb : (rows L A).large (fun z => t (fst (f z))) ↔ (rows L A).large q := by
    apply Point.congr
    refine (rows L A).mono hr ?_
    intro z hz
    dsimp only [t, q]
    rw [hz]
  refine hl.trans (ha.trans ((hf p).symm.trans (hm.trans
    (((hf.trans (rows_fst M B)) t).trans (hb.trans ?_)))))
  change L.large (fun i => (A i).large (fun k => q (pack i k))) ↔
    L.large (fun i => (A i).large (fun k =>
      (B (fst (f (pack i k)))).large (fun l => E i (pack (fst (f (pack i k))) l))))
  simp only [q, fst_pack]

theorem row_inverse (hf : Push (rows L A) f (rows M B))
    (hg : Push (rows M B) g (rows L A)) :
    L.large (fun i => cls (A i) = cls (RowImage A f i)) := by
  have he : L.large (fun i => (A i).large (fun k =>
      g (f (pack i k)) = pack i k)) := fixed_ae (hf.trans hg)
  refine L.mono he ?_
  intro i hi
  apply cls_eq.mpr
  constructor
  · refine ⟨fun t => snd (g t), ?_⟩
    intro p
    change (A i).large p ↔ (A i).large (fun k => p (snd (g (f (pack i k)))))
    exact (A i).congr ((A i).mono hi (fun k hk => by rw [hk, snd_pack]))
  · exact ⟨_,push_image (A i) (fun k => f (pack i k))⟩

theorem suffix_in_rows {T : Point}
    (hf : Push (rows L A) f (rows M (fun _ => T)))
    (hg : Push (rows M (fun _ => T)) g (rows L A))
    (ht : Tagged M (fun _ => T) g h) :
    L.large (fun i => Suffix (cls T) (cls (A i))) := by
  have he := recover_rows hf (recovered_tag hf hg ht)
  refine L.mono (L.both (row_inverse hf hg) he) ?_
  intro i hi
  refine ⟨Tag A f i, ?_⟩
  rw [prod_cls, hi.1, hi.2] <;> rfl

theorem bounded_tag (hbound : (rows L A).large (fun z => fst (f z) ≤ fst z)) :
    ∃ h, Tagged L A f h := by
  change L.large (fun i => (A i).large (fun k => fst (f (pack i k)) ≤ fst (pack i k))) at hbound
  simp only [fst_pack] at hbound
  have he : L.large (fun i => ∃ j, (A i).large (fun k => fst (f (pack i k)) = j)) :=
    L.mono hbound (fun i hi => bounded_value (p := fun k => fst (f (pack i k))) (n := i) hi)
  obtain ⟨s,hs⟩ := L.choose_ae (r := fun i j =>
    (A i).large (fun k => fst (f (pack i k)) = j)) he
  exact ⟨s,tagged_iff.mpr hs⟩

theorem tags_comparable (hf : Push (rows L A) f (rows M B))
    (hg : Push (rows M B) g (rows L A)) :
    (∃ h, Tagged L A f h) ∨ ∃ h, Tagged M B g h := by
  by_cases a : (rows L A).large (fun z => fst (f z) ≤ fst z)
  · exact Or.inl (bounded_tag a)
  right
  apply bounded_tag
  apply (hf _).mpr
  refine (rows L A).mono ((rows L A).both (((rows L A).neg _).mpr a)
    (fixed_ae (hf.trans hg))) ?_
  intro z hz
  change fst (g (f z)) ≤ fst (f z)
  rw [hz.2]
  exact (lt_of_not_ge hz.1).le

theorem suffix_chain {s t x : Orbit} (hs : Suffix s x) (ht : Suffix t x) :
    Suffix s t ∨ Suffix t s := by
  obtain ⟨S,rfl⟩ := has_rep s
  obtain ⟨T,rfl⟩ := has_rep t
  obtain ⟨U,hu⟩ := hs
  obtain ⟨V,hv⟩ := ht
  rw [prod_cls] at hu hv
  obtain ⟨g,hg⟩ := (cls_eq.mp (hu.symm.trans hv)).1
  obtain ⟨f,hf⟩ := (cls_eq.mp (hu.symm.trans hv)).2
  have hf' : Push (rows U (fun _ => S)) f (rows V (fun _ => T)) := hf
  have hg' : Push (rows V (fun _ => T)) g (rows U (fun _ => S)) := hg
  rcases tags_comparable hf' hg' with ⟨h,hh⟩ | ⟨h,hh⟩
  · exact Or.inl ((V.const_iff _).mp (suffix_in_rows hg' hf' hh))
  · exact Or.inr ((U.const_iff _).mp (suffix_in_rows hf' hg' hh))

/-- The nonprincipal outer point of a proper cut prevents all its
rows from mapping to the same target under a mutual reduction. -/
theorem inverse_tag (hl : WeakP L) (hm : Free M)
    (hf : Push (rows L A) f (rows M B))
    (hg : Push (rows M B) g (rows L A)) : ∃ h, Tagged M B g h := by
  rcases weak_cases hl hg with h | he
  · exact h
  have hfix : M.large (fun j => (B j).large (fun k =>
      f (g (pack j k)) = pack j k)) := fixed_ae (hg.trans hf)
  obtain ⟨j,hj,hk⟩ := M.witness (M.both he hfix)
  have ht : (rows L A).large (fun z => j < fst (f z)) :=
    ((hf.trans (rows_fst M B)) (fun n => j < n)).mp (hm j)
  rw [← hj] at ht
  change (B j).large (fun k => j < fst (f (g (pack j k)))) at ht
  obtain ⟨k,ha,hb⟩ := (B j).witness ((B j).both hk ht)
  rw [ha,fst_pack] at hb
  exact (Nat.lt_irrefl j hb).elim

end
end RoyalCourtHistory
