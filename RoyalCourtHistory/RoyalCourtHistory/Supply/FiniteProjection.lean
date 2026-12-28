import RoyalCourtHistory.BX40

/-! BX40, single free lower bound. One finite-to-one surjection works
simultaneously for all labels and is independent of the lower point. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

namespace MatrixCode

/-- Valid codes project to their table level. Unused codes map to themselves,
so each fiber has at most one element beyond the finite table list. -/
def level (n : ℕ) : ℕ :=
  if snd n < count (fst n) then fst n else n

theorem level_pack {m j : ℕ} (hj : j < count m) : level (pack m j) = m := by
  rw [level,snd_pack,fst_pack,if_pos hj]

theorem level_surjective : Function.Surjective level := by
  intro m
  let t : Table m := fun _ => (0,false,∅)
  exact ⟨pack m (encode m t).val,level_pack (encode m t).isLt⟩

theorem level_finite (m : ℕ) : {n | level n = m}.Finite := by
  have hf := (Set.finite_singleton m).union
    (Set.Finite.image (pack m) (Finset.range (count m)).finite_toSet)
  apply hf.subset
  intro n hn
  change level n = m at hn
  by_cases h : snd n < count (fst n)
  · rw [level,if_pos h] at hn
    have hj : snd n < count m := by rwa [← hn]
    exact Or.inr ⟨snd n,Finset.mem_range.mpr hj,by rw [← hn,pack_parts]⟩
  · rw [level,if_neg h] at hn
    exact Or.inl (Set.mem_singleton_iff.mpr hn)

theorem level_pattern (p : Pattern) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ n, level n = m ∧ p.test id n := by
  obtain ⟨M,hM⟩ := at_levels ∅ p.dom (fun _ => 0) p.val p.cols
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨j,hj,_,hz,hl⟩ := hM m hm
  exact ⟨pack m j,level_pack hj,hz,hl⟩

def requirements (V : Point) : Rule :=
  {q | ∃ a : Test, V.large a ∧ q = (fun n => a (level n))}

theorem requirements_iff (U V : Point) : Holds U (requirements V) ↔ Push U level V := by
  constructor
  · intro h q
    refine ⟨fun hq => h _ ⟨q,hq,rfl⟩,?_⟩
    intro ht
    by_contra hn
    exact (U.neg (fun n => q (level n))).mp
      (h _ ⟨fun n => ¬ q n,(V.neg q).mpr hn,rfl⟩) ht
  · rintro h _ ⟨a,ha,rfl⟩
    exact (h a).mp ha

theorem level_valid {V : Point} (hv : Free V) (p : Pattern) :
    ∃ U, Holds U (requirements V) ∧ U.large (p.test id) := by
  classical
  obtain ⟨M,hM⟩ := level_pattern p
  let f (m : ℕ) := if h : M ≤ m then Classical.choose (hM m h) else 0
  have hf (m : ℕ) (h : M < m) : level (f m) = m ∧ p.test id (f m) := by
    dsimp only [f]
    rw [dif_pos h.le]
    exact Classical.choose_spec (hM m h.le)
  have he : V.large (fun m => id m = level (f m)) :=
    V.mono (hv M) (fun m h => (hf m h).1.symm)
  have hid : Push V id V := fun _ => Iff.rfl
  have hpush : Push V (fun m => level (f m)) V := hid.congr he
  exact ⟨image V f,(requirements_iff (image V f) V).mpr hpush,
    V.mono (hv M) (fun m h => (hf m h).2)⟩

private theorem free_source {U V : Point} (hv : Free V) (h : Push U level V) : Free U := by
  rcases free_or_fixed U with hu | ⟨i,hi⟩
  · exact hu
  · have hh := (h (fun j => level i < j)).mp (hv (level i))
    obtain ⟨n,hn,ht⟩ := U.witness (U.both hi hh)
    exact (Nat.ne_of_lt ht (congrArg level hn.symm)).elim

theorem markers_over (V : Point) (hv : Free V) :
    ∃ M : Markers, ∀ x, Push (M.pt x) level V ∧ cls V < cls (M.pt x) := by
  obtain ⟨W,hw,hh⟩ := realize_jobs (π := id) (B := requirements V) (level_valid hv)
  have hproj (x : Labels) : Push (W x) level V := (requirements_iff _ _).mp (hw x)
  have lower (x : Labels) : cls V ≤ cls (W x) := cls_le.mpr ⟨level,hproj x⟩
  have weak (x : Labels) : WeakP (W x) :=
    (weakP_iff _).mpr ⟨free_source hv (hproj x),relative (fun d => hh (.inr d) x)⟩
  have avoid : ∀ ⦃x y⦄, x ≠ y → ¬ RK (W x) (W y) :=
    fun {x y} h => independent hh h
  exact ⟨⟨W,weak,avoid⟩,fun x => ⟨hproj x,strict_upper avoid lower x⟩⟩

end MatrixCode

theorem BX40_finite_to_one :
    ∃ f : ℕ → ℕ, Function.Surjective f ∧ (∀ m : ℕ, {n | f n = m}.Finite) ∧
      ∀ V : Point, Free V → ∃ M : Markers,
        ∀ x, Push (M.pt x) f V ∧ cls V < cls (M.pt x) :=
  ⟨MatrixCode.level,MatrixCode.level_surjective,MatrixCode.level_finite,
    MatrixCode.markers_over⟩

end
end RoyalCourtHistory.Supply
