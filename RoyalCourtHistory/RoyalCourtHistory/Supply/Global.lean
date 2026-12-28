import RoyalCourtHistory.Supply.Hulls
import RoyalCourtHistory.Supply.Thin
import RoyalCourtHistory.Supply.Core

/-! BX68, equation (125). The global hulls are nested on points with
free first projection. Every free first projection lifts simultaneously
to all of the hulls. A point over one fixed component only belongs to
countably many of them. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

variable {I : Type} [LinearOrder I]

structure Tower (a : Thin I) (s : I → Orbit) where
  b : Stages → Block
  typ : ∀ i k, cls ((b i).row k) = s (a.idx i)
  liftAll : ∀ V : Point, Free V → ∃ U : Point, (∀ i, U ∈ (b i).hull) ∧ Push U fst V
  nested : ∀ {U : Point}, Free (image U fst) → ∀ {i j : Stages},
    i < j → U ∈ (b j).hull → U ∈ (b i).hull
  countable : ∀ U : Point, ¬ Free (image U fst) → Set.Countable {i | U ∈ (b i).hull}

namespace TowerBuilder

variable {f : Forest Stages} {t : Stages → Orbit} (c : Components Stages f t)

private def towerBlock (i : Stages) : Block := mixed (fun m => c.block m i)

private theorem nest {U : Point} (hu : Free (image U fst)) {i j : Stages}
    (h : i < j) (hj : U ∈ (towerBlock c j).hull) : U ∈ (towerBlock c i).hull := by
  obtain ⟨N,hN⟩ := f.eventually h
  intro q hq
  have he : U.large (fun z => N < fst z → q z) := by
    refine hj _ ?_
    intro r
    change ((c.block (fst r) j).row (snd r)).large
      (fun z => N < fst (pack (fst r) z) → q (pack (fst r) z))
    simp only [fst_pack]
    by_cases hr : N < fst r
    · have hp : (c.block (fst r) j).row (snd r) ∈ (c.block (fst r) i).hull :=
        c.nested (hN _ hr.le) ((c.block (fst r) j).row_mem (snd r))
      have hh : ((c.block (fst r) j).row (snd r)).large (fun z => q (pack (fst r) z)) :=
        hp _ (fun k => (mixed_row_iff (fun m => c.block m i) (fst r) k q).mp
          (hq (pack (fst r) k)))
      exact ((c.block (fst r) j).row (snd r)).mono hh (fun _ hz _ => hz)
    · exact ((c.block (fst r) j).row (snd r)).of_forall (fun _ hz => (hr hz).elim)
  have hn : U.large (fun z => N < fst z) := hu N
  exact U.mono (U.both hn he) (fun _ hz => hz.2 hz.1)

private theorem few (U : Point) (hu : ¬ Free (image U fst)) :
    Set.Countable {i | U ∈ (towerBlock c i).hull} := by
  obtain ⟨m,hm⟩ := (free_or_fixed (image U fst)).resolve_left hu
  have hm' : U.large (fun z => fst z = m) := hm
  refine (c.countable m (image U snd)).mono ?_
  intro i hi
  exact (mixed_iff (b := fun k => c.block k i) hm').mp hi

/-- A finite collection is realized by lifting to its largest stage. -/
private theorem liftFinite (V : Point) (hv : Free V) (d : Finset Stages) :
    ∃ U : Point, Push U fst V ∧ ∀ i ∈ d, U ∈ (towerBlock c i).hull := by
  by_cases hd : d.Nonempty
  · let j := d.max' hd
    let A (m : ℕ) := (c.block m j).row 0
    have hu : Free (image (rows V A) fst) := by
      rw [(rows_fst V A).eq]
      exact hv
    have hj : rows V A ∈ (towerBlock c j).hull := by
      intro q hq
      exact V.of_forall (fun m =>
        (mixed_row_iff (fun n => c.block n j) m 0 q).mp (hq (pack m 0)))
    refine ⟨rows V A,rows_fst V A,?_⟩
    intro i hi
    have hij : i ≤ j := Finset.le_max' d i hi
    rcases lt_or_eq_of_le hij with h | h
    · exact nest c hu h hj
    · rw [h]
      exact hj
  · exact ⟨rows V (fun _ => V),rows_fst V (fun _ => V),
      fun i hi => (hd ⟨i,hi⟩).elim⟩

private theorem liftAll (V : Point) (hv : Free V) :
    ∃ U : Point, (∀ i, U ∈ (towerBlock c i).hull) ∧ Push U fst V := by
  classical
  let W (d : Finset Stages) := Classical.choose (liftFinite c V hv d)
  have hw (d : Finset Stages) :
      Push (W d) fst V ∧ ∀ i ∈ d, W d ∈ (towerBlock c i).hull :=
    Classical.choose_spec (liftFinite c V hv d)
  obtain ⟨U,hu⟩ := finLimit W
  refine ⟨U,?_,?_⟩
  · intro i q hq
    refine hu q ⟨{i},?_⟩
    intro d hd
    exact (hw d).2 i (hd (Finset.mem_singleton_self i)) q hq
  · have forward (q : Test) (hq : V.large q) : U.large (fun z => q (fst z)) :=
      hu _ ⟨∅,fun d _ => ((hw d).1 q).mp hq⟩
    intro q
    refine ⟨forward q,?_⟩
    intro hq
    by_contra hn
    exact (U.neg (fun z => q (fst z))).mp (forward _ ((V.neg q).mpr hn)) hq

def assemble (a : Thin I) (s : I → Orbit) {F : Forest Stages}
    (C : Components Stages F (fun i => s (a.idx i))) : Tower a s where
  b := towerBlock C
  typ i k := mixed_type (b := fun m => C.block m i) (fun m => C.type_eq m i) k
  liftAll := liftAll C
  nested := by
    intro U hu i j h hj
    exact nest C hu h hj
  countable := few C

end TowerBuilder

def tower (a : Thin I) (s : I → Orbit) (hs : Coherent s) : Tower a s := by
  let t (j : Stages) := s (a.idx j)
  have ht (j : Stages) : ∃ U, Free U ∧ cls U = t j := by
    obtain ⟨i,hi⟩ := a.pos j
    exact free_of_proper ((hs (a.idx j) (s i)).mpr ⟨i,hi,rfl⟩)
  have hstep : ∀ ⦃i j⦄, i < j → Proper (t i) (t j) :=
    fun {i j} h => (hs (a.idx j) (t i)).mpr ⟨a.idx i,a.inc h,rfl⟩
  exact TowerBuilder.assemble a s (makeComponents (makeForest a.cnt) t ht hstep a.code)

end
end RoyalCourtHistory.Supply
