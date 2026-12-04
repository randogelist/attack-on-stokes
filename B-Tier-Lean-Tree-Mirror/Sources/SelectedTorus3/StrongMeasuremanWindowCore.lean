import Spine.M07.Readout

/-! A trace is admitted through a window when a witness reads out to it.
All statements in this file concern witnesses and predicates on data. -/

open AttackOnStokes

namespace StrongMeasureman

universe u v w

structure Windows (D : Type u) where
  Witness : Nat → Type v
  trace : ∀ n, Witness n → D
  shorten : ∀ {m n}, m ≤ n → ∀ ⦃a : D⦄,
    (∃ w, trace n w = a) → ∃ w, trace m w = a

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

def HasTrace (n : Nat) (a : D) : Prop := ∃ w, W.trace n w = a

abbrev Class (n : Nat) := Quotient (GGHReadoutSetoid (W.trace n))

def read (n : Nat) : W.Class n → D := gghQuotientReadout (W.trace n)

theorem read_injective (n : Nat) : Function.Injective (W.read n) :=
  gghQuotientReadout_injective (W.trace n)

theorem read_mem (n : Nat) (x : W.Class n) : W.HasTrace n (W.read n x) :=
  Quotient.inductionOn x fun w => ⟨w, rfl⟩

private noncomputable def classAt (n : Nat) (a : D) (h : W.HasTrace n a) : W.Class n :=
  Quotient.mk _ (Classical.choose h)

private theorem read_classAt (n : Nat) (a : D) (h : W.HasTrace n a) :
    W.read n (W.classAt n a h) = a :=
  Classical.choose_spec h

theorem exists_class_iff (n : Nat) (a : D) : (∃ x, W.read n x = a) ↔ W.HasTrace n a :=
  ⟨fun ⟨x, hx⟩ => hx ▸ W.read_mem n x, fun h => ⟨W.classAt n a h, W.read_classAt n a h⟩⟩

/-- Equal readouts give the same shorter class, regardless of the shortening witness. -/
noncomputable def restrict {m n : Nat} (hmn : m ≤ n) (x : W.Class n) : W.Class m :=
  W.classAt m (W.read n x) (W.shorten hmn (W.read_mem n x))

@[simp] theorem read_restrict {m n : Nat} (hmn : m ≤ n) (x : W.Class n) :
    W.read m (W.restrict hmn x) = W.read n x :=
  W.read_classAt m _ _

@[simp] theorem restrict_self (n : Nat) (x : W.Class n) : W.restrict (Nat.le_refl n) x = x :=
  W.read_injective n (W.read_restrict _ x)

theorem restrict_comp {l m n : Nat} (hlm : l ≤ m) (hmn : m ≤ n) (x : W.Class n) :
    W.restrict hlm (W.restrict hmn x) = W.restrict (Nat.le_trans hlm hmn) x := by
  apply W.read_injective l
  simp only [W.read_restrict]

structure Family where
  atWindow : ∀ n, W.Class n
  compatible : ∀ {m n} (hmn : m ≤ n), W.restrict hmn (atWindow n) = atWindow m

/-- Pointwise witnesses at all horizons give compatible classes with the common datum. -/
theorem exists_family_of_all_windows (a : D) (ha : ∀ n, W.HasTrace n a) :
    ∃ c : W.Family, ∀ n, W.read n (c.atWindow n) = a := by
  let c : W.Family := {
    atWindow := fun n => W.classAt n a (ha n)
    compatible := fun {m n} hmn => W.read_injective m
      ((W.read_restrict hmn _).trans ((W.read_classAt n a _).trans (W.read_classAt m a _).symm)) }
  exact ⟨c, fun n => W.read_classAt n a (ha n)⟩

theorem family_trace_constant (c : W.Family) (n : Nat) :
    W.read n (c.atWindow n) = W.read 0 (c.atWindow 0) :=
  (W.read_restrict (Nat.zero_le n) _).symm.trans (congrArg (W.read 0) (c.compatible (Nat.zero_le n)))

/-- A realization supplies a global witness for each compatible family of window classes. -/
structure Realization {G : Type w} (globalTrace : G → D) where
  atWindow : G → ∀ n, W.Class n
  trace_preserved : ∀ g n, W.read n (atWindow g n) = globalTrace g
  realize : ∀ c : W.Family, ∃ g : G, ∀ n, atWindow g n = c.atWindow n

def familyRealization : W.Realization (fun c : W.Family => W.read 0 (c.atWindow 0)) where
  atWindow c := c.atWindow
  trace_preserved := W.family_trace_constant
  realize c := ⟨c, fun _ => rfl⟩

variable {G : Type w} {globalTrace : G → D}

theorem global_iff_all_windows (r : W.Realization globalTrace) (a : D) :
    (∃ g, globalTrace g = a) ↔ ∀ n, W.HasTrace n a := by
  constructor
  · intro ⟨g, hg⟩ n
    exact ((r.trace_preserved g n).trans hg) ▸ W.read_mem n (r.atWindow g n)
  · intro ha
    obtain ⟨c, hc⟩ := W.exists_family_of_all_windows a ha
    obtain ⟨g, hg⟩ := r.realize c
    exact ⟨g, (r.trace_preserved g 0).symm.trans ((congrArg (W.read 0) (hg 0)).trans (hc 0))⟩

/-- Checking any cofinal collection of horizons suffices, even if they are unordered. -/
theorem global_iff_cofinal_windows (r : W.Realization globalTrace) (a : D)
    {I : Type _} (horizon : I → Nat) (cofinal : ∀ n, ∃ i, n ≤ horizon i) :
    (∃ g, globalTrace g = a) ↔ ∀ i, W.HasTrace (horizon i) a := by
  apply (W.global_iff_all_windows r a).trans
  constructor
  · exact fun h i => h (horizon i)
  · intro h n
    obtain ⟨i, hi⟩ := cofinal n
    exact W.shorten hi (h i)

theorem missing_global_iff_missing_window (r : W.Realization globalTrace) (a : D) :
    (¬ ∃ g, globalTrace g = a) ↔ ∃ n, ¬ W.HasTrace n a := by
  rw [W.global_iff_all_windows r a]
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun none => h (fun n => Classical.byContradiction fun hn => none ⟨n, hn⟩)
  · exact fun ⟨n, hn⟩ allWindows => hn (allWindows n)

end Windows
end StrongMeasureman
