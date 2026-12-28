import RoyalCourtHistory.Spine.Point

set_option autoImplicit false

namespace RoyalCourtHistory
noncomputable section

variable {U : Point} {f : ℕ → ℕ}

-- A two-coloring of the edges along which a natural-valued rank drops.
private def shade (f rank : ℕ → ℕ) (i : ℕ) : Prop :=
  if h : rank (f i) < rank i then ¬ shade f rank (f i) else False
termination_by rank i
decreasing_by exact h

private theorem shade_flip (f rank : ℕ → ℕ) (i : ℕ)
    (hi : rank (f i) < rank i) :
    shade f rank i ↔ ¬ shade f rank (f i) := by
  rw [shade]
  simp [hi]

private theorem no_flip (h : Push U f U) (c : ℕ → Prop)
    (step : U.large (fun i => c i ↔ ¬ c (f i))) : False := by
  have he : U.large c ↔ ¬ U.large c :=
    (U.congr (p := c) (q := fun i => ¬ c (f i)) step).trans
      ((U.neg (fun i => c (f i))).trans (not_congr (h c).symm))
  have hn : ¬ U.large c := fun hc => (he.mp hc) hc
  exact hn (he.mpr hn)

-- For increasing edges, take the ultrafilter limit of the colorings
-- obtained by reversing the rank below each finite bound.
private theorem no_rise (h : Push U f U)
    (up : U.large (fun i => i < f i)) : False := by
  have hu : Free U := by
    rcases free_or_fixed U with hu | ⟨j, hj⟩
    · exact hu
    · have hfj := (h (fun i => i = j)).mp hj
      obtain ⟨i, hi, hfi, hlt⟩ := U.witness (U.both hj (U.both hfj up))
      exact False.elim ((Nat.ne_of_lt hlt) (hi.trans hfi.symm))
  let c : ℕ → Prop := fun i => U.large (fun n => shade f (fun k => n - k) i)
  apply no_flip h c
  refine U.mono up ?_
  intro i hi
  change U.large (fun n => shade f (fun k => n - k) i) ↔
    ¬ U.large (fun n => shade f (fun k => n - k) (f i))
  refine Iff.trans ?_ (U.neg (fun n => shade f (fun k => n - k) (f i)))
  apply U.congr
  refine U.mono (hu i) ?_
  intro n hn
  apply shade_flip
  change n - f i < n - i
  omega

theorem fixed_ae (h : Push U f U) : U.large (fun i => f i = i) := by
  have down : ¬ U.large (fun i => f i < i) := by
    intro hd
    apply no_flip h (shade f id)
    exact U.mono hd (fun i hi => shade_flip f id i hi)
  have up : ¬ U.large (fun i => i < f i) := no_rise h
  refine U.mono (U.both ((U.neg _).mpr down) ((U.neg _).mpr up)) ?_
  intro i hi
  exact Nat.le_antisymm (Nat.le_of_not_lt hi.2) (Nat.le_of_not_lt hi.1)

theorem tensor_not_left (U : Point) {V : Point} (hv : Free V) :
    ¬ RK (tensor U V) U := by
  rintro ⟨g, hg⟩
  have hfst : Push (tensor U V) fst U := rows_fst U (fun _ => V)
  have hfix := fixed_ae (hg.trans hfst)
  have graph : (tensor U V).large (fun n => snd n = snd (g (fst n))) := by
    apply (hg _).mpr
    exact U.mono hfix (fun i hi => congrArg (fun j => snd (g j)) hi.symm)
  change U.large (fun i => V.large (fun j =>
    snd (pack i j) = snd (g (fst (pack i j))))) at graph
  simp only [snd_pack, fst_pack] at graph
  obtain ⟨i, hi⟩ := U.witness graph
  obtain ⟨j, hj, hlt⟩ := V.witness (V.both hi (hv (snd (g i))))
  exact (Nat.ne_of_lt hlt) hj.symm

theorem tensor_not_right {U : Point} (hu : Free U) (V : Point) :
    ¬ RK (tensor U V) V := by
  rintro ⟨g, hg⟩
  have hfix := fixed_ae (hg.trans (tensor_snd U V))
  have graph : (tensor U V).large (fun n => fst n = fst (g (snd n))) := by
    apply (hg _).mpr
    exact V.mono hfix (fun j hj => congrArg (fun i => fst (g i)) hj.symm)
  change U.large (fun i => V.large (fun j =>
    fst (pack i j) = fst (g (snd (pack i j))))) at graph
  simp only [fst_pack, snd_pack] at graph
  obtain ⟨i, hi⟩ := U.witness graph
  have hfst : Push (tensor U V) fst U := rows_fst U (fun _ => V)
  have hlarge := ((hg.trans hfst) (fun n => i < n)).mp (hu i)
  obtain ⟨j, hj, hlt⟩ := V.witness (V.both hi hlarge)
  exact (Nat.ne_of_lt hlt) hj

end
end RoyalCourtHistory
