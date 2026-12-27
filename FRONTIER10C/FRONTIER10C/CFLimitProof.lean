import FRONTIER10C.CFBound
import FRONTIER10C.CFNonrat

/-! The limit map is constructed from the digit stream alone.
Its inverse is the ordinary integer-part and reciprocal algorithm. -/

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem prefix_limit_exists (a : ℕ → ℕ) :
    ∃ z : ℝ, Tendsto (fun n => cfPrefix a n 0) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' _ ?_ cfFib_tendsto
  intro n m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [Real.dist_eq, cfPrefix_split a n k]
  exact cfPrefix_bound a n h0 (cfPrefix_mem (cfShift a n) k h0)

def cfFraction (a : ℕ → ℕ) : ℝ := Classical.choose (prefix_limit_exists a)

theorem cfFraction_limit (a : ℕ → ℕ) :
    Tendsto (fun n => cfPrefix a n 0) atTop (𝓝 (cfFraction a)) :=
  Classical.choose_spec (prefix_limit_exists a)

theorem cfFraction_closed (a : ℕ → ℕ) : cfFraction a ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (cfFraction_limit a)
    (Eventually.of_forall fun n => cfPrefix_mem a n ⟨le_rfl, zero_le_one⟩)

/-- Delete the first digit by passing the continuous reciprocal step through the limit. -/
theorem cfFraction_step (a : ℕ → ℕ) :
    cfFraction a = cfStep (a 0) (cfFraction (cfShift a 1)) := by
  have hpos : 0 < (a 0 : ℝ) + 1 + cfFraction (cfShift a 1) :=
    add_pos_of_pos_of_nonneg (by positivity) (cfFraction_closed _).1
  have h : Tendsto (fun n => cfStep (a 0) (cfPrefix (cfShift a 1) n 0))
      atTop (𝓝 (cfStep (a 0) (cfFraction (cfShift a 1)))) :=
    (tendsto_const_nhds.add (cfFraction_limit (cfShift a 1))).inv₀ hpos.ne'
  have he (n : ℕ) : cfPrefix a (n + 1) 0 = cfStep (a 0) (cfPrefix (cfShift a 1) n 0) := by
    rw [add_comm n 1, cfPrefix_split a 1 n]
    exact cfPrefix_succ a 0 _
  have hl := (tendsto_add_atTop_iff_nat 1).mpr (cfFraction_limit a)
  change Tendsto (fun n => cfPrefix a (n + 1) 0) atTop (𝓝 (cfFraction a)) at hl
  simp only [he] at hl
  exact tendsto_nhds_unique hl h

theorem cfFraction_pos (a : ℕ → ℕ) : 0 < cfFraction a := by
  rw [cfFraction_step a, cfStep]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg (by positivity) (cfFraction_closed _).1)

theorem cfFraction_open (a : ℕ → ℕ) : cfFraction a ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨cfFraction_pos a, ?_⟩
  rw [cfFraction_step a, cfStep]
  exact inv_lt_one_of_one_lt₀
    (by linarith [cfFraction_pos (cfShift a 1), Nat.cast_nonneg (α := ℝ) (a 0)])

def cfTails (a : ℕ → ℕ) (n : ℕ) := cfFraction (cfShift a n)

theorem cfTails_zero (a : ℕ → ℕ) : cfTails a 0 = cfFraction a := by
  have h : cfShift a 0 = a := by funext i; simp [cfShift]
  rw [cfTails, h]

theorem cfTails_step (a : ℕ → ℕ) (n : ℕ) :
    cfTails a n = cfStep (a n) (cfTails a (n+1)) := by
  have h : cfShift (cfShift a n) 1 = cfShift a (n+1) := by
    funext j
    simp [cfShift, Nat.add_assoc]
  unfold cfTails
  rw [cfFraction_step (cfShift a n), h] <;> rfl

theorem cfFraction_irrational (a : ℕ → ℕ) : Irrational (cfFraction a) := by
  rw [← cfTails_zero a]
  exact cf_nonrat_of_chain (cfTails a) a
    (fun n => cfFraction_open (cfShift a n)) (cfTails_step a)

/-- Any chain with the same digits and tails in the open unit interval
has its first entry equal to the canonical limit. -/
theorem cfFraction_of_chain (a : ℕ → ℕ) (u : ℕ → ℝ)
    (hu : ∀ n, u n ∈ Set.Ioo (0 : ℝ) 1)
    (hs : ∀ n, u n = cfStep (a n) (u (n+1))) : cfFraction a = u 0 := by
  apply tendsto_nhds_unique (cfFraction_limit a)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) ?_ cfFib_tendsto
  intro n
  rw [Real.dist_eq, ← cfPrefix_chain u a hs n]
  exact cfPrefix_bound a n ⟨le_rfl, zero_le_one⟩ ⟨(hu n).1.le, (hu n).2.le⟩

private theorem cfStep_injective {k l : ℕ} {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (h : cfStep k u = cfStep l v) : k = l ∧ u = v := by
  unfold cfStep at h
  have he := inv_injective h
  have hk : k = l := by
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · have h' : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hkl
      linarith [hu.2, hv.1]
    · exact hkl
    · have h' : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkl
      linarith [hv.2, hu.1]
  subst l
  exact ⟨rfl, add_left_cancel he⟩

theorem cfFraction_injective : Function.Injective cfFraction := by
  intro a b h
  have step (n : ℕ) (hn : cfTails a n = cfTails b n) :
      a n = b n ∧ cfTails a (n+1) = cfTails b (n+1) := by
    rw [cfTails_step a n, cfTails_step b n] at hn
    exact cfStep_injective (cfFraction_open _) (cfFraction_open _) hn
  have tails (n : ℕ) : cfTails a n = cfTails b n := by
    induction n with
    | zero => rw [cfTails_zero, cfTails_zero, h]
    | succ n ih => exact (step n ih).2
  exact funext fun n => (step n (tails n)).1

def cfDecode (a : CFCode) : {x : ℝ // Irrational x} :=
  ⟨(a.1 : ℝ) + cfFraction a.2, (cfFraction_irrational a.2).intCast_add a.1⟩

theorem cfDecode_bijective : Function.Bijective cfDecode := by
  constructor
  · intro a b h
    have he : (a.1 : ℝ) + cfFraction a.2 = (b.1 : ℝ) + cfFraction b.2 :=
      congrArg Subtype.val h
    have hf (c : CFCode) : ⌊(c.1 : ℝ) + cfFraction c.2⌋ = c.1 :=
      Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right (cfFraction_pos c.2).le,
        by linarith [(cfFraction_open c.2).2]⟩
    have hm : a.1 = b.1 := by
      have hh := congrArg (fun x : ℝ => ⌊x⌋) he
      change ⌊(a.1 : ℝ) + cfFraction a.2⌋ = ⌊(b.1 : ℝ) + cfFraction b.2⌋ at hh
      rw [hf a, hf b] at hh
      exact hh
    rw [hm] at he
    exact Prod.ext hm (cfFraction_injective (add_left_cancel he))
  · rintro ⟨x,hx⟩
    obtain ⟨m,a,u,he,hu,hs⟩ := cf_chain_of_irrational x hx
    refine ⟨(m,a), Subtype.ext ?_⟩
    change (m : ℝ) + cfFraction a = x
    rw [cfFraction_of_chain a u hu hs, ← he]

def cfEquiv : CFLimit := Equiv.ofBijective cfDecode cfDecode_bijective

theorem cfEquiv_val (a : CFCode) : (cfEquiv a).val = (a.1 : ℝ) + cfFraction a.2 := rfl

end
end FRONTIER10C.DTA
