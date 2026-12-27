import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX36
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.Readings

/-! BX42. Permanent failures, finite shifts and repeated maxima.
The observations are suprema of nonnegative diagonal multipliers. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology
open scoped Classical

def IncreasingTests (b : Tests) : Prop :=
  ∀ j N M, N ≤ M → b j N = true → b j M = true

theorem flag_of_hit {b : Tests} {ε : ℕ → Bool}
    (hi : IncreasingTests b) (hs : Stabilizes b ε)
    {j N : ℕ} (h : b j N = true) : ε j = true := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hs j)
  exact (hM (max M N) (le_max_left _ _)).symm.trans
    (hi j N _ (le_max_right _ _) h)

theorem frame_blank {b : Tests} {ε : ℕ → Bool}
    (hi : IncreasingTests b) (hs : Stabilizes b ε) (t : ℕ) :
    (∀ n, frame b t n = false) ↔ ∀ j, ε j = false := by
  constructor
  · intro h j
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hs j)
    have hx := h (Nat.pair M j)
    simp only [frame, Nat.unpair_pair] at hx
    exact (hM (M + t + 1) (by omega)).symm.trans hx
  · intro h n
    cases he : frame b t n with
    | false => rfl
    | true =>
      unfold frame at he
      have hh := flag_of_hit hi hs he
      rw [h] at hh
      contradiction

theorem line_iff_site (D : LocationData) (hi : IncreasingTests D.rows) (t : ℕ) :
    D.Line ↔ sample (shift^[t] (origin D.rows)) = 0 := by
  rw [shifted_frame, sample_binary, reading_eq_zero_iff, frame_blank hi D.stabilizes,
    D.flags_iff]

theorem line_iff_origin (D : LocationData) (hi : IncreasingTests D.rows) :
    D.Line ↔ origin D.rows = basePoint := by
  rw [D.flags_iff, ← frame_blank hi D.stabilizes 0]
  constructor
  · intro h
    unfold origin basePoint
    rw [show frame D.rows 0 = fun _ => false from funext h]
  · intro h n
    exact congrFun (sample_separates (x := frame D.rows 0) (y := fun _ => false) (congrArg sample h)) n

theorem failed_site_bound {b : Tests} {k j : ℕ} (h : b j (k + 1) = true) :
    (1/4 : ℝ) ^ Nat.pair k j ≤ sample (origin b) := by
  rw [origin, sample_binary]
  have hb : frame b 0 (Nat.pair k j) = true := by simpa [frame] using h
  have hh := (reading_summable (frame b 0)).le_tsum (Nat.pair k j) (by
    intro i _
    split
    · unfold digitWeight
      positivity
    · exact le_rfl)
  rw [if_pos hb] at hh
  exact (digitWeight_bounds _).1.trans hh

section Projections
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (B : Blocks H)

theorem projection_contracts (w : ℕ → Bool) : ‖B.proj w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro z
  rw [one_mul]
  have he : ‖B.proj w z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← (B.parseval (B.proj w z)).tsum_eq, ← (B.parseval z).tsum_eq]
    refine (B.parseval _).summable.tsum_le_tsum ?_ (B.parseval z).summable
    intro n
    rw [B.select]
    split
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg z, norm_nonneg (B.proj w z)]

theorem projection_norm (w : ℕ → Bool) (hn : ¬ ∀ n, w n = false) :
    ‖B.proj w‖ = 1 := by
  refine le_antisymm (projection_contracts B w) ?_
  obtain ⟨n,hn⟩ := not_forall.mp hn
  have hbit : w n = true := by cases h : w n <;> simp_all
  obtain ⟨z,hz,hpart⟩ := B.packet n
  have hb := (B.parseval (B.proj w z)).summable.le_tsum n (fun _ _ => sq_nonneg _)
  rw [(B.parseval (B.proj w z)).tsum_eq, B.select, hbit, if_pos rfl,
    hpart, hz, one_pow] at hb
  have he := (B.proj w).le_opNorm z
  rw [hz, mul_one] at he
  exact le_trans (by nlinarith [norm_nonneg (B.proj w z)]) he

theorem projection_indicator (D : LocationData) (hi : IncreasingTests D.rows) (t : ℕ) :
    ‖B.proj (frame D.rows t)‖ = if D.Line then 0 else 1 := by
  by_cases h : D.Line
  · have hz := (B.zero_iff _).mpr ((frame_blank hi D.stabilizes t).mpr (D.flags_iff.mp h))
    have he : B.proj (frame D.rows t) = 0 := by
      ext z
      exact hz z
    rw [he, norm_zero, if_pos h]
  · rw [if_neg h]
    exact projection_norm B _ (fun hx => h (D.flags_iff.mpr ((frame_blank hi D.stabilizes t).mp hx)))

end Projections

def shellRank (l : ℕ) : ℕ :=
  if h : ∃ n : ℕ, ¬ 2^(n+1) ∣ l+1 then Nat.find h else 0

theorem shellRank_visit (n k : ℕ) : shellRank (2^n * (2*k+1) - 1) = n := by
  have hp : 0 < 2^n * (2*k+1) := by positivity
  have hfail : ¬ 2^(n+1) ∣ 2^n * (2*k+1) - 1 + 1 := by
    rw [Nat.sub_add_cancel hp, pow_succ]
    rintro ⟨c,hc⟩
    rw [mul_assoc] at hc
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^n) hc
    omega
  have hex : ∃ i : ℕ, ¬ 2^(i+1) ∣ 2^n * (2*k+1) - 1 + 1 := ⟨n,hfail⟩
  rw [shellRank, dif_pos hex]
  refine le_antisymm (Nat.find_min' hex hfail) ?_
  by_contra! h
  apply Nat.find_spec hex
  have hd : 2^(Nat.find hex+1) ∣ 2^n * (2*k+1) :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.succ_le_of_lt h)) _
  exact dvd_trans hd (by rw [Nat.sub_add_cancel hp])

theorem shellRank_cofinal (n m : ℕ) : ∃ l ≥ m, shellRank l = n := by
  refine ⟨_, ?_, shellRank_visit n m⟩
  have h := Nat.mul_le_mul_right (2*m+1) (show 1 ≤ (2:ℕ)^n from one_le_pow₀ (by decide))
  rw [one_mul] at h
  omega

structure ShellKernel where
  value : ℕ → ℕ → ℝ
  bounds : ∀ l s, 0 ≤ value l s ∧ value l s ≤ 1
  peak : ∀ l, value l l = 1

namespace ShellKernel

def term (K : ShellKernel) (b : Tests) (f g : ℕ → Bool) (l s : ℕ) : ℝ :=
  K.value l s * heatCost f g (shellRank s) (frame b l (shellRank s))

def observe (K : ShellKernel) (b : Tests) (f g : ℕ → Bool) (l : ℕ) : ℝ :=
  sSup (Set.range (K.term b f g l))

theorem term_bounds (K : ShellKernel) (b : Tests) (f g : ℕ → Bool) (l s : ℕ) :
    0 ≤ K.term b f g l s ∧ K.term b f g l s ≤ 3 := by
  obtain ⟨hu,hv⟩ := heat_cost_bounds f g (shellRank s) (frame b l (shellRank s))
  exact ⟨mul_nonneg (K.bounds l s).1 hu,
    (mul_le_of_le_one_left hu (K.bounds l s).2).trans hv⟩

theorem below (K : ShellKernel) (b : Tests) (f g : ℕ → Bool) (l : ℕ) :
    heatMoving shellRank b f g l ≤ K.observe b f g l := by
  have hb : BddAbove (Set.range (K.term b f g l)) := by
    refine ⟨3, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact (K.term_bounds b f g l s).2
  have ht := le_csSup hb (Set.mem_range_self l)
  rw [term, K.peak, one_mul] at ht
  exact ht

theorem above (K : ShellKernel) {b : Tests} {ε : ℕ → Bool}
    (hi : IncreasingTests b) (hs : Stabilizes b ε) (f g : ℕ → Bool) (l : ℕ) :
    K.observe b f g l ≤ uniformCost ε f g := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s,rfl⟩
  have hb : BddAbove (Set.range (rankLevel ε f g)) := by
    refine ⟨3, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (heat_cost_bounds f g i (frozen ε i)).2
  let i := shellRank s
  refine le_trans (mul_le_of_le_one_left (heat_cost_bounds f g i (frame b l i)).1
    (K.bounds l s).2) (le_trans ?_ (le_csSup hb (Set.mem_range_self i)))
  change heatCost f g i (frame b l i) ≤ heatCost f g i (frozen ε i)
  cases he : frame b l i with
  | false =>
    cases frozen ε i <;> simp [heatCost]
  | true =>
    have hh : frozen ε i = true := flag_of_hit hi hs (show b (Nat.unpair i).2
      ((Nat.unpair i).1 + l + 1) = true from he)
    rw [hh]

theorem rank_max (ε f g : ℕ → Bool) :
    ∃ n, rankLevel ε f g n = uniformCost ε f g := by
  have finite : (Set.range (rankLevel ε f g)).Finite := by
    refine (Set.finite_range (fun p : Bool × Bool =>
      (if p.1 then (1:ℝ) else 0) + if p.2 then 0 else 2)).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨(frozen ε i, decide (f i = g i)), by
      cases h : ε (Nat.unpair i).2 <;> simp [rankLevel, rankBit, frozen, h]⟩
  let u := finite.toFinset
  have hn : u.Nonempty := ⟨rankLevel ε f g 0, finite.mem_toFinset.mpr ⟨0,rfl⟩⟩
  have hm : IsGreatest (Set.range (rankLevel ε f g)) (u.max' hn) := by
    refine ⟨finite.mem_toFinset.mp (Finset.max'_mem u hn), ?_⟩
    exact fun y hy => Finset.le_max' u y (finite.mem_toFinset.mpr hy)
  obtain ⟨n,he⟩ := hm.1
  exact ⟨n,he.trans hm.csSup_eq.symm⟩

theorem peak_tail (K : ShellKernel) {b : Tests} {ε : ℕ → Bool}
    (hi : IncreasingTests b) (hs : Stabilizes b ε) (f g : ℕ → Bool) (m : ℕ) :
    IsGreatest ((K.observe b f g) '' Set.Ici m) (uniformCost ε f g) := by
  constructor
  · obtain ⟨n,hn⟩ := rank_max ε f g
    obtain ⟨M,hM⟩ := eventually_atTop.1 (heat_moving_on_rank shellRank b ε f g hs n)
    obtain ⟨l,hl,hr⟩ := shellRank_cofinal n (max m M)
    refine ⟨l,(le_max_left _ _).trans hl,le_antisymm (K.above hi hs f g l) ?_⟩
    have hh := K.below b f g l
    rw [hM l ((le_max_right _ _).trans hl) hr] at hh
    rw [← hn]
    exact hh
  · rintro _ ⟨l,_,rfl⟩
    exact K.above hi hs f g l

end ShellKernel
end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
