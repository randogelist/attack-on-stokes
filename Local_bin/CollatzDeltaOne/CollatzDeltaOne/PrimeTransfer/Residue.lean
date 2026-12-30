import CollatzDeltaOne.PrimeTransfer.Component.OrdinaryGap

/-!
A single fixed residue class modulo any power of three detects density one.
The anchor and the two meeting times may depend on the certificate. Each
test uses finite shortcut orbits. The proof does not assume prime transfer.
-/
namespace CollatzDeltaOne.PrimeTransfer

open Finset Filter Topology CollatzAP
open DensityCounts
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Count a miss when none of the two bounded orbit segments coincide. -/
def residueMisses (t a X y T : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => n % (3^t) = a % (3^t) ∧
    ¬ 0 < ((range (T+1)).filter fun i =>
      0 < ((range (T+1)).filter fun j => orbit i n = orbit j y).card).card

theorem mem_residueMisses (t a X y T n : ℕ) :
    n ∈ residueMisses t a X y T ↔ n ∈ Icc 1 X ∧ n % (3^t) = a % (3^t) ∧
      ¬ (∃ i ∈ range (T+1), ∃ j ∈ range (T+1), orbit i n = orbit j y) := by
  simp only [residueMisses, mem_filter, card_pos, Finset.Nonempty, and_assoc]

/-- At each precision, one cutoff and one bounded orbit table suffice.
The modulus is fixed before the precision tends to infinity. -/
def ResidueTest (t a : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ X ≥ k, ∃ y T : ℕ, k * (residueMisses t a X y T).card < X

/-- Injective pivot branches transport any meeting-invariant property
of positive lower density into the prescribed residue. -/
theorem residue_positiveLower (t a : ℕ) {p : ℕ → Prop}
    (hi : CollatzDensity.Invariant p) (hd : PositiveLower p) :
    PositiveLower (fun n => p n ∧ n % (3^t) = a % (3^t)) := by
  have hodd := positiveLower_odd hd (by
    intro n hn
    exact hi (2*n) n ⟨1, 0, h_double n⟩ hn)
  have hL : 0 < (5:ℕ)^(3^t) := by positivity
  refine positiveLower_scaled (J := 3^t) hL (by positivity) hodd ?_
  intro X
  apply count_branches (fun j n m => pivot j n = m)
  · intro n hn hp
    obtain ⟨j, hj, he⟩ := CollatzDensity.bounded_pivot_residue t a n
    have ho : n % 2 = 1 := hp.2
    have hu := (CollatzDensity.pivot_growth j n (by omega)).trans
      (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) hj.le))
    exact ⟨j, pivot j n, hj, hu.trans_lt (Nat.mul_lt_mul_of_pos_left hn hL),
      ⟨hi n _ (pivot_meets j n ho) hp.1, he⟩, rfl⟩
  · intro j u v m hu hv
    exact CollatzDensity.pivot_injective j u v (hu.trans hv.symm)

private theorem residue_hit_invariant : CollatzDensity.Invariant hit := by
  intro u v hm hu
  have h := (CollatzDensity.terminates_iff_ordinary u).mpr hu.2
  exact ⟨CollatzDensity.meets_positive hm hu.1,
    (CollatzDensity.terminates_iff_ordinary v).mp
      (terminates_of_meets (meets_symm hm) h)⟩

private theorem residue_count_eq (p : ℕ → Prop) (hp : ∀ n, p n → 0 < n) (X : ℕ)
    [DecidablePred p] :
    DensityCounts.count p (X+1) = ((Icc 1 X).filter p).card := by
  have he : (members p (X+1)).toFinset = (Icc 1 X).filter p := by
    ext n
    rw [List.mem_toFinset, mem_members, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨hp n h.2, Nat.le_of_lt_succ h.1⟩, h.2⟩,
      fun h => ⟨Nat.lt_succ_of_le h.1.2, h.2⟩⟩
  rw [← he, List.toFinset_card_of_nodup (members_nodup _ _)] <;> rfl

private theorem bad_ratio (X : ℕ) (hx : 0 < X) :
    (DensityCounts.count CollatzDensity.Bad (X+1) : ℝ) / X = 1 - share X := by
  classical
  have he : (Icc 1 X).filter CollatzDensity.Bad =
      (Icc 1 X).filter (fun n => ¬ hit n) := by
    ext n
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hn, _, hb⟩
      exact ⟨hn, fun h => hb ((CollatzDensity.terminates_iff_ordinary n).mpr h.2)⟩
    · rintro ⟨hn, hb⟩
      have hp : 0 < n := (mem_Icc.mp hn).1
      exact ⟨hn, hp, fun h => hb ⟨hp, (CollatzDensity.terminates_iff_ordinary n).mp h⟩⟩
  have hsum : DensityCounts.count hit (X+1) +
      DensityCounts.count CollatzDensity.Bad (X+1) = X := by
    rw [residue_count_eq hit (fun _ h => h.1),
      residue_count_eq CollatzDensity.Bad (fun _ h => h.1), he,
      card_filter_add_card_filter_not, Nat.card_Icc, Nat.add_sub_cancel]
  apply eq_sub_of_add_eq
  rw [add_comm, share, ← add_div, ← Nat.cast_add, hsum, div_self (Nat.cast_ne_zero.mpr hx.ne')]

private theorem lower_of_residue_ratio {p : ℕ → Prop} {f : ℕ → ℝ} {d : ℝ}
    (he : ∀ X : ℕ, 0 < X → (DensityCounts.count p (X+1) : ℝ) / X = f X)
    (hd : 0 < d) (ht : Tendsto f atTop (𝓝 d)) : PositiveLower p := by
  obtain ⟨c, hc⟩ := exists_nat_gt (1 / d)
  have hc' : (0:ℝ) < c := (div_pos zero_lt_one hd).trans hc
  have hl : 1 / (c:ℝ) < d := by
    rw [div_lt_iff₀ hc', mul_comm]
    exact (div_lt_iff₀ hd).mp hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.mp ht).1 _ hl)
  refine ⟨c, Nat.cast_pos.mp hc', N+2, ?_⟩
  intro X hX
  obtain ⟨Y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show X ≠ 0 by omega)
  have hy : 0 < Y := by omega
  have hf : 1 / (c:ℝ) < (DensityCounts.count p (Y+1) : ℝ) / Y := by
    rw [he Y hy]
    exact hN Y (by omega)
  rw [div_lt_div_iff₀ hc' (Nat.cast_pos.mpr hy), one_mul, mul_comm _ (c:ℝ)] at hf
  exact Nat.succ_le_of_lt (show Y < c * DensityCounts.count p (Y+1) by exact_mod_cast hf)

/-- In an interior limit, both fates have positive lower density even after
restricting to the same fixed ternary class. -/
theorem residue_both_fates (t a : ℕ) {δ : ℝ} (hp : 0 < δ) (hu : δ < 1)
    (ht : Tendsto share atTop (𝓝 δ)) :
    PositiveLower (fun n => hit n ∧ n % (3^t) = a % (3^t)) ∧
    PositiveLower (fun n => CollatzDensity.Bad n ∧ n % (3^t) = a % (3^t)) := by
  have hh : PositiveLower hit :=
    lower_of_residue_ratio (p := hit) (f := share) (fun _ _ => rfl) hp ht
  have hb : PositiveLower CollatzDensity.Bad :=
    lower_of_residue_ratio (p := CollatzDensity.Bad) (f := fun X => 1-share X) bad_ratio
      (sub_pos.mpr hu) (tendsto_const_nhds.sub ht)
  exact ⟨residue_positiveLower t a residue_hit_invariant hh,
    residue_positiveLower t a CollatzDensity.bad_invariant hb⟩

private theorem residue_opposite (t a X y T : ℕ) {p : ℕ → Prop}
    (hp : ∀ n, p n → 0 < n) (hn : ∀ n, p n → ¬ Meets n y) :
    DensityCounts.count (fun n => p n ∧ n % (3^t) = a % (3^t)) (X+1) ≤
      (residueMisses t a X y T).card := by
  classical
  rw [residue_count_eq (fun n => p n ∧ n % (3^t) = a % (3^t)) (fun n h => hp n h.1)]
  apply card_le_card
  intro n h
  obtain ⟨hx, hpn, hr⟩ := mem_filter.mp h
  refine (mem_residueMisses _ _ _ _ _ _).mpr ⟨hx, hr, ?_⟩
  rintro ⟨i, _, j, _, he⟩
  exact hn n hpn ⟨i, j, he⟩

private theorem residue_hits_bounded (t a X : ℕ) :
    ∃ T : ℕ, (residueMisses t a X 1 T).card ≤ DensityCounts.count CollatzDensity.Bad (X+1) := by
  classical
  have hex (n : ℕ) : ∃ i : ℕ, Terminates n → orbit i n = 1 := by
    by_cases h : Terminates n
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose i hi using hex
  let T := (Icc 1 X).sup i
  refine ⟨T, ?_⟩
  rw [residue_count_eq CollatzDensity.Bad (fun _ h => h.1)]
  apply card_le_card
  intro n hn
  obtain ⟨hx, _, hmiss⟩ := (mem_residueMisses _ _ _ _ _ _).mp hn
  refine mem_filter.mpr ⟨hx, (mem_Icc.mp hx).1, ?_⟩
  intro h
  have hle : i n ≤ T := Finset.le_sup (f := i) hx
  exact hmiss ⟨i n, mem_range.mpr (Nat.lt_succ_of_le hle), 0,
    mem_range.mpr (Nat.succ_pos _), hi n h⟩

theorem residue_criterion (t a : ℕ) :
    Tendsto share atTop (𝓝 1) ↔ ResidueTest t a := by
  constructor
  · intro ht k hk
    have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have hl : (1:ℝ) - 1/k < 1 := sub_lt_self _ (by positivity)
    obtain ⟨X, hx, hs⟩ := ((eventually_ge_atTop k).and ((tendsto_order.mp ht).1 _ hl)).exists
    have hx' : 0 < X := hk.trans hx
    have hsmall : (DensityCounts.count CollatzDensity.Bad (X+1) : ℝ) / X < 1/k := by
      rw [bad_ratio X hx']
      linarith only [hs]
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hx') hp, one_mul, mul_comm _ (k:ℝ)] at hsmall
    have hcount : k * DensityCounts.count CollatzDensity.Bad (X+1) < X := by
      exact_mod_cast hsmall
    obtain ⟨T, hT⟩ := residue_hits_bounded t a X
    exact ⟨X, hx, 1, T, (Nat.mul_le_mul_left k hT).trans_lt hcount⟩
  · intro h
    obtain ⟨hb, δ, hl, hu, ht⟩ := Front.density
    suffices δ = 1 by rwa [← this]
    by_contra hn
    obtain ⟨⟨c, _, N, hc⟩, ⟨d, _, M, hd⟩⟩ :=
      residue_both_fates t a (hb.trans_le hl) (lt_of_le_of_ne hu hn) ht
    let k := c+d+N+M+1
    obtain ⟨X, hx, y, T, hsmall⟩ := h k (by unfold k; omega)
    have hck : c ≤ k := by unfold k; omega
    have hdk : d ≤ k := by unfold k; omega
    have hlarge : X+1 ≤ k * (residueMisses t a X y T).card := by
      by_cases hy : Terminates y
      · refine (hd (X+1) (by unfold k at hx; omega)).trans
          (Nat.mul_le_mul hdk ?_)
        refine residue_opposite t a X y T (p := CollatzDensity.Bad) (fun _ h => h.1) ?_
        exact fun _ h hmeet => h.2 (terminates_of_meets hmeet hy)
      · refine (hc (X+1) (by unfold k at hx; omega)).trans
          (Nat.mul_le_mul hck ?_)
        refine residue_opposite t a X y T (p := hit) (fun _ h => h.1) ?_
        intro n hn hmeet
        exact hy (terminates_of_meets (meets_symm hmeet)
          ((CollatzDensity.terminates_iff_ordinary n).mpr hn.2))
    omega

/-- A single failure forces positive lower density of failures. -/
theorem bad_lower {n : ℕ} (hn : CollatzDensity.Bad n) :
    PositiveLower CollatzDensity.Bad := by
  obtain ⟨_,δ,_,hu,ht⟩ := Front.density
  have hlt : δ < 1 := by
    refine lt_of_le_of_ne hu ?_
    intro he
    subst δ
    exact hn.2 ((CollatzDensity.terminates_iff_ordinary n).mpr
      (Component.ordinary_iff.mp ht n hn.1))
  exact lower_of_residue_ratio (p := CollatzDensity.Bad) (f := fun X => 1-share X)
    bad_ratio (sub_pos.mpr hlt) (tendsto_const_nhds.sub ht)

/-- Specialize to the project's progression 768t + 763, without a
separate hypothesis about the density of every predecessor set. -/
theorem progression_iff :
    CollatzDensity.ProgressionDensityOne ↔ CollatzDensity.OrdinaryCollatz := by
  rw [← CollatzDensity.collatz_iff_ordinary]
  refine ⟨?_,CollatzDensity.collatz_implies_progression_density_one⟩
  intro h n hn
  by_contra hb
  have hd := CollatzDensity.density_transfer CollatzDensity.bad_invariant
    (bad_lower (n := n) ⟨hn,hb⟩)
  exact positiveLower_not_upperDensityOne
    (positiveLower_mono hd (fun _ hx => hx.2)) h

#print axioms bad_lower
#print axioms progression_iff
#print axioms residue_positiveLower
#print axioms residue_both_fates
#print axioms residue_criterion

end CollatzDeltaOne.PrimeTransfer
