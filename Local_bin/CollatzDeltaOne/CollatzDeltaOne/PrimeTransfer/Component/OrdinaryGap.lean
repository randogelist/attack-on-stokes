import CollatzDeltaOne.PrimeTransfer.Component.ComponentMass
import CollatzDeltaOne.PrimeTransfer.Center

/-! A positive fraction of starts would fail if even one positive start
failed. The constant here is uniform in the start. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Component
open Finset Filter Topology CollatzAP Inverse
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def scale (T : ℕ) : ℕ := 32 * 5^(2*3^(Positive.TowardOne.Median.rank T))

theorem component_bound {T : ℕ} (hr : Reserve T) (n : ℕ) (hn : 0 < n) (N : ℕ) :
    ∃ X ≥ N, 0 < X ∧ X ≤ scale T * n * (members n X).card := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨y,hy,hm,hnr,he,hu⟩ := free_residue n hn (Positive.TowardOne.Median.rank T) a
  obtain ⟨X,hx,hX,hb⟩ := frequent hy hm hnr (ha y hy he) N
  refine ⟨X,hx,hX,hb.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [scale, mul_assoc]
  exact Nat.mul_le_mul_left _ hu

lemma miss {n : ℕ} (hn : ¬ CollatzDensity.OrdinaryTerminates n) (X : ℕ) :
    (members n X).card + (hits X).card ≤ X := by
  have hd : Disjoint (members n X) (hits X) := by
    apply disjoint_left.mpr
    intro m hm hh
    exact hn ((CollatzDensity.terminates_iff_ordinary n).mp
      (terminates_of_meets (mem_filter.mp hm).2
        ((CollatzDensity.terminates_iff_ordinary m).mpr ((mem_hits X m).mp hh).2.2)))
  rw [← card_union_of_disjoint hd]
  have sub : members n X ∪ hits X ⊆ Icc 1 X := by
    intro m hm
    rcases mem_union.mp hm with hm|hm
    · exact (mem_filter.mp hm).1
    · obtain ⟨hu,hl,_⟩ := (mem_hits X m).mp hm
      exact mem_Icc.mpr ⟨hl,hu⟩
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub

theorem deficit {T n : ℕ} (hr : Reserve T) (hn : 0 < n)
    (hb : ¬ CollatzDensity.OrdinaryTerminates n) {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    1 ≤ ((scale T * n : ℕ) : ℝ) * (1-δ) := by
  let C := scale T * n
  have hv : Tendsto (fun X => (C:ℝ)*(1-share X)) atTop (𝓝 ((C:ℝ)*(1-δ))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hd)
  by_contra! h
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp hv).2 1 h)
  obtain ⟨X,hx,hX,le⟩ := component_bound hr n hn N
  have hm : ((members n X).card:ℝ) + (hits X).card ≤ (X:ℝ) := by
    exact_mod_cast miss hb X
  have hk : (X:ℝ) ≤ (C:ℝ)*((members n X).card:ℝ) := by exact_mod_cast le
  have hs : (C:ℝ)*(1-share X) < 1 := hN X hx
  have hx' : (0:ℝ) < X := by positivity
  have eq : share X * (X:ℝ) = ((hits X).card:ℝ) := by
    rw [share, ←hits_count, div_mul_cancel₀ _ hx'.ne']
  have he := congrArg (fun z : ℝ => (C:ℝ)*z) eq
  linarith only [mul_lt_mul_of_pos_right hs hx', hk,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg C : (0:ℝ) ≤ C), he]

/-- The same explicit start used to improve the density floor works for
every component. The factor n is the original positive input. -/
theorem explicit_gap {n : ℕ} (hn : 0 < n) (hb : ¬ CollatzDensity.OrdinaryTerminates n)
    {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    1 ≤ ((scale Center.start * n : ℕ) : ℝ) * (1-δ) :=
  deficit Center.reserve hn hb hd

theorem uniform_gap : ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, Tendsto share atTop (𝓝 δ) →
    ∀ n : ℕ, 0 < n → ¬CollatzDensity.OrdinaryTerminates n →
      1 ≤ (C:ℝ) * n * (1-δ) := by
  obtain ⟨T,hr⟩ := reserve_exists
  refine ⟨scale T,by unfold scale; positivity,?_⟩
  intro δ hd n hn hb
  simpa only [Nat.cast_mul] using deficit hr hn hb hd

theorem ordinary_iff :
    Tendsto share atTop (𝓝 1) ↔ CollatzDensity.OrdinaryCollatz := by
  constructor
  · intro ht n hn
    by_contra hb
    obtain ⟨T,hr⟩ := reserve_exists
    have hh := deficit hr hn hb ht
    norm_num at hh
  · intro h
    apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have he : hits X = Icc 1 X := by
      ext n
      rw [mem_hits,mem_Icc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun hn => ⟨hn.2,hn.1,h n hn.1⟩⟩
    have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    rw [share, ←hits_count, he, Nat.card_Icc, Nat.add_sub_cancel, div_self hp.ne']

#print axioms component_bound
#print axioms explicit_gap
#print axioms uniform_gap
#print axioms ordinary_iff
end CollatzDeltaOne.PrimeTransfer.Component
end
