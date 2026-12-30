import CollatzDeltaOne.PrimeTransfer.Agreement.FiniteTest

/-!
For the *original* two-prime sample a transfer estimate is still required.
Only the infinite-time indicator, a constant row coefficient, and signed
column indicators are needed. No mixed clock limit is assumed.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Agreement.Panels
open Finset Filter Topology CollatzAP
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def octave (X : ℕ) := (Ico X (2*X)).filter (fun p => rootCheck p = true)
def box (m : ℕ) := octave (2^(m^3)) ×ˢ octave (2^(m^4))
def size (m : ℕ) : ℝ := (box m).card
def signOK (w : ℕ → ℝ) := ∀ n, w n = -1 ∨ w n = 0 ∨ w n = 1

/-- A restricted P32 assumption. All averages are over the whole rectangle. -/
def Transfer : Prop :=
  ∃ δ : ℝ, Tendsto share atTop (𝓝 δ) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    0 < size m ∧ ∀ w : ℕ → ℝ, signOK w →
    (∑ z ∈ box m, w z.2 * (bit (z.1*z.2) - δ)) ≤ ε * size m

/-- Keep any fixed positive proportion of columns. A separate anchor can
be chosen in each column. Only the displayed finite list must be joined. -/
def Stars (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m ≥ N, 0 < size m ∧
    ∃ (C : Finset ℕ) (y : ℕ → ℕ) (S : Finset (ℕ × ℕ)),
      S ⊆ box m ∧ (∀ z ∈ S, z.2 ∈ C ∧ Meets (z.1*z.2) (y z.2)) ∧
      η * size m ≤ ((box m).filter (fun z => z.2 ∈ C)).card ∧
      (((box m).filter (fun z => z.2 ∈ C)).card : ℝ) - S.card ≤ ε * size m

def predictor (C : Finset ℕ) (y : ℕ → ℕ) (q : ℕ) : ℝ :=
  if q ∈ C then (if Terminates (y q) then 1 else -1) else 0

lemma sign_predictor (C : Finset ℕ) (y : ℕ → ℕ) : signOK (predictor C y) := by
  intro q
  unfold predictor
  split_ifs <;> simp

lemma local_bound {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) {C : Finset ℕ} {y : ℕ → ℕ}
    {S : Finset (ℕ × ℕ)} (hs : ∀ z ∈ S, z.2 ∈ C ∧ Meets (z.1*z.2) (y z.2))
    (z : ℕ × ℕ) (hz : 0 < z.1*z.2) :
    (min δ (1-δ)+1) * (if z ∈ S then (1:ℝ) else 0) -
      (if z.2 ∈ C then (1:ℝ) else 0) ≤ predictor C y z.2 * (bit (z.1*z.2) - δ) := by
  by_cases h : z ∈ S
  · obtain ⟨hc,hm⟩ := hs z h
    by_cases ht : Terminates (y z.2)
    · have hh : hit (z.1*z.2) := ⟨hz, (CollatzDensity.terminates_iff_ordinary _).mp
        (terminates_of_meets hm ht)⟩
      simp only [h, hc, if_true, predictor, ht, bit, hh]
      linarith [min_le_right δ (1-δ)]
    · have hn : ¬hit (z.1*z.2) := fun he => ht (terminates_of_meets (meets_symm hm)
        ((CollatzDensity.terminates_iff_ordinary _).mpr he.2))
      simp only [h,hc, if_true,predictor,ht,if_false,bit,hn]
      linarith [min_le_left δ (1-δ)]
  · unfold predictor bit
    simp only [h, if_false, mul_zero]
    split_ifs <;> linarith

lemma table_bound {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) {m : ℕ} {C : Finset ℕ}
    {y : ℕ → ℕ} {S : Finset (ℕ × ℕ)} (hsub : S ⊆ box m)
    (hs : ∀ z ∈ S, z.2 ∈ C ∧ Meets (z.1*z.2) (y z.2)) :
    (min δ (1-δ)+1) * S.card - (((box m).filter (fun z => z.2 ∈ C)).card : ℝ) ≤
      ∑ z ∈ box m, predictor C y z.2 * (bit (z.1*z.2) - δ) := by
  have hp (z : ℕ × ℕ) (hz : z ∈ box m) : 0 < z.1*z.2 := by
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    exact Nat.mul_pos
      ((rootCheck_iff _).mp (mem_filter.mp h1).2).1.pos
      ((rootCheck_iff _).mp (mem_filter.mp h2).2).1.pos
  have he : (box m).filter (fun z => z ∈ S) = S := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
  have h := sum_le_sum (s := box m) (fun z hz => local_bound hd hu hs z (hp z hz))
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, ← sum_filter, he] at h
  simpa only [sum_const, nsmul_eq_mul, mul_one] using h

theorem stars_iff (tr : Transfer) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) :
    Tendsto share atTop (𝓝 1) ↔ Stars η := by
  obtain ⟨δ,hd,htr⟩ := tr
  constructor
  · intro h ε he N
    have e := tendsto_nhds_unique hd h
    subst δ
    obtain ⟨m,⟨hp,hb⟩,hm⟩ := ((htr ε he).and (eventually_ge_atTop N)).exists
    let C := (box m).image Prod.snd
    let S := (box m).filter (fun z => hit (z.1*z.2))
    have hall : (box m).filter (fun z => z.2 ∈ C) = box m := by
      exact filter_true_of_mem (fun z hz => mem_image_of_mem _ hz)
    refine ⟨m,hm,hp,C,fun _ => 1,S,filter_subset _ _,?_,?_,?_⟩
    · intro z hz
      obtain ⟨hzm,hit'⟩ := mem_filter.mp hz
      exact ⟨mem_image_of_mem _ hzm, (terminates_iff_meets_one _).mp
        ((CollatzDensity.terminates_iff_ordinary _).mpr hit'.2)⟩
    · rw [hall]
      exact mul_le_of_le_one_left hp.le h1
    · rw [hall]
      have hsum : ∑ z ∈ box m, bit (z.1*z.2) = (S.card:ℝ) := by
        unfold bit S
        rw [← sum_filter]
        simp
      have hh := hb (fun _ => -1) (fun _ => Or.inl rfl)
      simp only [neg_one_mul, neg_sub, sum_sub_distrib, hsum, sum_const,
        nsmul_eq_mul, mul_one] at hh
      exact hh
  · intro hs
    obtain ⟨hp,d,hl,hu,hd'⟩ := Improved.density
    have he := tendsto_nhds_unique hd' hd
    subst d
    have hpos := hp.trans_le hl
    suffices δ = 1 by rwa [← this]
    by_contra hn
    let a := min δ (1-δ)
    have ha : 0 < a := lt_min hpos (sub_pos.mpr (lt_of_le_of_ne hu hn))
    have ha1 : a ≤ 1 := (min_le_left _ _).trans hu
    let ε := a*η/4
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (htr ε hε)
    obtain ⟨m,hm,hp',C,y,S,hsub,hjoin,hC,hS⟩ := hs ε hε N
    have hb := (table_bound hpos.le hu hsub hjoin).trans
      ((hN m hm).2 _ (sign_predictor C y))
    let L : ℝ := ((box m).filter (fun z => z.2 ∈ C)).card
    change (a+1)*S.card - L ≤ ε * size m at hb
    change L - S.card ≤ ε * size m at hS
    change η * size m ≤ L at hC
    have hmul := mul_le_mul_of_nonneg_left hC ha.le
    have hmul' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ a+1)
    have hmul'' := mul_le_mul_of_nonneg_right ha1 (mul_pos hε hp').le
    have hstrict : 0 < ε * size m := mul_pos hε hp'
    change a*η/4 * size m > 0 at hstrict
    dsimp [ε] at hb hmul' hmul''
    linarith only [hb,hmul,hmul',hmul'',hstrict]

#print axioms table_bound
#print axioms stars_iff
end CollatzDeltaOne.PrimeTransfer.Agreement.Panels
end
