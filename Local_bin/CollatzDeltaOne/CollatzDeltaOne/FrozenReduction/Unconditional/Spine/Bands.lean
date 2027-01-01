import CollatzDeltaOne.FrozenReduction.Prefix

/-!
Count only odd inputs strictly between 2n and 6n. The time allowance
is allowed to vary with the particular finite certificate. No prescribed
rate of convergence of any trajectory is required.
-/
noncomputable section
namespace CollatzDeltaOne.FrozenReduction.Unconditional
open Filter Finset Topology
open CollatzDeltaOne.PrimeTransfer.Prices
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def observed (n T : ℕ) : Finset ℕ :=
  (range (6*n)).filter fun x => 6*n < 3*x ∧ Odd x ∧ ∃ t ≤ T, step^[t] x = 1

def Certificates (p q : ℕ) : Prop :=
  ∀ M : ℕ, ∃ n T : ℕ, M < n ∧ 2*n*p ≤ q * (observed n T).card

private theorem finite_time (S : Finset ℕ) (h : ∀ x ∈ S, reachesOne x) :
    ∃ T : ℕ, ∀ x ∈ S, ∃ t ≤ T, step^[t] x = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨j,hj⟩ := h a (mem_insert_self _ _)
    obtain ⟨T,ht⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    refine ⟨j+T, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨j, by omega, hj⟩
    · obtain ⟨i,hi,he⟩ := ht x hx
      exact ⟨i, by omega, he⟩

theorem observed_subset (n T : ℕ) : observed n T ⊆ band (6*n) := by
  intro x hx
  obtain ⟨hu,hl,ho,t,_,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu,hl,ho,t,ht⟩

theorem observed_exact (n : ℕ) : ∃ T, observed n T = band (6*n) := by
  obtain ⟨T,ht⟩ := finite_time (band (6*n)) (fun _ hx => (mem_filter.mp hx).2.2.2)
  refine ⟨T, Finset.Subset.antisymm (observed_subset n T) ?_⟩
  intro x hx
  obtain ⟨hu,hl,ho,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu,hl,ho,ht x hx⟩

/-- Neither even endpoint can itself be counted. -/
theorem split_band (n : ℕ) :
    (band (6*n)).card + (oddHits n).card = (oddHits (3*n)).card := by
  have hd : Disjoint (band (6*n)) (oddHits n) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have hl := (mem_filter.mp hx).2.1
    have hu := ((mem_oddHits _ _).mp hy).1
    omega
  have hs : band (6*n) ∪ oddHits n = oddHits (3*n) := by
    ext x
    rw [mem_union, mem_oddHits, mem_oddHits]
    constructor
    · rintro (hx | ⟨hu,hh,ho⟩)
      · obtain ⟨hu,hl,⟨j,hj⟩,hh⟩ := mem_filter.mp hx
        have hx' := mem_range.mp hu
        exact ⟨by omega, ⟨by omega, (Project.reachesOne_iff_ordinary x).mp hh⟩, by omega⟩
      · exact ⟨by omega,hh,ho⟩
    · rintro ⟨hu,hh,ho⟩
      by_cases hl : x ≤ 2*n
      · exact Or.inr ⟨hl,hh,ho⟩
      · obtain ⟨_,ht⟩ := hh
        exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega,
          ⟨x/2,by omega⟩, (Project.reachesOne_iff_ordinary x).mpr ht⟩)
  rw [← card_union_of_disjoint hd, hs]

theorem band_identity {n : ℕ} (hn : 0 < n) :
    2*(n:ℝ)*(3*oddShare (3*n) - oddShare n) = ((band (6*n)).card : ℝ) := by
  have h := oddShare_mul (show 0 < 3*n by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  have he : ((band (6*n)).card : ℝ) + (oddHits n).card = (oddHits (3*n)).card := by
    exact_mod_cast split_band n
  linarith only [h,oddShare_mul hn,he]

private theorem ratio_iff {p q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    (p:ℝ)/q ≤ 3*oddShare (3*n) - oddShare n ↔
      2*n*p ≤ q * (band (6*n)).card := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : (0:ℝ) < 2*(n:ℝ) := by positivity
  rw [div_le_iff₀ hq', ← mul_le_mul_iff_right₀ h2, ← mul_assoc (2*(n:ℝ)) _ (q:ℝ), band_identity hn,
    mul_comm ((band (6*n)).card:ℝ) (q:ℝ)]
  constructor <;> intro h <;> exact_mod_cast h

theorem certificates_of_lt {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {p q : ℕ} (hq : 0 < q) (hl : (p:ℝ)/q < δ) : Certificates p q := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((Intervals.interval_limit hd).eventually (lt_mem_nhds hl))
  intro M
  let n := m+M+1
  obtain ⟨T,ht⟩ := observed_exact n
  refine ⟨n,T,by unfold n; omega,?_⟩
  rw [ht]
  exact (ratio_iff (n := n) (p := p) hq (by unfold n; omega)).mp (hm n (by unfold n; omega)).le

theorem le_of_certificates {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {p q : ℕ} (hq : 0 < q) (hc : Certificates p q) : (p:ℝ)/q ≤ δ := by
  by_contra! h
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((Intervals.interval_limit hd).eventually (gt_mem_nhds h))
  obtain ⟨n,T,hn,ht⟩ := hc M
  refine not_lt_of_ge ?_ (hM n hn.le)
  exact (ratio_iff (p := p) hq (show 0 < n by omega)).mpr
    (ht.trans (Nat.mul_le_mul_left q (card_le_card (observed_subset n T))))

/-- One fixed positive margin works for the entire cofinal family.
An excess shrinking with n would not establish a strict inequality. -/
def Margin (p q : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ Certificates (p*k+1) (q*k)

theorem strict_iff {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {p q : ℕ} (hq : 0 < q) : (p:ℝ)/q < δ ↔ Margin p q := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  constructor
  · intro h
    have hgap := sub_pos.mpr ((div_lt_iff₀ hq').mp h)
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / (δ*(q:ℝ)-p))
    have hk' : 0 < k := Nat.cast_pos.mp ((one_div_pos.mpr hgap).trans hk)
    refine ⟨k,hk',certificates_of_lt (p := p*k+1) hd (Nat.mul_pos hq hk') ?_⟩
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hq hk') : (0:ℝ) < ↑(q*k))]
    push_cast
    linarith only [(div_lt_iff₀ hgap).mp hk]
  · rintro ⟨k,hk,hc⟩
    refine lt_of_lt_of_le ?_ (le_of_certificates hd (Nat.mul_pos hq hk) hc)
    rw [div_lt_div_iff₀ hq' (Nat.cast_pos.mpr (Nat.mul_pos hq hk))]
    push_cast
    linarith only [hq']

theorem share_limit {δ : ℝ} (hd : HasDensity δ) : Tendsto share atTop (𝓝 δ) := by
  change Tendsto (fun n : ℕ =>
    (DensityCounts.count (CollatzDensity.Predecessor 1) (n+1) : ℝ) / n) atTop (𝓝 δ)
  simpa only [HasDensity, Project.count_eq_prefix] using hd

theorem frozen_iff : Frozen ↔ Margin 5105969167145296222076024 (10^15937) := by
  have he {δ : ℝ} (hd : HasDensity δ) :
      decimalFloor < δ ↔ Margin 5105969167145296222076024 (10^15937) := by
    simpa only [decimalFloor, Nat.cast_pow, Nat.cast_ofNat] using
      (strict_iff (p := 5105969167145296222076024) (q := 10^15937) (share_limit hd)
        (pow_pos (by decide : (0:ℕ) < 10) _))
  constructor
  · rintro ⟨δ,hd,_,hl,_⟩
    exact (he hd).mp hl
  · intro hc
    obtain ⟨δ,hd,_,hu⟩ := Prefix.positive
    exact ⟨δ,hd,dyadic_lt_frozen,(he hd).mpr hc,hu⟩

#print axioms band_identity
#print axioms strict_iff
#print axioms frozen_iff
end CollatzDeltaOne.FrozenReduction.Unconditional
end
