import Erdos128Transfer.Spine.Certificates

/-!
BX26.12. The ten labels are 01, 02, 03, 04, 12, 13, 14, 23, 24, 34.
The thirty trials use the six possible omissions at each of five centers.
All counts below are finite natural-number calculations. The costs, class
deviations and exceptional masses in the averaging identities are arbitrary
real numbers.
-/

noncomputable section

namespace Erdos128Transfer.Petersen.Counts

open Finset

abbrev Label := Fin 10
abbrev Trial := Fin 30
abbrev Symbol := Fin 5

def fstLabel : Label → Symbol := ![0,0,0,0,1,1,1,2,2,3]
def sndLabel : Label → Symbol := ![1,2,3,4,2,3,4,3,4,4]

def center (t : Trial) : Symbol := ⟨t.val / 6, by omega⟩

def omitted : Trial → Label :=
  ![4,5,6,7,8,9, 1,2,3,7,8,9, 0,2,3,5,6,9,
    0,1,3,4,6,8, 0,1,2,4,5,7]

def incident (s : Symbol) (i : Label) : Bool :=
  (fstLabel i == s) || (sndLabel i == s)

def adjacent (i j : Label) : Bool :=
  !(incident (fstLabel i) j || incident (sndLabel i) j)

def useLabel (t : Trial) (i : Label) : Bool :=
  !(incident (center t) i) && (i != omitted t)

def bit (p : Bool) : ℕ := if p then 1 else 0

private theorem combine_div {α : Type*} [Fintype α] (f : α → ℝ) (a : ℝ) :
    (∑ i, f i / a) = (∑ i, f i) / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

section FiniteCounts

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem labels_distinct : ∀ i j : Label,
    fstLabel i = fstLabel j → sndLabel i = sndLabel j → i = j := by decide

theorem labels_sorted : ∀ i : Label, fstLabel i < sndLabel i := by decide

theorem trials_distinct : ∀ s t : Trial,
    center s = center t → omitted s = omitted t → s = t := by decide

theorem omitted_avoids : ∀ t : Trial, incident (center t) (omitted t) = false := by
  decide

theorem row_size : ∀ t : Trial, (∑ i, bit (useLabel t i)) = 5 := by decide

theorem center_count : ∀ s : Symbol, (∑ t, bit (center t == s)) = 6 := by decide

theorem incidence_count : ∀ i : Label, (∑ s, bit (incident s i)) = 2 := by decide

theorem degree_count : ∀ i : Label, (∑ j, bit (adjacent i j)) = 3 := by decide

theorem adj_symm : ∀ i j : Label, adjacent i j = adjacent j i := by decide

theorem adj_diag : ∀ i : Label, adjacent i i = false := by decide

theorem count15 : ∀ i : Label, (∑ t, bit (useLabel t i)) = 15 := by decide

theorem count_joint : ∀ i j : Label,
    (∑ t, bit (useLabel t i) * bit (useLabel t j)) =
      if i = j then 15 else if adjacent i j then 4 else 8 := by decide

end FiniteCounts

def mask (t : Trial) (i : Label) : ℝ := (bit (useLabel t i) : ℝ)
def A (i j : Label) : ℝ := (bit (adjacent i j) : ℝ)

theorem row_sum (i : Label) : (∑ j, A i j) = 3 := by
  unfold A
  exact_mod_cast degree_count i

theorem col_sum (j : Label) : (∑ i, A i j) = 3 := by
  calc
    _ = ∑ i, A j i := by
      apply Finset.sum_congr rfl
      intro i _
      unfold A
      rw [adj_symm i j]
    _ = 3 := row_sum j

theorem sum_mask (i : Label) : (∑ t, mask t i) = 15 := by
  unfold mask
  exact_mod_cast count15 i

theorem sum_mask_pair (i j : Label) :
    (∑ t, mask t i * mask t j) =
      8 + (if i = j then 7 else 0) - 4 * A i j := by
  have hc : (∑ t, mask t i * mask t j) =
      ((∑ t, bit (useLabel t i) * bit (useLabel t j) : ℕ) : ℝ) := by
    simp only [mask, Nat.cast_sum, Nat.cast_mul]
  rw [hc, count_joint]
  by_cases h : i = j
  · subst j
    norm_num [A, bit, adj_diag]
  · cases ha : adjacent i j <;> norm_num [A, bit, h, ha]

/-- R uses unordered disjoint pairs, obtained by halving an ordered sum. -/
def R (d : Label → ℝ) : ℝ := (∑ i, ∑ j, A i j * (d i * d j)) / 2

def U (d : Label → ℝ) : ℝ := ∑ i, d i ^ 2

def deviation (d : Label → ℝ) (t : Trial) : ℝ := ∑ i, mask t i * d i

def initialCost (d : Label → ℝ) (t : Trial) : ℝ :=
  (∑ i, ∑ j, (mask t i * mask t j) * (A i j * ((1 + d i) * (1 + d j)))) / 2

def starExcess (d : Label → ℝ) (s : Symbol) : ℝ :=
  ∑ i, (bit (incident s i) : ℝ) * d i

private theorem swap_trials (f : Trial → Label → Label → ℝ) :
    (∑ t, ∑ i, ∑ j, f t i j) = ∑ i, ∑ j, ∑ t, f t i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_starExcess (d : Label → ℝ) {b : ℝ} (hd : ∑ i, d i = -b) :
    (∑ s, starExcess d s) = -2 * b := by
  unfold starExcess
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, 2 * d i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul]
      have h : (∑ s, (bit (incident s i) : ℝ)) = 2 := by
        exact_mod_cast incidence_count i
      rw [h]
    _ = _ := by rw [← Finset.mul_sum, hd]; ring

theorem sum_y (e : Symbol → ℝ) {b : ℝ} (he : ∑ i, e i = b) :
    (∑ t, e (center t)) = 6 * b := by
  calc
    _ = ∑ t, ∑ s, (bit (center t == s) : ℝ) * e s := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single (center t)]
      · simp [bit]
      · intro s _ h
        simp [bit, Ne.symm h]
      · simp
    _ = ∑ s, 6 * e s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul]
      have h : (∑ t, (bit (center t == s) : ℝ)) = 6 := by
        exact_mod_cast center_count s
      rw [h]
    _ = _ := by rw [← Finset.mul_sum, he]

theorem sum_deviation (d : Label → ℝ) {b : ℝ} (hd : ∑ i, d i = -b) :
    (∑ t, deviation d t) = -15 * b := by
  unfold deviation
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, 15 * d i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, sum_mask]
    _ = _ := by rw [← Finset.mul_sum, hd]; ring

private theorem square_expansion (d : Label → ℝ) (t : Trial) :
    deviation d t ^ 2 =
      ∑ i, ∑ j, (mask t i * mask t j) * (d i * d j) := by
  unfold deviation
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_deviation_sq (d : Label → ℝ) {b : ℝ} (hd : ∑ i, d i = -b) :
    (∑ t, deviation d t ^ 2) = 7 * U d - 8 * R d + 8 * b ^ 2 := by
  simp only [square_expansion]
  rw [swap_trials]
  calc
    _ = ∑ i, ∑ j,
        (8 * (d i * d j) + (if i = j then 7 * d i ^ 2 else 0) -
          4 * (A i j * (d i * d j))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, sum_mask_pair]
      by_cases h : i = j
      · rw [if_pos h, if_pos h]
        subst j
        ring
      · simp only [if_neg h]
        ring
    _ = _ := by
      have hh : (∑ i, ∑ j, d i * d j) = b ^ 2 := by
        simp only [← Finset.mul_sum]
        rw [← Finset.sum_mul, hd]
        ring
      have hh' : (∑ i, ∑ j, if i = j then 7 * d i ^ 2 else 0) = 7 * U d := by
        simp [U, Finset.mul_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hh']
      have hs (c : ℝ) (f : Label → Label → ℝ) :
          (∑ i, ∑ j, c * f i j) = c * (∑ i, ∑ j, f i j) := by
        simp only [Finset.mul_sum]
      rw [hs 8 (fun i j => d i * d j), hh,
        hs 4 (fun i j => A i j * (d i * d j))]
      unfold R
      ring

private theorem edge_occurrences (i j : Label) :
    (∑ t, mask t i * mask t j) * A i j = 4 * A i j := by
  rw [sum_mask_pair]
  by_cases h : i = j
  · subst j
    simp [A, adj_diag, bit]
  · cases ha : adjacent i j <;> norm_num [A, h, ha, bit]

private theorem template_total (d : Label → ℝ) {b : ℝ} (hd : ∑ i, d i = -b) :
    (∑ i, ∑ j, A i j * ((1 + d i) * (1 + d j))) =
      30 - 6 * b + 2 * R d := by
  have hc : (∑ i, ∑ j, A i j) = 30 := by
    norm_num [row_sum, Label, nsmul_eq_mul]
  have hl : (∑ i, ∑ j, A i j * d i) = -3 * b := by
    simp only [← Finset.sum_mul, row_sum]
    rw [← Finset.mul_sum, hd]
    ring
  have hr : (∑ i, ∑ j, A i j * d j) = -3 * b := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, col_sum]
    rw [← Finset.mul_sum, hd]
    ring
  calc
    _ = ∑ i, ∑ j, (A i j + A i j * d i + A i j * d j + A i j * (d i * d j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, hc, hl, hr]
      unfold R
      ring

theorem sum_initial (d : Label → ℝ) {b : ℝ} (hd : ∑ i, d i = -b) :
    (∑ t, initialCost d t) = 60 - 12 * b + 4 * R d := by
  unfold initialCost
  rw [combine_div, swap_trials]
  have hx : (∑ i, ∑ j, ∑ t, (mask t i * mask t j) *
      (A i j * ((1 + d i) * (1 + d j)))) =
      4 * (∑ i, ∑ j, A i j * ((1 + d i) * (1 + d j))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, ← mul_assoc, edge_occurrences]
    ring
  rw [hx, template_total d hd]
  ring

theorem U_bound (d : Label → ℝ) {D : ℝ} (hd : ∀ i, |d i| ≤ D) :
    U d ≤ 10 * D ^ 2 := by
  unfold U
  calc
    _ ≤ ∑ _i : Label, D ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := hd i
      calc
        d i ^ 2 = |d i| ^ 2 := (sq_abs _).symm
        _ ≤ D ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp [Label, nsmul_eq_mul]

/-- Each pair of distinct stars shares one label. -/
theorem common_label : ∀ s t : Symbol, s ≠ t →
    ∃ i : Label, incident s i = true ∧ incident t i = true := by decide

/-- The ten-label range estimate needs no chosen connecting paths. -/
theorem spread20 (d : Label → ℝ) (lo hi : Symbol → ℝ) {b D : ℝ}
    (hb : 0 ≤ b) (hd : ∑ i, d i = -b) (ha : ∃ i, |d i| = D)
    (hle : ∀ s, lo s ≤ hi s)
    (hmem : ∀ s i, incident s i = true → lo s ≤ d i ∧ d i ≤ hi s) :
    20 * (D - b/10) ≤ 9 * (∑ s, (hi s - lo s)) := by
  obtain ⟨s₀, _, hmax⟩ := Finset.exists_max_image Finset.univ lo Finset.univ_nonempty
  let c := lo s₀
  let r := ∑ s, (hi s - lo s)
  have hc (s : Symbol) : lo s ≤ c ∧ c ≤ hi s := by
    refine ⟨hmax s (mem_univ s), ?_⟩
    by_cases h : s₀ = s
    · rw [← h]
      exact hle s₀
    obtain ⟨i, h₁, h₂⟩ := common_label s₀ s h
    exact (hmem s₀ i h₁).1.trans (hmem s i h₂).2
  have two (i : Label) : (∑ s, (bit (incident s i) : ℝ)) = 2 := by
    exact_mod_cast incidence_count i
  have bound (i j : Label) : 2 * (d i - d j) ≤ r := by
    calc
      _ = ∑ s, ((bit (incident s i) : ℝ) * (d i - c) +
          (bit (incident s j) : ℝ) * (c - d j)) := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, two, two]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro s _
        have h₁ : (bit (incident s i) : ℝ) * (d i - c) ≤ hi s - c := by
          cases he : incident s i with
          | false => simpa [bit] using sub_nonneg.mpr (hc s).2
          | true => simpa [bit] using sub_le_sub (hmem s i he).2 (le_refl c)
        have h₂ : (bit (incident s j) : ℝ) * (c - d j) ≤ c - lo s := by
          cases he : incident s j with
          | false => simpa [bit] using sub_nonneg.mpr (hc s).1
          | true => simpa [bit] using sub_le_sub (le_refl c) (hmem s j he).1
        linarith only [h₁,h₂]
  obtain ⟨i, hiD⟩ := ha
  have up : (∑ j, (2 * (d i - d j) + if j = i then r else 0)) ≤
      ∑ _j : Label, r := by
    apply sum_le_sum
    intro j _
    by_cases he : j = i
    · simp [he]
    · simpa [he] using bound i j
  have down : (∑ j, (2 * (d j - d i) + if j = i then r else 0)) ≤
      ∑ _j : Label, r := by
    apply sum_le_sum
    intro j _
    by_cases he : j = i
    · simp [he]
    · simpa [he] using bound j i
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hd] at up down
  simp [Label, nsmul_eq_mul] at up down
  change 20 * (D - b/10) ≤ 9 * r
  rcases le_total 0 (d i) with h | h
  · rw [abs_of_nonneg h] at hiD
    linarith only [hiD, up, hb]
  · rw [abs_of_nonpos h] at hiD
    linarith only [hiD, down]

theorem star_spread {D b : ℝ} (d : Label → ℝ) (star : Symbol → StarTrial D)
    (hb : 0 ≤ b) (hd : ∑ i, d i = -b) (ha : ∃ i, |d i| = D)
    (hmem : ∀ s i, incident s i = true →
      (star s).a - 1 ≤ d i ∧ d i ≤ (star s).e - 1) :
    2 * (D - b/10) ≤ ∑ s, (star s).spread := by
  have hle (s : Symbol) : (star s).a ≤ (star s).e :=
    (star s).hac.trans ((star s).hcd.trans (star s).hde)
  have hp := spread20 d (fun s => (star s).a - 1) (fun s => (star s).e - 1)
    hb hd ha (fun s => sub_le_sub (hle s) le_rfl) hmem
  have he (s : Symbol) : (star s).e - 1 - ((star s).a - 1) = (star s).spread := by
    unfold StarTrial.spread
    ring
  simp only [he] at hp
  have hn : 0 ≤ ∑ s, (star s).spread :=
    sum_nonneg fun s _ => sub_nonneg.mpr (hle s)
  linarith only [hp, hn]

/-- The remaining data come from the normal/exception partition, the
local star intervals and the graph cost comparison. The incidence sums,
moment identities and squared-deviation bound are no longer fields. -/
structure Data {α : Type*} (cost : α → ℝ) where
  B : ℝ
  b : ℝ
  D : ℝ
  J : ℝ
  L : ℝ
  initialMissing : ℝ
  initial_bound : initialMissing ≤ 9 / 100000
  bad_charge : (3 / 100) * B ≤ 2 * initialMissing
  b_nonneg : 0 ≤ b
  b_le : b ≤ B
  D_nonneg : 0 ≤ D
  D_le : D ≤ 4 / 1000 + B
  J_nonneg : 0 ≤ J
  L_nonneg : 0 ≤ L
  normal_charge : (1 - D) * J ≤ 2 * B * L
  d : Label → ℝ
  total : ∑ i, d i = -b
  bound : ∀ i, |d i| ≤ D
  e : Symbol → ℝ
  exc_nonneg : ∀ s, 0 ≤ e s
  exc_total : ∑ s, e s = b
  star : Symbol → StarTrial D
  star_mass : ∀ s, (star s).excess = starExcess d s
  attained : ∃ i, |d i| = D
  interval : ∀ s i, incident s i = true →
    (star s).a - 1 ≤ d i ∧ d i ≤ (star s).e - 1
  choiceA : Symbol → α
  costA : ∀ s, 100 * cost (choiceA s) ≤ (star s).template + J
  choiceB : Trial → α
  costB : (∑ t, 100 * cost (choiceB t)) ≤
    (∑ t, (initialCost d t - deviation d t - e (center t) +
      D * |deviation d t + e (center t)| +
      (18 / 100 + B) * e (center t) + (e (center t)) ^ 2 / 2)) +
      30 * (J - (2 / 15) * (1 - 5 * D / (1 - D)) * L)

def Data.toCertificate {α : Type*} {cost : α → ℝ} (p : Data cost) : Certificate cost where
  initialMissing := p.initialMissing
  B := p.B
  b := p.b
  D := p.D
  J := p.J
  L := p.L
  U := U p.d
  R := R p.d
  initial_bound := p.initial_bound
  bad_charge := p.bad_charge
  b_nonneg := p.b_nonneg
  b_le := p.b_le
  D_nonneg := p.D_nonneg
  deviation := p.D_le
  J_nonneg := p.J_nonneg
  L_nonneg := p.L_nonneg
  normal_charge := p.normal_charge
  star := p.star
  choiceA := p.choiceA
  sum_excess := by
    simp only [p.star_mass]
    exact sum_starExcess p.d p.total
  sum_spread := star_spread p.d p.star p.b_nonneg p.total p.attained p.interval
  costA := p.costA
  choiceB := p.choiceB
  initial := initialCost p.d
  offsetMass := deviation p.d
  y := fun t => p.e (center t)
  y_bounds := by
    intro t
    refine ⟨p.exc_nonneg _, ?_⟩
    rw [← p.exc_total]
    exact Finset.single_le_sum (f := p.e) (fun s _ => p.exc_nonneg s)
      (Finset.mem_univ (center t))
  sum_y := sum_y p.e p.exc_total
  sum_delta := sum_deviation p.d p.total
  sum_initial := sum_initial p.d p.total
  sum_delta_sq := sum_deviation_sq p.d p.total
  U_bound := U_bound p.d p.bound
  costB := p.costB

theorem sparse {α : Type*} {cost : α → ℝ} (p : Data cost) :
    ∃ a : α, cost a ≤ 1 / 50 :=
  sparse_of_certificate p.toCertificate

end Erdos128Transfer.Petersen.Counts

namespace Erdos128Transfer.Graph

theorem sparse_petersen_counts {ι : Type*} [Fintype ι] (G : Graph ι)
    {w : ι → ℝ} (p : Petersen.Counts.Data (G.profileCost w)) :
    ∃ y, Half w y ∧ G.cost y ≤ 1 / 50 :=
  G.sparse_petersen p.toCertificate

end Erdos128Transfer.Graph
