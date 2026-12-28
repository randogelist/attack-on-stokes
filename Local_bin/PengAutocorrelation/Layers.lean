import Chains
import Walk

/-!
# Weighted rearrangement on the integers

We list the nonzero entries in decreasing order, placing the new values at
0, 1, -1, 2, -2, ... . Finite summation by parts transfers the bound on
each pair of initial segments to the weighted autocorrelation.
-/

noncomputable section

namespace Peng
open Finset Function

def centerSite (i : ℕ) : ℤ :=
  if i % 2 = 0 then -((i : ℤ) / 2) else ((i : ℤ) + 1) / 2

def centerRank (x : ℤ) : ℕ :=
  if x ≤ 0 then (-2*x).toNat else (2*x-1).toNat

@[simp] theorem centerRank_site (i : ℕ) : centerRank (centerSite i) = i := by
  unfold centerRank centerSite
  split_ifs <;> omega

@[simp] theorem centerSite_rank (x : ℤ) : centerSite (centerRank x) = x := by
  unfold centerSite centerRank
  split_ifs <;> omega

theorem center_inj : Injective centerSite :=
  LeftInverse.injective centerRank_site

namespace Layers

def sites (f : ℕ → ℤ) (m : ℕ) := (range m).image f

theorem sites_card {f : ℕ → ℤ} {m : ℕ} (hf : Set.InjOn f (Set.Iio m)) :
    (sites f m).card = m := by
  unfold sites
  rw [card_image_of_injOn, card_range]
  rwa [coe_range]

theorem center_sites (m : ℕ) (hm : 0 < m) :
    sites centerSite m = Icc (-(((m-1)/2 : ℕ) : ℤ)) ((m/2 : ℕ) : ℤ) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold centerSite
    split <;> omega
  · rw [sites_card (Set.injOn_of_injective center_inj), Int.card_Icc]
    omega

theorem asc_sites (m : ℕ) : sites (centeredAsc m) m = sites centerSite m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sites]
  rw [center_sites m hm]
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold centeredAsc
    omega
  · rw [sites_card ((centeredAsc_strictMono m).strictMonoOn _).injOn, Int.card_Icc]
    omega

theorem desc_sites (m : ℕ) : sites (centeredDesc m) m = sites centerSite m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sites]
  rw [center_sites m hm]
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold centeredDesc
    omega
  · rw [sites_card ((centeredDesc_strictAnti m).strictAntiOn _).injOn, Int.card_Icc]
    omega

theorem increasing {s : Finset ℤ} {m : ℕ} (h : s.card = m) :
    ∃ f : ℕ → ℤ, StrictMonoOn f (Set.Iio m) ∧ sites f m = s := by
  let f := fun i => if hi : i < m then s.orderEmbOfFin h ⟨i, hi⟩ else 0
  have hf : StrictMonoOn f (Set.Iio m) := by
    intro i hi j hj hij
    change i < m at hi
    change j < m at hj
    rw [show f i = _ from dif_pos hi, show f j = _ from dif_pos hj]
    exact (s.orderEmbOfFin h).strictMono (show (⟨i,hi⟩ : Fin m) < ⟨j,hj⟩ from hij)
  refine ⟨f, hf, eq_of_subset_of_card_le ?_ (by rw [sites_card hf.injOn, h])⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  unfold f
  rw [dif_pos (mem_range.mp hi)]
  exact orderEmbOfFin_mem _ _ _

theorem decreasing {s : Finset ℤ} {m : ℕ} (h : s.card = m) :
    ∃ f : ℕ → ℤ, StrictAntiOn f (Set.Iio m) ∧ sites f m = s := by
  obtain ⟨g, hg, he⟩ := increasing h
  let f := fun i => g (m - 1 - i)
  have hf : StrictAntiOn f (Set.Iio m) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    exact hg (show m-1-j < m by omega) (show m-1-i < m by omega) (by omega)
  refine ⟨f, hf, eq_of_subset_of_card_le ?_ (by rw [sites_card hf.injOn, h])⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  rw [← he]
  exact mem_image.mpr ⟨m-1-i, mem_range.mpr (by rw [mem_range] at hi; omega), rfl⟩

def kernelAt (S : Finset ℤ) (x y : ℤ) : ℝ := if x-y ∈ S then 1 else 0

theorem count_image {f g : ℕ → ℤ} {m n : ℕ}
    (hf : Set.InjOn f (Set.Iio m)) (hg : Set.InjOn g (Set.Iio n)) (S : Finset ℤ) :
    (∑ x ∈ sites f m, ∑ y ∈ sites g n, kernelAt S x y) =
      ((differencePairs m n f g S).card : ℝ) := by
  unfold sites differencePairs
  rw [sum_image (by rwa [coe_range] : Set.InjOn f ↑(range m)), ← sum_boole, sum_product]
  exact sum_congr rfl fun i _ =>
    sum_image (by rwa [coe_range] : Set.InjOn g ↑(range n))

theorem prefix_bound {f : ℕ → ℤ} {m n k : ℕ} {S : Finset ℤ}
    (hm : Set.InjOn f (Set.Iio m)) (hn : Set.InjOn f (Set.Iio n))
    (hS : S.card = 2*k+1) :
    (∑ i ∈ range m, ∑ j ∈ range n, kernelAt S (f i) (f j)) ≤
      ∑ i ∈ range m, ∑ j ∈ range n,
        kernelAt (Icc (-(k : ℤ)) k) (centerSite i) (centerSite j) := by
  obtain ⟨A,hA,hA'⟩ := increasing (sites_card hm)
  obtain ⟨B,hB,hB'⟩ := decreasing (sites_card hn)
  have H := Nat.cast_le (α := ℝ) |>.mpr (differencePairs_rearrangement hA hB hS)
  rw [← count_image hA.injOn hB.injOn, ← count_image
    ((centeredAsc_strictMono m).strictMonoOn _).injOn
    ((centeredDesc_strictAnti n).strictAntiOn _).injOn,
    hA', hB', asc_sites, desc_sites] at H
  unfold sites at H
  simp only [sum_image (by rwa [coe_range] : Set.InjOn f ↑(range m)),
    sum_image (by rwa [coe_range] : Set.InjOn f ↑(range n)),
    sum_image (Set.injOn_of_injective center_inj)] at H
  exact H

theorem parts (u F : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, (u i-u N)*F i) =
      ∑ a ∈ range N, (u a-u (a+1)) * ∑ i ∈ range (a+1), F i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun a =>
      (u a - u (a+1)) * ∑ i ∈ range (a+1), F i), ← ih, sum_range_succ F]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    ring

theorem weight_mono {u : ℕ → ℝ} {N : ℕ} (hu : Antitone u) (he : u N = 0)
    (F G : ℕ → ℝ) (h : ∀ m ≤ N, ∑ i ∈ range m, F i ≤ ∑ i ∈ range m, G i) :
    ∑ i ∈ range N, u i * F i ≤ ∑ i ∈ range N, u i * G i := by
  have H := sum_le_sum (s := range N) fun i hi =>
    mul_le_mul_of_nonneg_left (h (i+1) (mem_range.mp hi))
      (sub_nonneg.mpr (hu (Nat.le_succ i)))
  rw [← parts, ← parts, he] at H
  simpa only [sub_zero] using H

theorem weight2 {u : ℕ → ℝ} {N : ℕ} (hu : Antitone u) (he : u N = 0)
    (F G : ℕ → ℕ → ℝ) (h : ∀ m ≤ N, ∀ n ≤ N, (∑ i ∈ range m, ∑ j ∈ range n, F i j) ≤
      ∑ i ∈ range m, ∑ j ∈ range n, G i j) :
    (∑ i ∈ range N, u i * ∑ j ∈ range N, u j * F i j) ≤
      ∑ i ∈ range N, u i * ∑ j ∈ range N, u j * G i j := by
  refine weight_mono hu he _ _ ?_
  intro m hm
  rw [sum_comm, sum_comm (s := range m)]
  simp only [← mul_sum]
  refine weight_mono hu he _ _ ?_
  intro n hn
  rw [sum_comm, sum_comm (s := range n)]
  exact h m hm n hn

variable {f : ℕ → ℤ} {Z : ℤ → ℝ} {N : ℕ}

theorem reindex (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (H : ℝ → ℝ) (hH : H 0 = 0) :
    (∑ᶠ i, H (Z i)) = ∑ j ∈ range N, H (Z (f j)) := by
  rw [finsum_eq_sum_of_support_subset _ (s := sites f N) ?_]
  · exact sum_image (by rwa [coe_range] : Set.InjOn f ↑(range N))
  · intro x hx
    apply hz
    intro he
    exact hx (by change H (Z x) = 0; rw [he, hH])

theorem evaluate (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (x : ℤ) :
    Z x = ∑ i ∈ range N, if f i = x then Z (f i) else 0 := by
  rw [← sum_image (f := fun z => if z = x then Z z else 0)
    (by rwa [coe_range] : Set.InjOn f ↑(range N)), sum_ite_eq']
  split
  · rfl
  · exact not_ne_iff.mp fun h => ‹x ∉ _› (hz h)

theorem shift_sum (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (S : Finset ℤ) (x : ℤ) :
    (∑ n ∈ S, Z (x+n)) = ∑ i ∈ range N, Z (f i) * kernelAt S (f i) x := by
  calc
    _ = ∑ n ∈ S, ∑ i ∈ range N, if f i - x = n then Z (f i) else 0 := by
      exact sum_congr rfl fun n _ => by simpa only [sub_eq_iff_eq_add'] using evaluate hf hz (x+n)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq]
      simp [kernelAt, mul_ite]

theorem autocorr_sum (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (S : Finset ℤ) :
    (∑ n ∈ S, autocorr Z n) = ∑ i ∈ range N,
      Z (f i) * ∑ j ∈ range N, Z (f j) * kernelAt S (f j) (f i) := by
  calc
    _ = ∑ n ∈ S, ∑ i ∈ range N, Z (f i) * Z (f i + n) := by
      refine sum_congr rfl fun n _ => ?_
      unfold autocorr
      rw [finsum_eq_sum_of_support_subset _ (s := sites f N) ?_]
      · exact sum_image (by rwa [coe_range] : Set.InjOn f ↑(range N))
      · exact (support_mul_subset_left Z (fun i => Z (i+n))).trans hz
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← mul_sum, shift_sum hf hz]

theorem weighted_rearrangement {V : ℤ → ℝ} {u : ℕ → ℝ}
    (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (hv : support V ⊆ ↑(sites centerSite N))
    (hu : Antitone u) (he : u N = 0)
    (hfz : ∀ i < N, Z (f i) = u i) (hcv : ∀ i < N, V (centerSite i) = u i)
    {k : ℕ} {S : Finset ℤ} (hS : S.card = 2*k+1) :
    (∑ n ∈ S, autocorr Z n) ≤ ∑ n ∈ Icc (-(k : ℤ)) k, autocorr V n := by
  have H := weight2 hu he (fun i j => kernelAt S (f j) (f i))
    (fun i j => kernelAt (Icc (-(k : ℤ)) k) (centerSite j) (centerSite i)) (by
      intro m hm n hn
      rw [sum_comm, sum_comm (s := range m)]
      exact prefix_bound (hf.mono (Set.Iio_subset_Iio hn)) (hf.mono (Set.Iio_subset_Iio hm)) hS)
  rw [autocorr_sum hf hz, autocorr_sum (Set.injOn_of_injective center_inj) hv]
  have changeU (g : ℕ → ℤ) (T : ℤ → ℝ) (h : ∀ i < N, T (g i) = u i) (R : Finset ℤ) :
      (∑ i ∈ range N, T (g i) * ∑ j ∈ range N, T (g j) * kernelAt R (g j) (g i)) =
      ∑ i ∈ range N, u i * ∑ j ∈ range N, u j * kernelAt R (g j) (g i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [h i (mem_range.mp hi)]
    exact congrArg (u i * ·) (sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)])
  rw [changeU f Z hfz, changeU centerSite V hcv]
  exact H

/-- Enumerate the finite support by nonincreasing value, breaking ties by a permutation. -/
theorem listing (hZ : HasFiniteSupport Z) (hz : ∀ i, 0 ≤ Z i) :
    ∃ (N : ℕ) (f : ℕ → ℤ) (u : ℕ → ℝ),
      Set.InjOn f (Set.Iio N) ∧ support Z ⊆ ↑(sites f N) ∧
      Antitone u ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, N ≤ i → u i = 0) ∧
      ∀ i < N, Z (f i) = u i := by
  let s := hZ.toFinset
  let N := s.card
  let A : Fin N ↪o ℤ := s.orderEmbOfFin rfl
  let b := fun i => -(Z (A i))
  let p := Tuple.sort b
  let f := fun i => if hi : i < N then A (p ⟨i,hi⟩) else 0
  let u := fun i => if i < N then Z (f i) else 0
  have hf : Set.InjOn f (Set.Iio N) := by
    intro i hi j hj he
    change i < N at hi
    change j < N at hj
    unfold f at he
    rw [dif_pos hi, dif_pos hj] at he
    exact congrArg Fin.val (p.injective (A.injective he))
  have hs : sites f N = s := by
    refine eq_of_subset_of_card_le ?_ (by rw [sites_card hf])
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    unfold f
    rw [dif_pos (mem_range.mp hi)]
    exact orderEmbOfFin_mem _ _ _
  have hu (i : ℕ) : 0 ≤ u i := by
    unfold u
    split
    · exact hz _
    · exact le_rfl
  refine ⟨N, f, u, hf, ?_, ?_, hu, fun i hi => if_neg (not_lt.mpr hi),
    fun i hi => (if_pos hi).symm⟩
  · rw [hs]
    exact fun _ hx => hZ.mem_toFinset.mpr hx
  · intro i j hij
    by_cases hj : j < N
    · have hi := hij.trans_lt hj
      unfold u f
      rw [if_pos hi, if_pos hj, dif_pos hi, dif_pos hj]
      exact neg_le_neg_iff.mp
        (Tuple.monotone_sort b (show (⟨i,hi⟩ : Fin N) ≤ ⟨j,hj⟩ from hij))
    · exact (if_neg hj : u j = 0).le.trans (hu _)

/-- Swapping one endpoint of an optimal interval with any larger shift
forces autocorrelations to decrease on the nonnegative half-line. -/
theorem antitone_of_optimal {V : ℤ → ℝ}
    (h : ∀ (k : ℕ) (S : Finset ℤ), S.card = 2*k+1 →
        (∑ n ∈ S, autocorr V n) ≤ ∑ n ∈ Icc (-(k : ℤ)) k, autocorr V n) :
    Antitone (fun i : ℕ => autocorr V i) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  let A := Icc (-(i : ℤ)) (i : ℤ)
  have hi : (i : ℤ) ∈ A := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hj : (j : ℤ) ∉ A.erase (i : ℤ) := by
    intro he
    have := (mem_Icc.mp (mem_of_mem_erase he)).2
    omega
  have hcard : (insert (j : ℤ) (A.erase (i : ℤ))).card = 2*i+1 := by
    rw [card_insert_of_notMem hj, card_erase_add_one hi, centered_interval_card]
  have H := h i _ hcard
  change _ ≤ ∑ n ∈ A, autocorr V n at H
  rw [sum_insert hj, ← add_sum_erase _ _ hi] at H
  exact le_of_add_le_add_right H

end Layers

open Layers in
/-- Simultaneous rearrangement for all odd shift sets. Equality of every
sum of a pointwise transform vanishing at zero records equimeasurability.
In particular the 3/2 mass and the zero shift are unchanged. -/
theorem exists_rearrangement {Z : ℤ → ℝ}
    (hZ : HasFiniteSupport Z) (hz : ∀ i, 0 ≤ Z i) :
    ∃ V : ℤ → ℝ, HasFiniteSupport V ∧ (∀ i, 0 ≤ V i) ∧ Antitone (V ∘ centerSite) ∧
      Antitone (fun i : ℕ => autocorr V i) ∧
      (∀ H : ℝ → ℝ, H 0 = 0 → (∑ᶠ i, H (Z i)) = ∑ᶠ i, H (V i)) ∧
      (∑ᶠ i, Z i * Real.sqrt (Z i)) = (∑ᶠ i, V i * Real.sqrt (V i)) ∧
      autocorr Z 0 = autocorr V 0 ∧
      ∀ (k : ℕ) (S : Finset ℤ), S.card = 2*k+1 →
        (∑ n ∈ S, autocorr Z n) ≤ ∑ n ∈ Icc (-(k : ℤ)) k, autocorr V n := by
  obtain ⟨N, f, u, hf, hs, hu, hu₀, he, hfz⟩ := listing hZ hz
  let V := fun x => u (centerRank x)
  have hc (i : ℕ) : V (centerSite i) = u i := by simp [V]
  have hv : support V ⊆ ↑(sites centerSite N) := by
    intro x hx
    have hr : centerRank x < N := lt_of_not_ge fun h => hx (he _ h)
    exact mem_image.mpr ⟨centerRank x, mem_range.mpr hr, centerSite_rank x⟩
  have hmass (H : ℝ → ℝ) (hH : H 0 = 0) :
      (∑ᶠ i, H (Z i)) = ∑ᶠ i, H (V i) := by
    rw [reindex hf hs H hH, reindex (Set.injOn_of_injective center_inj) hv H hH]
    exact sum_congr rfl fun i hi => by rw [hfz i (mem_range.mp hi), hc]
  refine ⟨V, (sites centerSite N).finite_toSet.subset hv, fun _ => hu₀ _, ?_, ?_, hmass,
    hmass (fun x => x * Real.sqrt x) (zero_mul _), ?_, ?_⟩
  · rw [show V ∘ centerSite = u from funext hc]
    exact hu
  · apply antitone_of_optimal
    intro k S hS
    exact weighted_rearrangement (Set.injOn_of_injective center_inj) hv hv hu
      (he _ le_rfl) (fun i _ => hc i) (fun i _ => hc i) hS
  · simpa only [autocorr, add_zero] using hmass (fun x => x*x) (zero_mul _)
  · intro k S hS
    exact weighted_rearrangement hf hs hv hu (he _ le_rfl) hfz (fun i _ => hc i) hS

end Peng
