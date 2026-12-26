import EmporerAllDimensions.Spine.SlotIndex

/-!
For a free Hermitian family, store Re(z) + Im(z) at g. The coordinate
at the inverse index then stores Re(z) - Im(z). This resolves the
reality constraint without a half-lattice or a choice of orientation.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.RealSlots

open AttackOnStokes.Bridges.D2_TORUS
open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open PeriodicSplit SlotIndex Filter
open scoped BigOperators Topology ComplexConjugate

def readReal (z : ℂ) : ℝ := z.re + z.im

def joinReal (x y : ℝ) : ℂ := ⟨(x + y)/2, (x - y)/2⟩

theorem read_join (x y : ℝ) : readReal (joinReal x y) = x := by
  change (x + y) / 2 + (x - y) / 2 = x
  ring

theorem join_read (z : ℂ) : joinReal (readReal z) (readReal (star z)) = z := by
  apply Complex.ext <;> simp [joinReal, readReal, Complex.star_def] <;> ring

theorem join_swap (x y : ℝ) : joinReal y x = star (joinReal x y) := by
  apply Complex.ext <;> simp [joinReal, Complex.star_def] <;> ring

theorem read_bound (z : ℂ) : ‖readReal z‖ ≤ 2 * ‖z‖ := by
  rw [readReal, Real.norm_eq_abs, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))

theorem join_bound (x y : ℝ) : ‖joinReal x y‖ ≤ ‖x‖ + ‖y‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(x+y)/2| + |(x-y)/2| ≤ _
  rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h : |x-y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  linarith [abs_add_le x y]

def rapidMass (m : ℕ) (u : ℕ → ℝ) : ℝ := ∑' n, rapidWeight m n * ‖u n‖

theorem norm_rapidLevel (u : rapidSpace) (m : ℕ) :
    ‖rapidLevel u m‖ = rapidMass m u.val := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  unfold rapidMass
  apply tsum_congr
  intro n
  change ‖rapidWeight m n • u.val n‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold rapidWeight; positivity)]

theorem tendsto_rapid {ι : Type*} (l : Filter ι) (f : ι → rapidSpace) (b : rapidSpace) :
    letI : TopologicalSpace rapidSpace := rapidTopology
    Tendsto f l (𝓝 b) ↔ ∀ m, Tendsto (fun x => rapidMass m (f x - b).val) l (𝓝 0) := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  change Tendsto f l (𝓝 b) ↔ ∀ m, Tendsto (fun x => rapidMass m (f x - b).val) l (𝓝 0)
  have hi : Topology.IsInducing rapidLevel := ⟨rfl⟩
  have he (v w : rapidSpace) (m : ℕ) : rapidLevel (v - w) m = rapidLevel v m - rapidLevel w m := by
    ext n
    change rapidWeight m n • (v.val n - w.val n) =
      rapidWeight m n • v.val n - rapidWeight m n • w.val n
    rw [smul_sub]
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  apply forall_congr'
  intro m
  change Tendsto (fun x => rapidLevel (f x) m) l (𝓝 (rapidLevel b m)) ↔ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← he, norm_rapidLevel]

theorem subseries {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (e : α → β) (he : Function.Injective e)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (hle : ∀ i, f i ≤ g (e i))
    (hs : Summable g) :
    Summable f ∧ (∑' i, f i) ≤ ∑' j, g j := by
  have ht := Summable.of_nonneg_of_le hf hle (hs.comp_injective he)
  exact ⟨ht, Summable.tsum_le_tsum_of_inj e he (fun j _ => hg j) hle ht hs⟩

variable {d : ℕ} [NeZero d] (P : Primes d) (hd : 2 ≤ d)

def pack (b : freeSpace P) (n : ℕ) : ℝ :=
  let p := ((numbering P hd).symm n).val
  readReal (b.val p.1 p.2)

theorem pack_at (b : freeSpace P) (s : Slot P) :
    pack P hd b (numbering P hd s) = readReal (b.val s.val.1 s.val.2) := by
  simp only [pack, Equiv.symm_apply_apply]

private theorem weight_pos (m : ℕ) (k : Lattice d) : 0 ≤ Primes.weight m k := by
  unfold Primes.weight
  positivity

theorem pack_bounds (b : freeSpace P) (m : ℕ) :
    Summable (fun n => rapidWeight m n * ‖pack P hd b n‖) ∧
    rapidMass m (pack P hd b) ≤
      (cost d m * 2) * ∑ i, P.primeMoment (2 ^ d * m) i b.val := by
  let q := 2 ^ d * m
  let G := fun p : P.Index × Fin d => Primes.weight q (P.valuation p.1) * ‖b.val p.1 p.2‖
  have hn (p) : 0 ≤ G p := mul_nonneg (weight_pos _ _) (norm_nonneg _)
  have ht : HasSum (fun g => ∑ i, G (g,i)) (∑ i, P.primeMoment q i b.val) :=
    hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      (((mem_free_iff P b.val).mp b.property).1 q i).hasSum)
  have hs : Summable G := by
    refine (summable_prod_of_nonneg (f := G) hn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
    simpa only [tsum_fintype] using ht.summable
  have he : ∑' p, G p = ∑ i, P.primeMoment q i b.val := by
    rw [hs.tsum_prod]
    simpa only [tsum_fintype] using ht.tsum_eq
  let e : ℕ → P.Index × Fin d := fun n => ((numbering P hd).symm n).val
  have hi : Function.Injective e := fun _ _ h =>
    (numbering P hd).symm.injective (Subtype.ext h)
  have hc : 0 ≤ cost d m * 2 := by unfold cost; positivity
  have hle (n) : rapidWeight m n * ‖pack P hd b n‖ ≤ cost d m * 2 * G (e n) := by
    let s := (numbering P hd).symm n
    have hw : rapidWeight m n ≤ cost d m * Primes.weight q (P.valuation s.val.1) := by
      simpa only [Equiv.apply_symm_apply] using rapid_bound P hd m ((numbering P hd).symm n)
    exact (mul_le_mul hw (read_bound (b.val s.val.1 s.val.2)) (norm_nonneg _)
      (mul_nonneg (by unfold cost; positivity) (weight_pos _ _))).trans_eq
      (mul_mul_mul_comm _ _ _ _)
  obtain ⟨h1,h2⟩ := subseries (f := fun n => rapidWeight m n * ‖pack P hd b n‖)
    (g := fun p => cost d m * 2 * G p) e hi (fun _ => by unfold rapidWeight; positivity)
    (fun p => mul_nonneg hc (hn p)) hle (hs.mul_left _)
  rw [tsum_mul_left, he] at h2
  exact ⟨h1,h2⟩

open Classical in
/-- Zero extension from the free coordinates to the whole prime group. -/
def fill (b : rapidSpace) (g : P.Index) (i : Fin d) : ℝ :=
  if h : allowed P g i then b.val (numbering P hd ⟨(g,i),h⟩) else 0

theorem fill_at (b : rapidSpace) (s : Slot P) :
    fill P hd b s.val.1 s.val.2 = b.val (numbering P hd s) := by
  unfold fill
  rw [dif_pos s.property]

theorem fill_zero (b : rapidSpace) (g : P.Index) (i : Fin d) (h : ¬ allowed P g i) :
    fill P hd b g i = 0 := by
  unfold fill
  rw [dif_neg h]

private theorem fill_bounds (b : rapidSpace) (m : ℕ) (i : Fin d) :
    Summable (fun g => Primes.weight m (P.valuation g) * ‖fill P hd b g i‖) ∧
    (∑' g, Primes.weight m (P.valuation g) * ‖fill P hd b g i‖) ≤
      (1 + (d : ℝ)) ^ m * rapidMass m b.val := by
  let S : Set P.Index := {g | allowed P g i}
  let toSlot : S → Slot P := fun g => ⟨(g.val,i),g.property⟩
  let f := fun g : P.Index => Primes.weight m (P.valuation g) * ‖fill P hd b g i‖
  let M := (1 + (d : ℝ)) ^ m
  have hm : 0 ≤ M := by unfold M; positivity
  have hs : Function.support f ⊆ S := by
    intro g hg
    by_contra h
    exact hg (by simp only [f, fill_zero P hd b g i h, norm_zero, mul_zero])
  have hi : Function.Injective toSlot := by
    intro v w h
    exact Subtype.ext (congrArg (fun s : Slot P => s.val.1) h)
  have he (g : S) : f g.val ≤ M * (rapidWeight m (numbering P hd (toSlot g)) *
      ‖b.val (numbering P hd (toSlot g))‖) := by
    have hu : fill P hd b g.val i = b.val (numbering P hd (toSlot g)) :=
      fill_at P hd b (toSlot g)
    unfold f
    rw [hu, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lattice_bound P hd m (toSlot g)) (norm_nonneg _)
  have hb : Summable (fun n => rapidWeight m n * ‖b.val n‖) := b.property m
  obtain ⟨hf,hle⟩ := subseries (f := fun g : S => f g.val)
    (g := fun n => M * (rapidWeight m n * ‖b.val n‖)) (numbering P hd ∘ toSlot)
    ((numbering P hd).injective.comp hi)
    (fun _ => mul_nonneg (weight_pos _ _) (norm_nonneg _))
    (fun n => mul_nonneg hm (by unfold rapidWeight; positivity)) he (hb.mul_left M)
  have hh := (hasSum_subtype_iff_of_support_subset hs).mp hf.hasSum
  rw [tsum_mul_left] at hle
  exact ⟨hh.summable, hh.tsum_eq.le.trans hle⟩

def unpack (b : rapidSpace) : P.Arithmetic :=
  fun g i => joinReal (fill P hd b g i) (fill P hd b (g⁻¹) i)

private theorem unpack_bounds (b : rapidSpace) (m : ℕ) (i : Fin d) :
    Summable (fun g => Primes.weight m (P.valuation g) * ‖unpack P hd b g i‖) ∧
    P.primeMoment m i (unpack P hd b) ≤ 2 * ((1 + (d : ℝ)) ^ m * rapidMass m b.val) := by
  let f := fun g : P.Index => Primes.weight m (P.valuation g) * ‖fill P hd b g i‖
  have hs : Summable f := (fill_bounds P hd b m i).1
  let e : P.Index ≃ P.Index := Equiv.inv P.Index
  have hsum : HasSum (fun g => f g + f (g⁻¹)) ((∑' g, f g) + ∑' g, f g) :=
    hs.hasSum.add (e.hasSum_iff.mpr hs.hasSum)
  have hb (g : P.Index) :
      Primes.weight m (P.valuation g) * ‖unpack P hd b g i‖ ≤ f g + f (g⁻¹) := by
    have hw : Primes.weight m (P.valuation (g⁻¹)) = Primes.weight m (P.valuation g) := by
      simp only [P.valuation_inv, Primes.weight, Pi.neg_apply, Int.cast_neg, abs_neg]
    unfold f
    rw [hw, ← mul_add]
    exact mul_le_mul_of_nonneg_left (join_bound _ _) (weight_pos _ _)
  have hu := Summable.of_nonneg_of_le
    (fun g => mul_nonneg (weight_pos m (P.valuation g)) (norm_nonneg (unpack P hd b g i)))
    hb hsum.summable
  refine ⟨hu, (hu.tsum_le_tsum hb hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq, two_mul]
  exact add_le_add (fill_bounds P hd b m i).2 (fill_bounds P hd b m i).2

theorem unpack_mem (b : rapidSpace) : unpack P hd b ∈ freeSpace P := by
  apply (mem_free_iff P _).mpr
  refine ⟨fun m i => (unpack_bounds P hd b m i).1, ?_, ?_, ?_⟩
  · intro i
    have h := fill_zero P hd b 1 i (by simp [allowed])
    simp [unpack, h, joinReal, Complex.ext_iff]
  · intro g i
    simp only [unpack, inv_inv, join_swap (fill P hd b g i) (fill P hd b (g⁻¹) i)]
  · intro g
    let i := pivot (P.valuation g)
    have h := fill_zero P hd b g i (by simp [allowed, i])
    have h' := fill_zero P hd b g⁻¹ i (by simp [allowed, i])
    change joinReal (fill P hd b g i) (fill P hd b (g⁻¹) i) = 0
    rw [h, h']
    apply Complex.ext <;> simp [joinReal]

def forward (b : freeSpace P) : rapidSpace := ⟨pack P hd b, fun m => (pack_bounds P hd b m).1⟩

def inverse (b : rapidSpace) : freeSpace P := ⟨unpack P hd b, unpack_mem P hd b⟩

private theorem recover (b : freeSpace P) (g : P.Index) (i : Fin d) :
    fill P hd (forward P hd b) g i = readReal (b.val g i) := by
  by_cases h : allowed P g i
  · let s : Slot P := ⟨(g,i),h⟩
    exact (fill_at P hd (forward P hd b) s).trans (pack_at P hd b s)
  rw [fill_zero P hd _ g i h]
  have hb := (mem_free_iff P b.val).mp b.property
  have hz : b.val g i = 0 := by
    by_cases hg : g = 1
    · subst g
      exact hb.2.1 i
    have hi : i = pivot (P.valuation g) := Classical.byContradiction fun he => h ⟨hg,he⟩
    rw [hi]
    exact hb.2.2.2 g
  simp [hz, readReal]

def linear : freeSpace P ≃ₗ[ℝ] rapidSpace where
  toFun := forward P hd
  invFun := inverse P hd
  left_inv b := by
    apply Subtype.ext
    funext g i
    change joinReal (fill P hd (forward P hd b) g i) (fill P hd (forward P hd b) (g⁻¹) i) =
      b.val g i
    rw [recover, recover, ((mem_free_iff P b.val).mp b.property).2.2.1, join_read]
  right_inv b := by
    apply Subtype.ext
    funext n
    obtain ⟨s,rfl⟩ := (numbering P hd).surjective n
    change pack P hd (inverse P hd b) (numbering P hd s) = _
    rw [pack_at]
    change readReal (joinReal (fill P hd b s.val.1 s.val.2)
      (fill P hd b s.val.1⁻¹ s.val.2)) = _
    exact (read_join _ _).trans (fill_at P hd b s)
  map_add' b c := by
    apply Subtype.ext
    funext n
    let p := ((numbering P hd).symm n).val
    change readReal (b.val p.1 p.2 + c.val p.1 p.2) =
      readReal (b.val p.1 p.2) + readReal (c.val p.1 p.2)
    simp only [readReal, Complex.add_re, Complex.add_im]
    ring
  map_smul' t b := by
    apply Subtype.ext
    funext n
    let p := ((numbering P hd).symm n).val
    change readReal (t • b.val p.1 p.2) = t * readReal (b.val p.1 p.2)
    simp [readReal, Complex.real_smul, mul_add]

theorem continuous_forward :
    Continuous[freeTopology P, rapidTopology] (linear P hd) := by
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  letI : TopologicalSpace rapidSpace := rapidTopology
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (tendsto_rapid (𝓝 b) (linear P hd) (linear P hd b)).mpr
  intro m
  have hh := (PeriodicSplit.tendsto_iff_moments P (𝓝 b) id b).mp tendsto_id (2 ^ d * m)
  have ht : Tendsto (fun x => ∑ j, P.primeMoment (2 ^ d * m) j (x - b).val) (𝓝 b) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, id_eq] using
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun j _ => hh j)
  have hc := ht.const_mul (cost d m * 2)
  rw [mul_zero] at hc
  refine squeeze_zero ?_ ?_ hc
  · intro x
    exact (norm_nonneg _).trans_eq (norm_rapidLevel (linear P hd x - linear P hd b) m)
  · intro x
    rw [← map_sub]
    exact (pack_bounds P hd (x-b) m).2

theorem continuous_inverse :
    Continuous[rapidTopology, freeTopology P] (linear P hd).symm := by
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  letI : TopologicalSpace rapidSpace := rapidTopology
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (PeriodicSplit.tendsto_iff_moments P (𝓝 b) (linear P hd).symm
    ((linear P hd).symm b)).mpr
  intro m i
  have ht := (tendsto_rapid (𝓝 b) id b).mp tendsto_id m
  have hc := (ht.const_mul ((1 + (d : ℝ)) ^ m)).const_mul 2
  simp only [mul_zero, id_eq] at hc
  refine squeeze_zero ?_ ?_ hc
  · intro x
    exact (norm_nonneg _).trans_eq
      (norm_freeLevel P ((linear P hd).symm x - (linear P hd).symm b) m i)
  · intro x
    rw [← map_sub]
    exact (unpack_bounds P hd (x-b) m i).2

def freeRapidEquiv (hd : 2 ≤ d) :
    letI : TopologicalSpace (freeSpace P) := freeTopology P
    letI : TopologicalSpace rapidSpace := rapidTopology
    freeSpace P ≃L[ℝ] rapidSpace := by
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  letI : TopologicalSpace rapidSpace := rapidTopology
  exact { linear P hd with
    continuous_toFun := continuous_forward P hd
    continuous_invFun := continuous_inverse P hd }

/-- The periodic sequence identification with its original weighted topology. -/
def primeRapidEquiv (hd : 2 ≤ d) :
    letI : TopologicalSpace (constrainedSpace P) := primeTopology P
    letI : TopologicalSpace rapidSpace := rapidTopology
    constrainedSpace P ≃L[ℝ] rapidSpace := by
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  letI : TopologicalSpace rapidSpace := rapidTopology
  exact (frechetSplit P).trans (freeRapidEquiv P hd)

end EmporerAllDimensions.RealSlots
end
