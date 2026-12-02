import ModifiedNSE.FourierRapid
import ModifiedNSE.ForwardTimeSeries

/-! Closure of rapidly decaying temporal Fourier jets under differentiated transport. -/
set_option autoImplicit false

namespace ModifiedNSE.FourierTimeJets
noncomputable section

open Set FourierRapid
open scoped BigOperators

variable {d : ℕ}

def SmoothTo : ℕ → (ℝ → Coeff d) → Prop
  | 0, x => RapidOn x ∧ ∀ k i, ContinuousOn (fun t => x t k i) (Ici 0)
  | n + 1, x => RapidOn x ∧ ∃ y : ℝ → Coeff d, SmoothTo n y ∧
      ∀ k i t, 0 ≤ t → HasDerivWithinAt (fun s => x s k i) (y t k i) (Ici 0) t

theorem smoothTo_rapid {n : ℕ} {x : ℝ → Coeff d} (h : SmoothTo n x) : RapidOn x := by
  cases n <;> exact h.1

theorem smoothTo_cont {n : ℕ} {x : ℝ → Coeff d} (h : SmoothTo n x) :
    ∀ k i, ContinuousOn (fun t => x t k i) (Ici 0) := by
  cases n with
  | zero => exact h.2
  | succ n =>
      obtain ⟨_,y,_,hy⟩ := h
      exact fun k i t ht => (hy k i t ht).continuousWithinAt

theorem smoothTo_down (n : ℕ) {x : ℝ → Coeff d} (h : SmoothTo (n+1) x) :
    SmoothTo n x := by
  induction n generalizing x with
  | zero => exact ⟨smoothTo_rapid h, smoothTo_cont h⟩
  | succ n ih =>
      obtain ⟨hx,y,hy,hd⟩ := h
      exact ⟨hx,y,ih hy,hd⟩

theorem smoothTo_map (L : Coeff d → Coeff d)
    (Lrapid : ∀ x : ℝ → Coeff d, RapidOn x → RapidOn (fun t => L (x t)))
    (Lcont : ∀ x : ℝ → Coeff d, (∀ k i, ContinuousOn (fun t => x t k i) (Ici 0)) →
      ∀ k i, ContinuousOn (fun t => L (x t) k i) (Ici 0))
    (Lder : ∀ x y : ℝ → Coeff d,
      (∀ k i t, 0 ≤ t → HasDerivWithinAt (fun s => x s k i) (y t k i) (Ici 0) t) →
      ∀ k i t, 0 ≤ t → HasDerivWithinAt (fun s => L (x s) k i) (L (y t) k i) (Ici 0) t)
    (n : ℕ) {x : ℝ → Coeff d} (hx : SmoothTo n x) : SmoothTo n (fun t => L (x t)) := by
  induction n generalizing x with
  | zero => exact ⟨Lrapid x hx.1, Lcont x hx.2⟩
  | succ n ih =>
      obtain ⟨h,y,hy,hd⟩ := hx
      exact ⟨Lrapid x h,fun t => L (y t),ih hy,Lder x y hd⟩

private theorem rapid_add {x y : ℝ → Coeff d} (hx : RapidOn x) (hy : RapidOn y) :
    RapidOn (x+y) := by
  intro m
  obtain ⟨A,hA,hxA⟩ := hx m
  obtain ⟨B,hB,hyB⟩ := hy m
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro t ht k i
  change _ * ‖x t k i + y t k i‖ ≤ _
  calc
    _ ≤ LatticeMoments.wienerWeight m k * (‖x t k i‖ + ‖y t k i‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (LatticeMoments.weight_nonneg m k)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hxA t ht k i) (hyB t ht k i)

theorem smoothTo_add (n : ℕ) {x y : ℝ → Coeff d} (hx : SmoothTo n x) (hy : SmoothTo n y) :
    SmoothTo n (x+y) := by
  induction n generalizing x y with
  | zero => exact ⟨rapid_add hx.1 hy.1,fun k i => (hx.2 k i).add (hy.2 k i)⟩
  | succ n ih =>
      obtain ⟨hr,x',hx',hdx⟩ := hx
      obtain ⟨hs,y',hy',hdy⟩ := hy
      exact ⟨rapid_add hr hs,x'+y',ih hx' hy',fun k i t ht => (hdx k i t ht).add (hdy k i t ht)⟩

theorem smoothTo_neg (n : ℕ) {x : ℝ → Coeff d} (hx : SmoothTo n x) : SmoothTo n (-x) := by
  apply smoothTo_map (fun v : Coeff d => -v) _ _ _ n hx
  · intro z hz m
    obtain ⟨A,hA,hzA⟩ := hz m
    exact ⟨A,hA,fun t ht k i => by simpa only [Pi.neg_apply, norm_neg] using hzA t ht k i⟩
  · exact fun z hc k i => (hc k i).neg
  · exact fun z w hd k i t ht => (hd k i t ht).neg

private theorem term_cont (x y : ℝ → Coeff d)
    (hx : ∀ k i, ContinuousOn (fun t => x t k i) (Ici 0))
    (hy : ∀ k i, ContinuousOn (fun t => y t k i) (Ici 0))
    (k : Mode d) (i : Fin d) (p : Mode d) :
    ContinuousOn (fun t => bilinearTerm (x t) (y t) k i p) (Ici 0) := by
  exact (((continuousOn_finsetSum Finset.univ (fun j _ => (hx p j).mul continuousOn_const)).mul
    continuousOn_const).mul continuousOn_const).mul (hy (k-p) i)

private theorem term_der {x y x' y' : ℝ → Coeff d} {t : ℝ}
    (hx : ∀ k i, HasDerivWithinAt (fun s => x s k i) (x' t k i) (Ici 0) t)
    (hy : ∀ k i, HasDerivWithinAt (fun s => y s k i) (y' t k i) (Ici 0) t)
    (k : Mode d) (i : Fin d) (p : Mode d) :
    HasDerivWithinAt (fun s => bilinearTerm (x s) (y s) k i p)
      (bilinearTerm (x' t) (y t) k i p + bilinearTerm (x t) (y' t) k i p) (Ici 0) t := by
  have hdot : HasDerivWithinAt
      (fun s => ∑ j : Fin d, x s p j * ((k j - p j : ℤ) : ℂ))
      (∑ j : Fin d, x' t p j * ((k j - p j : ℤ) : ℂ)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (fun j _ => (hx p j).mul_const (((k j - p j : ℤ) : ℂ)))
  exact ((hdot.mul_const ((2 * Real.pi : ℝ) : ℂ)).mul_const Complex.I).mul (hy (k-p) i)

private theorem term_majorant_zero {x y : ℝ → Coeff d} (hx : RapidOn x) (hy : RapidOn y) :
    ∃ D : Mode d → ℝ, Summable D ∧ ∀ t : ℝ, 0 ≤ t → ∀ k i p,
      ‖bilinearTerm (x t) (y t) k i p‖ ≤ D p := by
  obtain ⟨D,hD,_,hb⟩ := term_majorant hx hy 0
  refine ⟨D, hD, ?_⟩
  intro t ht k i p
  simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using (hb t ht k i p)

private theorem bilinear_cont {x y : ℝ → Coeff d}
    (hxr : RapidOn x) (hyr : RapidOn y)
    (hx : ∀ k i, ContinuousOn (fun t => x t k i) (Ici 0))
    (hy : ∀ k i, ContinuousOn (fun t => y t k i) (Ici 0))
    (k : Mode d) (i : Fin d) :
    ContinuousOn (fun t => bilinearTransport (x t) (y t) k i) (Ici 0) := by
  obtain ⟨D,hD,hb⟩ := term_majorant_zero hxr hyr
  exact continuousOn_tsum (fun p => term_cont x y hx hy k i p) hD
    (fun p t ht => hb t ht k i p)

private theorem bilinear_der {x y x' y' : ℝ → Coeff d}
    (hx : RapidOn x) (hy : RapidOn y) (hx' : RapidOn x') (hy' : RapidOn y')
    (hdx : ∀ k i t, 0 ≤ t → HasDerivWithinAt (fun s => x s k i) (x' t k i) (Ici 0) t)
    (hdy : ∀ k i t, 0 ≤ t → HasDerivWithinAt (fun s => y s k i) (y' t k i) (Ici 0) t)
    (k : Mode d) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => bilinearTransport (x s) (y s) k i)
      (bilinearTransport (x' t) (y t) k i + bilinearTransport (x t) (y' t) k i) (Ici 0) t := by
  obtain ⟨A,hA,ha⟩ := term_majorant_zero hx' hy
  obtain ⟨B,hB,hb⟩ := term_majorant_zero hx hy'
  obtain ⟨C,hC,hc⟩ := term_majorant_zero hx hy
  let U := fun p s => bilinearTerm (x s) (y s) k i p
  let V := fun p s => bilinearTerm (x' s) (y s) k i p
  let W := fun p s => bilinearTerm (x s) (y' s) k i p
  have hsum (s : ℝ) (hs : 0 ≤ s) : Summable (fun p => U p s) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hc s hs k i p) hC).of_norm
  have hv : Summable (fun p => V p t) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ha t ht k i p) hA).of_norm
  have hw : Summable (fun p => W p t) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hb t ht k i p) hB).of_norm
  have h := ForwardTimeSeries.hasDerivWithinAt_tsum (f := U)
    (f' := fun p s => V p s + W p s)
    (fun p s hs => term_der (fun l j => hdx l j s hs) (fun l j => hdy l j s hs) k i p)
    (fun p => A p + B p) (hA.add hB)
    (fun p s hs => (norm_add_le _ _).trans (add_le_add (ha s hs k i p) (hb s hs k i p)))
    hsum t ht
  rw [hv.tsum_add hw] at h
  exact h

/-- Differentiating a Fourier transport costs one spatial order, which is available
at every level of a rapid curve. -/
theorem smoothTo_bilinear (n : ℕ) {x y : ℝ → Coeff d} (hx : SmoothTo n x) (hy : SmoothTo n y) :
    SmoothTo n (fun t => bilinearTransport (x t) (y t)) := by
  induction n generalizing x y with
  | zero =>
      exact ⟨rapid_bilinear hx.1 hy.1,bilinear_cont hx.1 hy.1 hx.2 hy.2⟩
  | succ n ih =>
      have hx₀ := smoothTo_down n hx
      have hy₀ := smoothTo_down n hy
      obtain ⟨hxr,x',hx',hdx⟩ := hx
      obtain ⟨hyr,y',hy',hdy⟩ := hy
      refine ⟨rapid_bilinear hxr hyr,_,smoothTo_add n (ih hx' hy₀) (ih hx₀ hy'),?_⟩
      exact bilinear_der hxr hyr (smoothTo_rapid hx') (smoothTo_rapid hy') hdx hdy

theorem smoothTo_leray (n : ℕ) {x : ℝ → Coeff d} (hx : SmoothTo n x) :
    SmoothTo n (fun t k => lerayMode k (x t k)) := by
  classical
  apply smoothTo_map (fun z : Coeff d => fun k => lerayMode k (z k)) _ _ _ n hx
  · intro z hz m
    obtain ⟨A,hA,h⟩ := hz m
    refine ⟨A + (d:ℝ)*A,by positivity,?_⟩
    intro t ht k i
    calc
      _ ≤ LatticeMoments.wienerWeight m k * (‖z t k i‖ + ∑ j, ‖z t k j‖) :=
        mul_le_mul_of_nonneg_left (Wiener.leray_component_le k (z t k) i) (LatticeMoments.weight_nonneg m k)
      _ ≤ _ := by
        rw [mul_add, Finset.mul_sum]
        apply add_le_add (h t ht k i)
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h t ht k j))
  · intro z hc k i
    unfold lerayMode
    by_cases hk : k = 0
    · simp only [if_pos hk]
      exact continuousOn_const
    · simp only [if_neg hk]
      exact (hc k i).sub ((continuousOn_const.mul (continuousOn_finsetSum Finset.univ
        (fun j _ => continuousOn_const.mul (hc k j)))).div_const _)
  · intro z w hd k i t ht
    unfold lerayMode
    by_cases hk : k = 0
    · simp only [if_pos hk, Pi.zero_apply]
      exact hasDerivWithinAt_const t _ (0:ℂ)
    · simp only [if_neg hk]
      exact (hd k i t ht).sub (((HasDerivWithinAt.fun_sum
        (fun j (_ : j ∈ Finset.univ) => (hd k j t ht).const_mul (k j : ℂ))).const_mul
          (k i : ℂ)).div_const (latticeSq k : ℂ))

end
end ModifiedNSE.FourierTimeJets
