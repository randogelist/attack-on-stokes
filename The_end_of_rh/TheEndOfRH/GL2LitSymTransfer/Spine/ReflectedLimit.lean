import TheEndOfRH.GL2LitSymTransfer.Spine.Deletion

/-!
Recover reflected deletion by taking a limit of finite Riesz identities.
Doubling the integer cutoff cancels the leading term separately for
each vector, without any relation between the two residues.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid Filter
open scoped NumberField Classical Topology

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K} {F G : CuspEigen K} {w : PrimePlace K}

/-- The reciprocal quartic acts on five integer cutoffs. -/
def RawDeletion (F G : CuspEigen K) (w : PrimePlace K) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (1/4), ∀ m : ℕ, 0 < m →
    let x := ‖eigenvalue F w‖^2
    let T := (q w : ℝ)^t
    riesz (smoothing K) (q w ^ 4 * m) (eulerSeries G) t =
      riesz (smoothing K) (q w ^ 4 * m) (eulerSeries F) t -
      x*T * riesz (smoothing K) (q w ^ 3 * m) (eulerSeries F) t +
      (2*x-2)*T^2 * riesz (smoothing K) (q w ^ 2 * m) (eulerSeries F) t -
      x*T^3 * riesz (smoothing K) (q w * m) (eulerSeries F) t +
      T^4 * riesz (smoothing K) m (eulerSeries F) t

def integerContrast (F : CuspEigen K) (t : ℝ) (Y : ℕ) : ℝ :=
  (2 : ℝ)^(1+t) * riesz (smoothing K) Y (eulerSeries F) t -
    riesz (smoothing K) (2*Y) (eulerSeries F) t

private theorem scale_atTop {a : ℕ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => a*m) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with m hm
  exact hm.trans (Nat.le_mul_of_pos_left m ha)

private theorem sqrt_cast_atTop :
    Tendsto (fun Y : ℕ => Real.sqrt (Y : ℝ)) atTop atTop := by
  have hn : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [hn.eventually_gt_atTop (b^2)] with m hm
  exact (Real.lt_sqrt_of_sq_lt hm).le

/-- All positive integer cutoffs may tend to infinity. -/
theorem RieszIdentity.integerContrast_limit (a : RieszIdentity D F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/4)) :
    Tendsto (integerContrast F t) atTop
      (𝓝 (((2 : ℝ)^(1+t)-1) * reflected D F a.regular t)) := by
  let V := reflected D F a.regular t
  let c := (2 : ℝ)^(1+t)
  let E (Y : ℕ) := riesz (smoothing K) Y (eulerSeries F) t -
    (a.residue * residueWeight (smoothing K) t * (Y : ℝ)^(1+t) + V)
  have he : Tendsto E atTop (𝓝 0) := by
    have hc : Tendsto (fun Y : ℕ => a.C / Real.sqrt (Y : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop sqrt_cast_atTop
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    filter_upwards [a.estimate, hc.eventually (gt_mem_nhds hε)] with Y hY hu
    rw [Real.dist_eq, sub_zero]
    exact (hY t ht).trans_lt hu
  have h2 := he.comp (scale_atTop (by decide : 0 < (2 : ℕ)))
  have hl : Tendsto (fun Y : ℕ => (c-1)*V + (c*E Y - E (2*Y))) atTop
      (𝓝 ((c-1)*V + (c*0 - 0))) :=
    (tendsto_const_nhds (x := (c-1)*V)).add ((he.const_mul c).sub h2)
  rw [mul_zero, sub_zero, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards with Y
  have hpow : (((2*Y : ℕ) : ℝ))^(1+t) = (2 : ℝ)^(1+t) * (Y : ℝ)^(1+t) := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg Y)]
  dsimp only [integerContrast, E, c]
  rw [hpow]
  ring

theorem RawDeletion.integerContrast_eq (h : RawDeletion F G w)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/4)) {m : ℕ} (hm : 0 < m) :
    let x := ‖eigenvalue F w‖^2
    let T := (q w : ℝ)^t
    integerContrast G t (q w ^ 4 * m) =
      integerContrast F t (q w ^ 4 * m) -
      x*T * integerContrast F t (q w ^ 3 * m) +
      (2*x-2)*T^2 * integerContrast F t (q w ^ 2 * m) -
      x*T^3 * integerContrast F t (q w * m) +
      T^4 * integerContrast F t m := by
  have he (k : ℕ) : 2 * (k * m) = k * (2 * m) := mul_left_comm _ _ _
  dsimp only [integerContrast]
  rw [he (q w ^ 4), he (q w ^ 3), he (q w ^ 2), he (q w),
    h t ht m hm, h t ht (2*m) (by omega)]
  ring

/-- Transfer a finite identity through the two independent asymptotics. -/
theorem RawDeletion.reflectedDeletion (h : RawDeletion F G w)
    (a : RieszIdentity D F) (b : RieszIdentity D G) :
    ReflectedDeletion D F G w a.regular b.regular := by
  intro t ht
  let x := ‖eigenvalue F w‖^2
  let T := (q w : ℝ)^t
  let c := (2 : ℝ)^(1+t)-1
  let u := c * reflected D F a.regular t
  have hq : 0 < q w := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) (EulerBox.two_le_norm w)
  have h₀ : Tendsto (integerContrast F t) atTop (𝓝 u) := a.integerContrast_limit ht
  have h₁ := h₀.comp (scale_atTop hq)
  have h₂ := h₀.comp (scale_atTop (pow_pos hq 2))
  have h₃ := h₀.comp (scale_atTop (pow_pos hq 3))
  have h₄ := h₀.comp (scale_atTop (pow_pos hq 4))
  have hl : Tendsto (fun m : ℕ => integerContrast G t (q w ^ 4 * m)) atTop
      (𝓝 (u - x*T*u + (2*x-2)*T^2*u - x*T^3*u + T^4*u)) := by
    have e₁ := h₄.sub (h₃.const_mul (x*T))
    have e₂ := e₁.add (h₂.const_mul ((2*x-2)*T^2))
    have e₃ := e₂.sub (h₁.const_mul (x*T^3))
    have hlim := e₃.add (h₀.const_mul (T^4))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact (h.integerContrast_eq ht hm).symm
  have hg : Tendsto (fun m : ℕ => integerContrast G t (q w ^ 4 * m)) atTop
      (𝓝 (c * reflected D G b.regular t)) :=
    (b.integerContrast_limit ht).comp (scale_atTop (pow_pos hq 4))
  have hpos : 0 < 1+t := by linarith only [ht.1]
  have hc : 0 < c := sub_pos.mpr
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos)
  apply mul_left_cancel₀ hc.ne'
  rw [tendsto_nhds_unique hg hl]
  dsimp only [u, x, T, deletionQuartic]
  ring

end R07GL2.LitSym
end
