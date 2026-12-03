import Spine.Bridges.GraphFourierOrbits

namespace AttackOnStokes.Bridges.NestedFourierOrbits
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Ω τ E : Type*} [MeasurableSpace Ω] [MeasurableSpace τ] {μ : Measure Ω} {ν : Measure τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Identify a strong derivative in L²(time; L²(frequency)) from actual pointwise
derivatives of Fourier representatives. Each of the two L² limits has its own a.e.
convergent subsequence, so no simultaneous pointwise choice of representatives is needed. -/
theorem derivativeRepresentative {U : ℝ → Lp (Lp E 2 μ) 2 ν} {g : ℝ → τ → Ω → E}
    {dU : Lp (Lp E 2 μ) 2 ν} {dg : τ → Ω → E} {x : ℝ}
    (hu : HasDerivAt U dU x) (hg : ∀ t ξ, HasDerivAt (fun h => g h t ξ) (dg t ξ) x)
    (repr : ∀ᶠ h in 𝓝 x, ∀ᵐ t ∂ν, ⇑(U h t) =ᵐ[μ] g h t) :
    ∀ᵐ t ∂ν, ⇑(dU t) =ᵐ[μ] dg t := by
  let Q := fun h : ℝ => h⁻¹ • (U (x+h) - U x)
  obtain ⟨a,ha,hl⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hasDerivAt_iff_tendsto_slope_zero.mp hu)).exists_seq_tendsto_ae'
  have ht : Tendsto (fun n => x + a n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add (ha.mono_right nhdsWithin_le_nhds)
  have arep := ht.eventually repr
  have good (n : ℕ) : ⇑(Q (a n)) =ᵐ[ν] fun t => (a n)⁻¹ • (U (x+a n) t-U x t) :=
    (Lp.coeFn_smul _ _).trans ((Lp.coeFn_sub (U (x+a n)) (U x)).fun_comp
      (fun z : Lp E 2 μ => (a n)⁻¹ • z))
  have reps : ∀ᵐ t ∂ν, ∀ n : ℕ, (∀ᵐ s ∂ν, ⇑(U (x+a n) s) =ᵐ[μ] g (x+a n) s) →
      ⇑(U (x+a n) t) =ᵐ[μ] g (x+a n) t := by
    apply ae_all_iff.mpr
    intro n
    by_cases H : ∀ᵐ s ∂ν, ⇑(U (x+a n) s) =ᵐ[μ] g (x+a n) s
    · exact H.mono fun t ht _ => ht
    · exact .of_forall fun _ h => (H h).elim
  filter_upwards [hl,ae_all_iff.mpr good,reps,repr.self_of_nhds] with t hl hq ht hx
  obtain ⟨φ,hφ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae'
  have scalar (n : ℕ) : ∀ᵐ ξ ∂μ, (∀ᵐ s ∂ν, ⇑(U (x+a n) s) =ᵐ[μ] g (x+a n) s) →
      Q (a n) t ξ = (a n)⁻¹ • (g (x+a n) t ξ - g x t ξ) := by
    by_cases H : ∀ᵐ s ∂ν, ⇑(U (x+a n) s) =ᵐ[μ] g (x+a n) s
    · filter_upwards [ht n H,hx,Lp.coeFn_smul (a n)⁻¹ (U (x+a n) t - U x t),
        Lp.coeFn_sub (U (x+a n) t) (U x t)] with ξ hr h₀ hs hsub _
      rw [hq n,hs]
      change (a n)⁻¹ • (U (x+a n) t - U x t) ξ = _
      rw [hsub]
      change (a n)⁻¹ • (U (x+a n) t ξ - U x t ξ) = _
      rw [hr,h₀]
    · exact .of_forall fun _ h => (H h).elim
  filter_upwards [hp,ae_all_iff.mpr scalar] with ξ hlim hrep
  apply tendsto_nhds_unique hlim
  have deriv := (hasDerivAt_iff_tendsto_slope_zero.mp (hg t ξ)).comp (ha.comp hφ)
  apply deriv.congr'
  filter_upwards [hφ.eventually arep] with n hn
  exact (hrep (φ n) hn).symm

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The measured high graph channel has the kth spatial moment on almost every time
slice whenever its actual phase orbit is C^k in the native iterated Bochner norm. -/
theorem frequencyMoments (U : ℝ → Lp (Lp K 2 μ) 2 ν) (k : Ω → ℂ) (v : τ → Ω → K) (m : ℕ)
    (phase : ∀ h : ℝ, ∀ᵐ t ∂ν, ⇑(U h t) =ᵐ[μ] fun ξ => Complex.exp ((h:ℂ)*k ξ) • v t ξ)
    (smooth : ContDiffAt ℝ m U 0) : ∀ᵐ t ∂ν, MemLp (fun ξ => (k ξ)^m • v t ξ) 2 μ := by
  obtain ⟨O,hO,hs⟩ := smooth.contDiffOn (m:= (m : WithTop ℕ∞)) le_rfl (by simp)
  let S := interior O
  have ho : IsOpen S := isOpen_interior
  have hm : (0 : ℝ) ∈ S := mem_interior_iff_mem_nhds.mpr hO
  have hsm := hs.mono (interior_subset (s:=O))
  let V := fun j => iteratedDerivWithin j U S
  have step (j : ℕ) (hj : j ≤ m) : ∀ h ∈ S, ∀ᵐ t ∂ν, ⇑(V j h t) =ᵐ[μ] fun ξ =>
      ((k ξ)^j * Complex.exp ((h:ℂ)*k ξ)) • v t ξ := by
    induction j with
    | zero => intro h _; simpa [V] using phase h
    | succ j ih =>
      intro h hh
      have dj := hsm.differentiableOn_iteratedDerivWithin (m:=j)
        (by exact_mod_cast hj) ho.uniqueDiffOn h hh
      have hd : HasDerivAt (V j) (V (j+1) h) h := by
        change HasDerivAt (iteratedDerivWithin j U S) (iteratedDerivWithin (j+1) U S h) h
        rw [iteratedDerivWithin_succ]
        exact dj.hasDerivWithinAt.hasDerivAt (ho.mem_nhds hh)
      apply derivativeRepresentative (g:=fun y t ξ => ((k ξ)^j * Complex.exp ((y:ℂ)*k ξ)) • v t ξ) hd
      · intro t ξ
        have de := (((Complex.hasDerivAt_exp ((h:ℂ)*k ξ)).comp (h:ℂ)
          ((hasDerivAt_id (h:ℂ)).mul_const (k ξ))).comp_ofReal.const_mul ((k ξ)^j)).smul_const (v t ξ)
        convert de using 1 <;> first | rfl | (congr 1; simp; ring)
      · filter_upwards [ho.mem_nhds hh] with y hy
        exact ih (Nat.le_of_succ_le hj) y hy
  filter_upwards [step m le_rfl 0 hm] with t ht
  exact (memLp_congr_ae (by simpa using ht)).mp (Lp.memLp (V m 0 t))

#print axioms frequencyMoments
end
end AttackOnStokes.Bridges.NestedFourierOrbits
