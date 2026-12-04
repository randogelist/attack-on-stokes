import Spine.Bridges.O3CrossBoundaryLimit
import Spine.Bridges.O3SerrinHolder

/-!
# O3.4: convergence of the actual positive-window momentum work

The four approximation norms are physical L² velocity, L² time
derivative, L² spatial derivatives and uniformly bounded spatial
derivatives of the error. The original energy witness controls
all the weak factors. No bounded derivative of the weak velocity
and no continuity of its spatial gradient is used.

The receiver proves the integrated test limit, rather than asking
for it as an additional hypothesis. Construction of the moving
compact solenoidal approximants remains independent.

Uncompiled candidate.
-/
namespace AttackOnStokes.Bridges.O3WindowWorkConvergence
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace BigOperators Topology
open D3_QFB.EnergyPath O3MomentumLocalization O3CrossBoundaryLimit
open O3SerrinHolder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Spatial
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega)

private theorem inner_pair (u q : Omega → Vec d)
    (hu : MemLp u 2 mu) (hq : MemLp q 2 mu) :
    Integrable (fun x => ⟪u x,q x⟫_ℝ) mu ∧
      ‖∫ x,⟪u x,q x⟫_ℝ ∂mu‖ ≤ N mu 2 u*N mu 2 q := by
  obtain ⟨hi,hb⟩ := integral_product mu hu hq
  have H : Integrable (fun x => ⟪u x,q x⟫_ℝ) mu :=
    hi.mono' (hu.aestronglyMeasurable.inner hq.aestronglyMeasurable)
      (.of_forall fun x => norm_inner_le_norm _ _)
  exact ⟨H,(norm_integral_le_integral_norm _).trans
    ((integral_mono_ae H.norm hi (.of_forall fun x => norm_inner_le_norm _ _)).trans hb)⟩

private theorem convection_pair (u q : Omega → Vec d) (i : Fin d)
    (hu : MemLp u 2 mu) (hq : MemLp q 2 mu)
    {K : ℝ} (hK : 0 ≤ K) (bound : ∀ x, ‖q x‖ ≤ K) :
    Integrable (fun x => u x i*⟪u x,q x⟫_ℝ) mu ∧
      ‖∫ x,u x i*⟪u x,q x⟫_ℝ ∂mu‖ ≤ K*(∫ x,‖u x‖^2 ∂mu) := by
  have H (x : Omega) : ‖u x i*⟪u x,q x⟫_ℝ‖ ≤ K*‖u x‖^2 := by
    calc
      _ = ‖u x i‖*‖⟪u x,q x⟫_ℝ‖ := norm_mul _ _
      _ ≤ ‖u x‖*(‖u x‖*K) := mul_le_mul (PiLp.norm_apply_le (u x) i)
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bound x) (norm_nonneg _)))
        (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hi := (hu.integrable_norm_pow (p:=2) (by decide)).const_mul K
  have hm : Integrable (fun x => u x i*⟪u x,q x⟫_ℝ) mu :=
    hi.mono' (((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
      hu.aestronglyMeasurable).mul
      (hu.aestronglyMeasurable.inner hq.aestronglyMeasurable))
      (.of_forall H)
  refine ⟨hm,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hm.norm hi (.of_forall H)

def jetDensity (nu : ℝ) (u q : Omega → Vec d)
    (g D : Fin d → Omega → Vec d) (x : Omega) : ℝ :=
  ⟪u x,q x⟫_ℝ + (∑ i, u x i*⟪u x,D i x⟫_ℝ) -
    nu*(∑ i,⟪g i x,D i x⟫_ℝ)

theorem jet_integrable (nu : ℝ) (u q : Omega → Vec d)
    (g D : Fin d → Omega → Vec d)
    (hu : MemLp u 2 mu) (hq : MemLp q 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hD : ∀ i, MemLp (D i) 2 mu)
    {K : ℝ} (hK : 0 ≤ K) (bounded : ∀ i x, ‖D i x‖ ≤ K) :
    Integrable (jetDensity nu u q g D) mu := by
  exact ((inner_pair mu u q hu hq).1.add
    (integrable_finsetSum Finset.univ (fun i _ =>
      (convection_pair mu u (D i) i hu (hD i) hK (bounded i)).1))).sub
    ((integrable_finsetSum Finset.univ (fun i _ =>
      (inner_pair mu (g i) (D i) (hg i) (hD i)).1)).const_mul nu)

/-- Quantitative comparison using only finite L² slice norms.
The deliberately nonsharp integrable majorant avoids a square-root
dissipation term in time. -/
theorem jet_bound (nu : ℝ) (hnu : 0 ≤ nu)
    (u q : Omega → Vec d) (g D : Fin d → Omega → Vec d)
    (hu : MemLp u 2 mu) (hq : MemLp q 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hD : ∀ i, MemLp (D i) 2 mu)
    {eps : ℝ} (he : 0 ≤ eps)
    (qt : N mu 2 q ≤ eps) (dx2 : ∀ i,N mu 2 (D i) ≤ eps)
    (dxinf : ∀ i x, ‖D i x‖ ≤ eps) :
    ‖∫ x,jetDensity nu u q g D x ∂mu‖ ≤
      eps*((1+(d:ℝ))*(∫ x,‖u x‖^2 ∂mu)+1+
        nu*((∫ x,∑ i,‖g i x‖^2 ∂mu)+(d:ℝ))) := by
  let E := ∫ x,‖u x‖^2 ∂mu
  let G := ∫ x,∑ i : Fin d,‖g i x‖^2 ∂mu
  have hE : N mu 2 u ≤ E+1 := by
    have H := norm_two_sq mu hu
    change N mu 2 u ^ 2 = E at H
    nlinarith only [H,sq_nonneg (N mu 2 u-1/2)]
  have it := (inner_pair mu u q hu hq).1
  have ic (i : Fin d) :=
    convection_pair mu u (D i) i hu (hD i) he (dxinf i)
  have ig (i : Fin d) := inner_pair mu (g i) (D i) (hg i) (hD i)
  have Ct : ‖∫ x,⟪u x,q x⟫_ℝ ∂mu‖ ≤ eps*(E+1) := by
    have H := (inner_pair mu u q hu hq).2.trans
      (mul_le_mul_of_nonneg_left qt (N_nonneg mu 2 u))
    rw [mul_comm (N mu 2 u) eps] at H
    exact H.trans (mul_le_mul_of_nonneg_left hE he)
  have Cc : ‖∑ i : Fin d,∫ x,u x i*⟪u x,D i x⟫_ℝ ∂mu‖ ≤
      (d:ℝ)*eps*E := by
    calc
      _ ≤ ∑ i : Fin d,‖∫ x,u x i*⟪u x,D i x⟫_ℝ ∂mu‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d,eps*E := Finset.sum_le_sum (fun i _ => (ic i).2)
      _ = _ := by simp [mul_assoc]
  have Cg : ‖∑ i : Fin d,∫ x,⟪g i x,D i x⟫_ℝ ∂mu‖ ≤ eps*(G+(d:ℝ)) := by
    have each (i : Fin d) :
        ‖∫ x,⟪g i x,D i x⟫_ℝ ∂mu‖ ≤
          eps*((∫ x,‖g i x‖^2 ∂mu)+1) := by
      have H := (ig i).2.trans
        (mul_le_mul_of_nonneg_left (dx2 i) (N_nonneg mu 2 (g i)))
      have H2 := norm_two_sq mu (hg i)
      have h := show N mu 2 (g i) ≤ (∫ x,‖g i x‖^2 ∂mu)+1 by
        nlinarith only [H2,sq_nonneg (N mu 2 (g i)-1/2)]
      exact H.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h he)
    calc
      _ ≤ ∑ i : Fin d,‖∫ x,⟪g i x,D i x⟫_ℝ ∂mu‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d,eps*((∫ x,‖g i x‖^2 ∂mu)+1) :=
        Finset.sum_le_sum (fun i _ => each i)
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← integral_finsetSum Finset.univ
          (fun i _ => (hg i).integrable_norm_pow (p:=2) (by decide))]
        simp [G]
  unfold jetDensity
  rw [integral_sub (it.add (integrable_finsetSum Finset.univ (fun i _ => (ic i).1)))
    ((integrable_finsetSum Finset.univ (fun i _ => (ig i).1)).const_mul nu),
    integral_add it (integrable_finsetSum Finset.univ (fun i _ => (ic i).1)),
    integral_const_mul,integral_finsetSum Finset.univ (fun i _ => (ic i).1),
    integral_finsetSum Finset.univ (fun i _ => (ig i).1)]
  have H := (norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) (le_of_eq (norm_mul _ _)))
  rw [Real.norm_of_nonneg hnu] at H
  change _ ≤ eps*((1+(d:ℝ))*E+1+nu*(G+(d:ℝ)))
  nlinarith only [H,Ct,Cc,mul_le_mul_of_nonneg_left Cg hnu]

end Spatial

section Time
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}

def timeJet (b : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) (x : Omega) :=
  deriv (fun s => b s x) t

def spaceJet (b : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) (i : Fin d) :=
  dx M (b t) i

structure Slice (b : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) : Prop where
  value : MemLp (b t) 2 M.μ
  time : MemLp (timeJet b t) 2 M.μ
  space : ∀ i, MemLp (spaceJet M b t i) 2 M.μ
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, ‖spaceJet M b t i x‖ ≤ K

/-- Error measured by the actual differences of jets, not the
derivative of an unspecified or merely a.e. representative. -/
structure SmallError (phi b : Velocity (d:=d) (Ω:=Omega)) (t eps : ℝ) : Prop where
  trace : N M.μ 2 (fun x => phi t x-b t x) ≤ eps
  time : N M.μ 2 (fun x => timeJet phi t x-timeJet b t x) ≤ eps
  space : ∀ i, N M.μ 2 (fun x => spaceJet M phi t i x-spaceJet M b t i x) ≤ eps
  bounded : ∀ i x, ‖spaceJet M phi t i x-spaceJet M b t i x‖ ≤ eps

variable (h : Witness M nu a U)

private theorem kinetic_le (hnu : 0 < nu) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x,‖h.raw t x‖^2 ∂M.μ) ≤ ‖a‖^2 := by
  rw [O3CompactPairingBounds.raw_energy M h ht]
  have hd : 0 ≤ ∫ r in Icc 0 t,dissip M h.grad r :=
    integral_nonneg (fun _ => integral_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [h.energy t ht,mul_nonneg (show 0≤2*nu by positivity) hd]

def majorant (t : ℝ) : ℝ :=
  (1+(d:ℝ))*‖a‖^2+1+nu*(dissip M h.grad t+(d:ℝ))

theorem majorant_integrable {s T : ℝ} (hs : 0≤s) (hst : s≤T) :
    IntegrableOn (majorant M h) (Icc s T) := by
  have H := ((h.finiteDissipation T (hs.trans hst)).mono_set
    (Icc_subset_Icc_left hs)).const_mul nu
  have I : IntegrableOn (fun _ : ℝ => (1+(d:ℝ))*‖a‖^2+1+nu*(d:ℝ))
      (Icc s T) := integrableOn_const (by simp)
  apply (I.add H).congr
  exact .of_forall fun t => by unfold majorant; ring

theorem majorant_nonneg (hnu : 0≤nu) (t : ℝ) : 0≤majorant M h t := by
  have hd : 0≤dissip M h.grad t :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold majorant
  positivity

theorem trace_error (hnu : 0<nu) {t eps : ℝ} (ht : 0≤t) (he : 0≤eps)
    (phi b : Velocity (d:=d) (Ω:=Omega))
    (p : Slice M phi t) (q : Slice M b t) (err : SmallError M phi b t eps) :
    ‖pairing M h.raw phi t-pairing M h.raw b t‖ ≤ eps*(‖a‖^2+1) := by
  have hu : MemLp (h.raw t) 2 M.μ := (Lp.memLp (U t)).ae_eq (h.represents t ht)
  obtain ⟨_,H⟩ := inner_pair M.μ (h.raw t) (fun x => phi t x-b t x) hu
    (p.value.sub q.value)
  have hp := (inner_pair M.μ (h.raw t) (phi t) hu p.value).1
  have hq := (inner_pair M.μ (h.raw t) (b t) hu q.value).1
  simp only [inner_sub_right,integral_sub hp hq] at H
  have hU := norm_two_sq M.μ hu
  have hN : N M.μ 2 (h.raw t) ≤ ‖a‖^2+1 := by
    nlinarith only [hU,kinetic_le M h hnu ht,sq_nonneg (N M.μ 2 (h.raw t)-1/2)]
  exact H.trans ((mul_le_mul_of_nonneg_left err.trace (N_nonneg M.μ 2 _)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN he))

theorem work_error (hnu : 0<nu) {t eps : ℝ} (ht : 0≤t) (he : 0≤eps)
    (phi b : Velocity (d:=d) (Ω:=Omega))
    (p : Slice M phi t) (q : Slice M b t) (err : SmallError M phi b t eps)
    (hg : ∀ i, MemLp (h.grad t i) 2 M.μ) :
    ‖work M nu h.raw h.grad phi t-work M nu h.raw h.grad b t‖ ≤
      eps*majorant M h t := by
  have hu : MemLp (h.raw t) 2 M.μ := (Lp.memLp (U t)).ae_eq (h.represents t ht)
  obtain ⟨K,hK,bK⟩ := p.bounded
  obtain ⟨L,hL,bL⟩ := q.bounded
  have ip := jet_integrable M.μ nu (h.raw t) (timeJet phi t) (h.grad t)
    (spaceJet M phi t) hu p.time hg p.space hK bK
  have iq := jet_integrable M.μ nu (h.raw t) (timeJet b t) (h.grad t)
    (spaceJet M b t) hu q.time hg q.space hL bL
  have H := jet_bound M.μ nu hnu.le (h.raw t)
    (fun x => timeJet phi t x-timeJet b t x) (h.grad t)
    (fun i x => spaceJet M phi t i x-spaceJet M b t i x) hu
    (p.time.sub q.time) hg (fun i => (p.space i).sub (q.space i))
    he err.time err.space err.bounded
  have eq : work M nu h.raw h.grad phi t-work M nu h.raw h.grad b t =
      ∫ x,jetDensity nu (h.raw t) (fun x => timeJet phi t x-timeJet b t x)
        (h.grad t) (fun i x => spaceJet M phi t i x-spaceJet M b t i x) x ∂M.μ := by
    unfold work momentumDensity
    change (∫ x,jetDensity nu (h.raw t) (timeJet phi t) (h.grad t) (spaceJet M phi t) x ∂M.μ) -
      (∫ x,jetDensity nu (h.raw t) (timeJet b t) (h.grad t) (spaceJet M b t) x ∂M.μ)=_
    rw [← integral_sub ip iq]
    apply integral_congr_ae
    exact .of_forall fun x => by
      simp only [jetDensity,inner_sub_right,mul_sub,Finset.sum_sub_distrib]
      ring
  rw [eq]
  apply H.trans
  unfold majorant
  change eps*((1+(d:ℝ))*(∫ x,‖h.raw t x‖^2 ∂M.μ)+1+
    nu*(dissip M h.grad t+(d:ℝ))) ≤ _
  exact mul_le_mul_of_nonneg_left
    (by linarith only [mul_le_mul_of_nonneg_left (kinetic_le M h hnu ht)
      (show 0≤1+(d:ℝ) by positivity)]) he

/-- The limit needs no prior measurability or time integrability
assumption on the reference work. Dominate each approximant by
one fixed compact test plus twice the original energy majorant. -/
theorem positive_boundary_of_jet_approximation
    (hnu : 0<nu) (origin : ∀ x : Omega,M.translate x 0=x)
    (R : PairingRegularity M h) (v : Witness M nu a V)
    (b : Velocity (d:=d) (Ω:=Omega))
    (rep : ∀ t,0<t → (fun x => V t x)=ᵐ[M.μ] b t)
    (approx : ∀ s T : ℝ,0<s → s≤T →
      ∃ (phi : ℕ → Velocity (d:=d) (Ω:=Omega)) (eps : ℕ → ℝ),
        (∀ n,weakTest M (phi n)) ∧
        (∀ n,0≤eps n ∧ eps n≤1) ∧ Tendsto eps atTop (𝓝 0) ∧
        (∀ t ∈ Icc s T,Slice M b t) ∧
        ∀ n t, t ∈ Icc s T → Slice M (phi n) t ∧
          SmallError M (phi n) b t (eps n)) :
    PositiveBoundary M h v b := by
  intro s T hs hT
  obtain ⟨phi,eps,test,hE,lim,hb,hp⟩ := approx s T hs hT
  have trace (t : ℝ) (ht : t∈Icc s T) :
      Tendsto (fun n => pairing M h.raw (phi n) t) atTop
        (𝓝 (pairing M h.raw b t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _
      (by simpa using lim.mul_const (‖a‖^2+1))
    intro n
    exact trace_error M h hnu (hs.le.trans ht.1) (hE n).1
      (phi n) b (hp n t ht).1 (hb t ht) (hp n t ht).2
  let m := volume.restrict (Icc s T)
  let W (n : ℕ) := work M nu h.raw h.grad (phi n)
  let B := work M nu h.raw h.grad b
  let H := majorant M h
  have hi (n : ℕ) : Integrable (W n) m :=
    (R.timeWork (phi n) (test n) T (hs.le.trans hT)).mono_set
      (Icc_subset_Icc_left hs.le)
  have good : ∀ᵐ t ∂m,t∈Icc s T ∧ ∀ i,MemLp (h.grad t i) 2 M.μ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=s) (b:=T)),
      ae_mono (Measure.restrict_mono
        (show Icc s T ⊆ Ici 0 from fun _ ht => hs.le.trans ht.1) le_rfl) h.gradient]
      with t ht hg
    exact ⟨ht,hg.1⟩
  have point (t : ℝ) (ht : t∈Icc s T) (hg : ∀ i,MemLp (h.grad t i) 2 M.μ)
      (n : ℕ) : ‖W n t-B t‖≤eps n*H t :=
    work_error M h hnu (hs.le.trans ht.1) (hE n).1
      (phi n) b (hp n t ht).1 (hb t ht) (hp n t ht).2 hg
  have major : Integrable (fun t => ‖W 0 t‖+2*H t) m :=
    (hi 0).norm.add ((majorant_integrable M h hs.le hT).const_mul 2)
  have rate : Tendsto (fun n => ∫ r in Icc s T,W n r) atTop
      (𝓝 (∫ r in Icc s T,B r)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖W 0 t‖+2*H t)
      (fun n => (hi n).aestronglyMeasurable) major
    · intro n
      filter_upwards [good] with t ht
      have h1 := point t ht.1 ht.2 n
      have h0 := point t ht.1 ht.2 0
      have hh := majorant_nonneg M h hnu.le t
      have tri := norm_add_le (W n t-B t) (B t-W 0 t)
      rw [sub_add_sub_cancel, norm_sub_rev (B t) (W 0 t)] at tri
      have tri' := norm_add_le (W n t-W 0 t) (W 0 t)
      rw [sub_add_cancel] at tri'
      linarith only [tri,tri',h1,h0,
        mul_le_mul_of_nonneg_right (hE n).2 hh,
        mul_le_mul_of_nonneg_right (hE 0).2 hh]
    · filter_upwards [good] with t ht
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (point t ht.1 ht.2)
        (by simpa using lim.mul_const (H t))
  exact boundary_of_test_limit M h v origin R b rep hs hT phi test trace rate

end Time
#check @jet_bound
#check @work_error
#check @positive_boundary_of_jet_approximation
end
end AttackOnStokes.Bridges.O3WindowWorkConvergence
