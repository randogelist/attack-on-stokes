import Spine.Bridges.M3_2
import Spine.M02.CriticalFixedPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace AttackOnStokes.Bridges.M4_4
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Slice (Z : Type*) [NormedAddCommGroup Z] (h : ℝ) :=
  Lp Z 4 (volume.restrict (Ioc 0 h))

theorem heatOnShortSlab {Z : Type*} [NormedAddCommGroup Z] {H : ℝ → Z}
    (hH : MemLp H 4 (volume.restrict (Ioc (0:ℝ) 1))) {h : ℝ} (hh : h ≤ 1) :
    MemLp H 4 (volume.restrict (Ioc 0 h)) :=
  hH.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hh))

theorem fourthNorm {Z : Type*} [NormedAddCommGroup Z] (H : ℝ → Z) {h : ℝ}
    (hs : MemLp H 4 (volume.restrict (Ioc 0 h))) :
    ‖hs.toLp H‖ ^ 4 = ∫ t in Ioc 0 h, ‖H t‖^4 := by
  rw [Lp.norm_toLp, hs.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _),
    ← Real.rpow_mul_natCast (integral_nonneg (fun _ => by positivity))]
  norm_num

/-- On a sufficiently short positive slab, the actual L⁴ heat datum is small
for the uniformly bounded safe-order Duhamel map. -/
theorem shortRestart {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (H : ℝ → Z) (hH : MemLp H 4 (volume.restrict (Ioc (0:ℝ) 1)))
    (Q : (h : ℝ) → Slice Z h →L[ℝ] Slice Z h →L[ℝ] Slice Z h)
    (b : ℝ) (hb : 0 ≤ b) (uniform : ∀ h ∈ Ioc (0:ℝ) 1, ∀ x y, ‖Q h x y‖ ≤ b*‖x‖*‖y‖) :
    ∃ (h : ℝ) (hs : h ∈ Ioc (0:ℝ) 1) (v : Slice Z h),
      let a := (heatOnShortSlab hH hs.2).toLp H
      ‖v‖ ≤ 2*‖a‖ ∧ v = a + Q h v v := by
  let span (n : ℕ) := 1/((n:ℝ)+1)
  have covers (n : ℕ) : span n ∈ Ioc (0:ℝ) 1 := by
    exact ⟨by dsimp [span]; positivity, (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)⟩
  have within : Tendsto span atTop (𝓝[Icc (0:ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun n => ⟨(covers n).1.le,(covers n).2⟩⟩
  have hint : IntegrableOn (fun t => ‖H t‖^4) (Icc (0:ℝ) 1) := by
    apply (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
    exact hH.integrable_norm_pow (p:=4) (by norm_num)
  have lim : Tendsto (fun n => ∫ t in Ioc 0 (span n), ‖H t‖^4) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((intervalIntegral.continuousOn_primitive hint) 0 (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)).tendsto.comp within
  let eps := 1/(4*b+1)
  have hε : 0 < eps := by dsimp [eps]; positivity
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (pow_pos hε 4))).exists
  let a := (heatOnShortSlab hH (covers n).2).toLp H
  have small : ‖a‖ < eps := by
    apply lt_of_not_ge; intro h
    exact hn.not_ge ((pow_le_pow_left₀ hε.le h 4).trans_eq (fourthNorm H _))
  have lift := criticalResponse_fixedPoint (Q (span n)) a b (uniform _ (covers n))
  have ht : 4*b*‖a‖ < 1 := by
    have hh := (lt_div_iff₀ (show 0 < 4*b+1 by positivity)).mp small
    nlinarith only [hh,norm_nonneg a]
  obtain ⟨v,hv,eqv⟩ := lift ⟨hb,norm_nonneg _,ht⟩
  exact ⟨span n,covers n,v,hv,eqv⟩

/-- Endpoint form of a tested weak equation. The test family can incorporate
time-dependent scalar tests, the velocity pairing, and the pressure term. -/
def WeakBalance {J E : Type*} (trace rate : J → ℝ → E → ℝ) (u : ℝ → E) (s t : ℝ) : Prop :=
  ∀ j, IntegrableOn (fun r => rate j r (u r)) (Ioc s t) ∧
    ∫ r in Ioc s t, rate j r (u r) = trace j t (u t) - trace j s (u s)

private def join {E : Type*} (T : ℝ) (u v : ℝ → E) (r : ℝ) := if r ≤ T then u r else v r

private theorem pieces {E : Type*} {T b : ℝ} {u v : ℝ → E} (matchAt : u T = v T) :
    EqOn (join T u v) u (Icc 0 T) ∧ EqOn (join T u v) v (Icc T b) := by
  refine ⟨fun r hr => if_pos hr.2,?_⟩
  intro r hr
  rcases hr.1.eq_or_lt with rfl | h
  · simp [join,matchAt]
  · exact if_neg h.not_ge

private theorem addIntegral {E : Type*} {T b : ℝ} (hT : 0 ≤ T) (hb : T ≤ b)
    {u v : ℝ → E} (H : ℝ → E → ℝ) (m : u T = v T)
    (hu : IntegrableOn (fun r => H r (u r)) (Ioc 0 T))
    (hv : IntegrableOn (fun r => H r (v r)) (Ioc T b)) :
    IntegrableOn (fun r => H r (join T u v r)) (Ioc 0 b) ∧
      ∫ r in Ioc 0 b, H r (join T u v r) =
        (∫ r in Ioc 0 T, H r (u r)) + ∫ r in Ioc T b, H r (v r) := by
  obtain ⟨l,r⟩ := pieces (b:=b) m
  have same {a c : ℝ} {v₁ v₂ : ℝ → E} (eq : EqOn v₁ v₂ (Icc a c)) :
      (fun r => H r (v₁ r)) =ᵐ[volume.restrict (Ioc a c)] (fun r => H r (v₂ r)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact congrArg (H t) (eq ⟨ht.1.le,ht.2⟩)
  have hl := hu.congr (same l).symm
  have hr := hv.congr (same r).symm
  rw [← Ioc_union_Ioc_eq_Ioc hT hb]
  refine ⟨IntegrableOn.union hl hr,?_⟩
  rw [setIntegral_union (Set.disjoint_left.mpr fun t ht hq => hq.1.not_ge ht.2) measurableSet_Ioc hl hr,
    integral_congr_ae (same l),integral_congr_ae (same r)]

/-- Matching traces cancel the interface boundary term for every test.
The same join adds the two squared Bochner integrals exactly. -/
theorem weakJoin {J E : Type*} {trace rate : J → ℝ → E → ℝ} {T b : ℝ} {u v : ℝ → E}
    (hT : 0 ≤ T) (hb : T ≤ b) (h : u T = v T)
    (left : WeakBalance trace rate u 0 T) (right : WeakBalance trace rate v T b)
    (energy : ℝ → E → ℝ) (hu : IntegrableOn (fun r => energy r (u r)) (Ioc 0 T))
    (hv : IntegrableOn (fun r => energy r (v r)) (Ioc T b)) :
    ∃ U, WeakBalance trace rate U 0 b ∧ EqOn U u (Icc 0 T) ∧ EqOn U v (Icc T b) ∧
      IntegrableOn (fun r => energy r (U r)) (Ioc 0 b) ∧
      ∫ r in Ioc 0 b, energy r (U r) = (∫ r in Ioc 0 T, energy r (u r)) + ∫ r in Ioc T b, energy r (v r) := by
  obtain ⟨l,r⟩ := pieces (b:=b) h
  refine ⟨join T u v,?_,l,r,addIntegral hT hb energy h hu hv⟩
  intro j
  obtain ⟨I,add⟩ := addIntegral hT hb (rate j) h (left j).1 (right j).1
  refine ⟨I,?_⟩
  rw [add,(left j).2,(right j).2,h,l (show 0 ∈ Icc 0 T from ⟨le_rfl,hT⟩),
    r (show b ∈ Icc T b from ⟨hb,le_rfl⟩)]
  ring

/-- Terminal Sobolev trace and the safe Stokes chart. The readout law converts
an actual fixed point to a weak solution with that terminal datum. -/
structure RestartAt {J E : Type*} (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (trace rate : J → ℝ → E → ℝ) (energy : ℝ → E → ℝ) (spatial : ℝ → E → Prop) (T : ℝ) (u : ℝ → E) where
  positive : 0 ≤ T
  incoming : ℝ → E
  prefixAgrees : EqOn incoming u (Ico 0 T)
  incomingLaw : WeakBalance trace rate incoming 0 T
  incomingEnergy : IntegrableOn (fun r => energy r (incoming r)) (Ioc 0 T)
  incomingSpace : ∀ t ∈ Icc 0 T, spatial t (incoming t)
  heat : ℝ → Z
  heatBudget : MemLp heat 4 (volume.restrict (Ioc 0 1))
  Q : (h : ℝ) → Slice Z h →L[ℝ] Slice Z h →L[ℝ] Slice Z h
  bound : ℝ
  nonneg : 0 ≤ bound
  estimate : ∀ h ∈ Ioc (0:ℝ) 1, ∀ x y, ‖Q h x y‖ ≤ bound*‖x‖*‖y‖
  readout : (h : ℝ) → Slice Z h → ℝ → E
  physical : ∀ h (hs : h ∈ Ioc (0:ℝ) 1) v,
    v = (heatOnShortSlab heatBudget hs.2).toLp heat + Q h v v →
    readout h v T = incoming T ∧ WeakBalance trace rate (readout h v) T (T+h) ∧
    IntegrableOn (fun r => energy r (readout h v r)) (Ioc T (T+h)) ∧ ∀ t ∈ Icc T (T+h), spatial t (readout h v t)

def ExtendsAt {J E : Type*} (trace rate : J → ℝ → E → ℝ) (energy : ℝ → E → ℝ) (spatial : ℝ → E → Prop)
    (T t : ℝ) (u : ℝ → E) : Prop := ∃ U, WeakBalance trace rate U 0 t ∧
      EqOn U u (Ico 0 T) ∧ IntegrableOn (fun r => energy r (U r)) (Ioc 0 t) ∧ ∀ r ∈ Icc 0 t, spatial r (U r)

theorem restartBeyond {J E Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {trace rate : J → ℝ → E → ℝ} {energy : ℝ → E → ℝ} {spatial : ℝ → E → Prop} {T : ℝ} {u : ℝ → E}
    (c : RestartAt Z trace rate energy spatial T u) : ∃ t, T < t ∧ ExtendsAt trace rate energy spatial T t u := by
  obtain ⟨h,hs,v,_,fix⟩ := shortRestart c.heat c.heatBudget c.Q c.bound c.nonneg c.estimate
  obtain ⟨matchAt,law,budget,space⟩ := c.physical h hs v fix
  obtain ⟨U,hu,left,right,hi,_⟩ := weakJoin c.positive (by linarith [hs.1]) matchAt.symm c.incomingLaw law energy c.incomingEnergy budget
  refine ⟨T+h,by linarith [hs.1],U,hu,(left.mono Ico_subset_Icc_self).trans c.prefixAgrees,hi,?_⟩
  intro t ht
  rcases le_total t T with l | r
  · rw [left ⟨ht.1,l⟩]; exact c.incomingSpace t ⟨ht.1,l⟩
  · rw [right ⟨r,ht.2⟩]; exact space t ⟨r,ht.2⟩

section Horizons
variable {A E J Z : Type*} [Zero E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (Z) (law : A → ℝ → (ℝ → E) → Prop)
    (matchTail : A → (ℝ → E) → (ℝ → E) → Prop) (splice : (ℝ → E) → (ℝ → E) → ℝ → E)
    (trace rate : J → ℝ → E → ℝ) (energy : ℝ → E → ℝ) (spatial : ℝ → E → Prop)

def forwardOnly (u : ℝ → E) (t : ℝ) := if 0 ≤ t then u t else 0

def horizonContext : Context A (ℝ → E) where
  hit t a u := law a t u ∧ M3_2.prefixOn 0 t u = u
  restrict := M3_2.prefixOn 0
  globalSolution a U := (∀ t, 0 < t → law a t U) ∧ ∀ t < 0, U t = 0
  matchedPeriodicTail := matchTail
  glued x y := forwardOnly (splice x y)
  endpointRestart T _ u := Nonempty (RestartAt Z trace rate energy spatial T u)
  extension t u := ∃ T, T < t ∧ ExtendsAt trace rate energy spatial T t u

/-- Domain-independent assembly on a native time-local equation. Existence
of a cofinal family or a calibrated periodic crossing is specific to the datum. -/
theorem nativeHorizons [CompleteSpace Z]
    (restrictLaw : ∀ a s t u, 0 < s → s ≤ t → law a t u → law a s u)
    (localLaw : ∀ a s u v, 0 < s → law a s u → EqOn u v (Ico 0 s) → law a s v)
    (unique : ∀ a s u v, 0 < s → law a s u → law a s v → EqOn u v (Ico 0 s))
    (crossing : ∀ a x y, matchTail a x y → ∀ s, 0 < s → law a s (splice x y)) :
    conclusion (horizonContext Z law matchTail splice trace rate energy spatial) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a s t u v hs hst hu hv
    have same := unique a s v u hs (restrictLaw a s t v hs hst hv.1) hu.1
    change M3_2.prefixOn 0 s v = u
    rw [← hu.2]; funext r
    by_cases hr : r ∈ Ico 0 s
    · exact (if_pos hr).trans ((same hr).trans (if_pos hr).symm)
    · exact (if_neg hr).trans (if_neg hr).symm
  · intro a T u pos cofinal hits
    have agree (i j : ℕ) : EqOn (u i) (u j) (Ico 0 (min (T i) (T j))) := by
      have h := lt_min (pos i) (pos j)
      exact unique _ _ _ _ h (restrictLaw _ _ _ _ h (min_le_left ..) (hits i).1)
        (restrictLaw _ _ _ _ h (min_le_right ..) (hits j).1)
    obtain ⟨U,hu,hunique⟩ := M3_2.cofinalGluing (0:E) (law a) (restrictLaw a) (localLaw a)
      T u cofinal (fun n => (hits n).1) agree
    refine ⟨U,⟨⟨hu.1,hu.2.1⟩,?_⟩,?_⟩
    · intro n; change M3_2.prefixOn 0 (T n) U = u n
      rw [← (hits n).2]; funext r
      by_cases hr : r ∈ Ico 0 (T n)
      · exact (if_pos hr).trans ((hu.2.2 n hr).trans (if_pos hr).symm)
      · exact (if_neg hr).trans (if_neg hr).symm
    · rintro V ⟨hg,hr⟩
      apply hunique; refine ⟨hg.1,hg.2,?_⟩
      intro n r h
      exact (if_pos (c:=r ∈ Ico 0 (T n)) h).symm.trans (congrFun (hr n) r)
  · intro T a u _ ⟨ready⟩
    obtain ⟨t,ht,extended⟩ := restartBeyond ready
    exact ⟨t,ht,T,ht,extended⟩
  · intro a x y hm
    refine ⟨fun s hs => localLaw a s _ _ hs (crossing _ _ _ hm s hs)
      (fun r hr => (if_pos hr.1).symm),fun t ht => if_neg ht.not_ge⟩

end Horizons

#print axioms nativeHorizons
end
end AttackOnStokes.Bridges.M4_4
