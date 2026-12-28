import Ramanujanse.T3Liouville.Converse.Spine.Gap

/-! A native reduction at one fixed viscosity. A different datum may
be selected at the second endpoint. No lifting hypothesis is used here. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open MethbokeAddon.WeakFouriermanB AttackOnStokes.XRegular
open QuasiFeffermanB
open scoped ENNReal

namespace T3Liouville.Converse

variable (ν : ℝ) (hν : 0 < ν)

def FixedDrop : Prop :=
  ∃ (a : SmoothDatum) (T : ℝ), 0 < T ∧ DropEscape ν hν a (fun _ => T)

def LossDrop : Prop :=
  ∃ (a : SmoothDatum) (r γ : ℝ), 0 < r ∧ 0 < γ ∧
    DropEscape ν hν a (lossTime ν hν a r γ)

theorem nonregular_iff_drop (a : SmoothDatum) :
    ¬ Regular3 ν a.val ↔ ∃ T : ℝ, 0 < T ∧ DropEscape ν hν a (fun _ => T) := by
  obtain ⟨τ, u, p, F⟩ :=
    smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  constructor
  · intro hn
    have hfin : τ ≠ ⊤ := fun ht =>
      hn ((regular3_iff_lifetime_top ν hν a.val u p τ F).mpr ht)
    let T := τ.toReal + 1
    have ht : 0 < T := by dsimp [T]; positivity
    have hl : τ ≤ ENNReal.ofReal T := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hfin).symm
        _ ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    refine ⟨T, ht, (drop_iff_payment ν hν a (fun _ => T) (fun _ => ht.le)).mpr ?_⟩
    exact paid_escape_of_late ν hν a F ht.le hl
  · rintro ⟨T, ht, hd⟩ hreg
    have htop := (regular3_iff_lifetime_top ν hν a.val u p τ F).mp hreg
    have hbefore : ENNReal.ofReal T < τ := by
      rw [htop]
      exact ENNReal.ofReal_lt_top
    have hb := (T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν a u p τ F T ht.le).mpr hbefore
    let B := ⨆ n, action (torusDensity ν hν a) T n
    have hlim := (drop_iff_payment ν hν a (fun _ => T) (fun _ => ht.le)).mp hd
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_atTop B.toReal)).exists
    have hle : action (torusDensity ν hν a) T n ≤ B :=
      le_iSup (fun k => action (torusDensity ν hν a) T k) n
    exact (not_le_of_gt hn) (ENNReal.toReal_mono hb.ne hle)

theorem not_cx_iff_fixed :
    ¬ CX_LIOUVILLE ν ↔ FixedDrop ν hν := by
  rw [CX_LIOUVILLE_IFF_NSE_B_NATIVE hν]
  constructor
  · intro hn
    by_contra hnone
    apply hn
    intro x hx
    let a : SmoothDatum := ⟨x, hx⟩
    change Regular3 ν a.val
    by_contra hbad
    exact hnone ⟨a, (nonregular_iff_drop ν hν a).mp hbad⟩
  · rintro ⟨a, T, ht, hd⟩ hall
    exact (nonregular_iff_drop ν hν a).mpr ⟨T, ht, hd⟩ (hall a.val a.property)

theorem stopped_iff_drop (a : SmoothDatum) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) :
    (∃ R : ℕ → ℝ, StoppedForDatum ν hν a r γ R) ↔
      DropEscape ν hν a (lossTime ν hν a r γ) :=
  (stopped_iff_loss_payment ν hν a r γ hr hγ).trans
    (drop_iff_payment ν hν a _ (fun n => (loss_window ν hν a r γ hr hγ n).1)).symm

theorem scb_iff_loss :
    StoppedCommutatorBound ν ↔ LossDrop ν hν := by
  constructor
  · rintro ⟨_, a, r, γ, R, h⟩
    exact ⟨a, r, γ, h.1, h.2.1, (stopped_iff_drop ν hν a r γ h.1 h.2.1).mp ⟨R, h⟩⟩
  · rintro ⟨a, r, γ, hr, hγ, hd⟩
    obtain ⟨R, he⟩ := (stopped_iff_drop ν hν a r γ hr hγ).mpr hd
    exact ⟨hν, a, r, γ, R, he⟩

theorem loss_to_fixed : LossDrop ν hν → FixedDrop ν hν := by
  rintro ⟨a, r, γ, hr, hγ, hd⟩
  have ht := fun n => loss_window ν hν a r γ hr hγ n
  have ht0 : 0 < (1 : ℝ) / γ := one_div_pos.mpr hγ
  refine ⟨a, 1 / γ, ht0, (drop_iff_payment ν hν a (fun _ => 1 / γ)
    (fun _ => ht0.le)).mpr ?_⟩
  have hx := (drop_iff_payment ν hν a _ (fun n => (ht n).1)).mp hd
  exact tendsto_atTop_mono (fun n => paid_mono ν hν a n (ht n).2.1.le ht0.le) hx

end T3Liouville.Converse
end
