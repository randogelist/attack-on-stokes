import QQRH_PartB.Spine.TermCertificate
import QQRH_PartB.Spine.Atan
import QQRH_PartB.Spine.Log
import QQRH_PartB.Spine.ExpPoint
import QQRH_PartB.Spine.Sqrt
import QQRH_PartB.Spine.Square

namespace QQRHPrimeRootArithmetic.PartB
noncomputable section

namespace Enclosure

theorem piTracks : Tracks (fun l => some (piBounds l)) Real.pi := by
  have ha := atanTracks (1/5) (by norm_num) (by norm_num)
  have hb := atanTracks (1/239) (by norm_num) (by norm_num)
  have hh := ((pointTracks 16).mul ha).sub ((pointTracks 4).mul hb)
  simp only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, machinIdentity] at hh
  exact hh

theorem mainTracks (t y : ℚ) :
    Tracks (mainTerm t y) (Real.exp ((y : ℝ) / 2 + (t : ℝ) / 4)) := by
  change Tracks (fun l => expPoint l (y / 2 + t / 4))
    (Real.exp ((y : ℝ) / 2 + (t : ℝ) / 4))
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using
    expPointTracks (y / 2 + t / 4)

theorem primeTracks (t y : ℚ) (ht : 0 < t) (p : ℕ) (hp : 2 ≤ p) :
    Tracks (primeTerm t y p)
      (Real.log p * Real.exp (-((Real.log p - (y : ℝ)) ^ 2) / (4 * (t : ℝ))) /
        Real.sqrt (4 * Real.pi * (t : ℝ) * p)) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog := logTracks p hp
  let exponent := fun l =>
    divide (neg (square (sub (logBounds l p) (point y)))) (point (4 * t))
  have he : Tracks exponent (-((Real.log p - (y : ℝ)) ^ 2) / (4 * (t : ℝ))) := by
    have h := (hlog.sub (pointTracks y)).square.neg.div
      (pointTracks (4 * t)) (by positivity)
    simp only [Rat.cast_mul, Rat.cast_ofNat] at h
    exact h
  let rad := fun l =>
    mul (mul (mul (point 4) (piBounds l)) (point t)) (point (p : ℚ))
  have hr : Tracks (fun l => some (rad l)) (4 * Real.pi * (t : ℝ) * p) := by
    have h := (((pointTracks 4).mul piTracks).mul (pointTracks t)).mul (pointTracks (p : ℚ))
    simp only [Rat.cast_ofNat, Rat.cast_natCast] at h
    exact h
  have hd : Tracks (fun l => sqrtBounds l (rad l))
      (Real.sqrt (4 * Real.pi * (t : ℝ) * p)) :=
    hr.sqrt (by positivity)
  have h := (hlog.mul he.exp).div hd (by positivity)
  -- Reassociate the two partial computations. The first can fail before
  -- a Gaussian interval is available, the second before the final division.
  let combine : ℕ → Option Bounds := fun l =>
    (((exponent l).bind (expBounds l)).bind
      (fun g => some (mul (logBounds l p) g))).bind
      (fun num => (sqrtBounds l (rad l)).bind (divide num))
  have eq : primeTerm t y p = combine := by
    funext l
    change (exponent l).bind (fun z =>
      (expBounds l z).bind (fun g =>
        (sqrtBounds l (rad l)).bind (divide (mul (logBounds l p) g)))) = combine l
    unfold combine
    cases exponent l with
    | none => rfl
    | some a =>
      change (expBounds l a).bind (fun g =>
        (sqrtBounds l (rad l)).bind (divide (mul (logBounds l p) g))) =
        ((expBounds l a).bind (fun g => some (mul (logBounds l p) g))).bind
          (fun num => (sqrtBounds l (rad l)).bind (divide num))
      cases expBounds l a <;> rfl
  rw [eq]
  exact h

end Enclosure

theorem termEnclosures : TermEnclosures :=
  ⟨fun t y _ => Enclosure.mainTracks t y, Enclosure.primeTracks⟩

theorem termRounding : TermRounding := termRounding_of_enclosures termEnclosures

end
end QQRHPrimeRootArithmetic.PartB
