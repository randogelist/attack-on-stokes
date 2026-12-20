import FRONTIER_PRIME.SplittingCriterion.Inject
import FRONTIER_PRIME.SplittingCriterion.PrimeImage

/-! Compare two lifts of a binomial root. An equality of kernels allows
a natural residue representative to be transferred from one map to the
other, even when the common residue field is larger than the prime field. -/

namespace FrontierPrime.SC
set_option autoImplicit false

theorem kernel_transfer {R F : Type} [CommRing R] [Field F] (u v : R →+* F)
    (he : RingHom.ker u = RingHom.ker v) (a : R) {t : ℕ} (ht : u a = (t : F)) :
    v a = (t : F) := by
  have ha : a - (t : R) ∈ RingHom.ker u := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ht, sub_self]
  rw [he, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at ha
  exact ha

private theorem cast_unit {q k : ℕ} {F : Type} [Field F] [CharP F q]
    (hk : 0 < k) (hkq : k < q) : (k : F) ≠ 0 := by
  intro h
  exact hkq.not_ge (Nat.le_of_dvd hk ((CharP.cast_eq_zero_iff F q k).mp h))

/-- On the integral roots of a split binomial, the kernel of the reduced
map already determines the image before reduction. -/
theorem compare_root {R F : Type} [CommRing R] [IsDomain R] [Field F]
    {q k d : ℕ} [Fact q.Prime] [CharP F q] (f : R →+* F)
    (s t : R →+* R) (he : RingHom.ker (f.comp s) = RingHom.ker (f.comp t))
    (hk : 0 < k) (hkq : k < q) (hd : 0 < d) (hdq : d < q)
    (hs : (Polynomial.X ^ k - Polynomial.C (d : ZMod q) : Polynomial (ZMod q)).Splits)
    (a : R) (ha : a ^ k = (d : R)) : s a = t a := by
  have hsa : s a ^ k = (d : R) := by rw [← map_pow, ha, map_natCast]
  have hta : t a ^ k = (d : R) := by rw [← map_pow, ha, map_natCast]
  have hsaf : f (s a) ^ k = (d : F) := by rw [← map_pow, hsa, map_natCast]
  have hne : f (s a) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hk.ne'] at hsaf
    exact (cast_unit (F := F) hd hdq) hsaf.symm
  obtain ⟨r, hr⟩ := residue_nat hk hs (f (s a)) hsaf
  have ht : f (t a) = (r : F) := kernel_transfer (f.comp s) (f.comp t) he a hr
  exact lift_unique f (cast_unit (F := F) hk hkq) hne (hsa.trans hta.symm)
    (hr.trans ht.symm)

end FrontierPrime.SC
