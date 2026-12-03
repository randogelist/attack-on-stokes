import MeasuremanPeriodicEnergy

/-! Propagation of polynomial Fourier moments uses one differentiated velocity
factor. Splitting the polynomial weight between the two input frequencies
keeps the high moment linear after parabolic absorption. -/
namespace PriorityBase.TransverseMoments
open ModifiedNSE ModifiedNSE.Wiener Measureman ModifiedNSE.LatticeMoments
noncomputable section
variable {d : ℕ}

private theorem weight_split (s : ℕ) (p q : Mode d) :
    wienerWeight s (p+q) ≤ 2^s * (wienerWeight s p + wienerWeight s q) := by
  let len (k : Mode d) := ∑ j : Fin d, |(k j : ℝ)|
  have nn (k) : 0 ≤ len k := Finset.sum_nonneg fun j _ => abs_nonneg _
  have tri : len (p+q) ≤ len p + len q := by
    unfold len
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by simpa using abs_add_le (p j : ℝ) (q j : ℝ)
  have both (k : Mode d) (hp : len p ≤ len k) (hq : len q ≤ len k) :
      wienerWeight s (p+q) ≤ 2^s * wienerWeight s k := by
    change (1+len (p+q))^s ≤ 2^s * (1+len k)^s
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [nn (p+q)]) (by linarith) _
  rcases le_total (len p) (len q) with h | h
  · exact (both q h le_rfl).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (weight_nonneg s p)) (by positivity))
  · exact (both p le_rfl h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (weight_nonneg s q)) (by positivity))

private theorem angular_nonneg (k : Mode d) : 0 ≤ torusAngularFrequency k := by
  unfold torusAngularFrequency
  positivity

private theorem angular_sq (k : Mode d) : (torusAngularFrequency k)^2 = eigenvalue k := by
  have nn : 0 ≤ latticeSq k := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  simp [torusAngularFrequency,eigenvalue,mul_pow,Real.sq_sqrt (show 0 ≤ (latticeSq k : ℝ) by exact_mod_cast nn)]

theorem transport_bound (N : ℕ) (v : Coeff d) (k : Mode d) :
    (∑ i, ‖lerayMode k (transportMode N v k) i‖) ≤ C d *
      ∑ p ∈ unitModes d N, mass v p * (torusAngularFrequency (k-p)*mass v (k-p)) := by
  have dot (p : Mode d) : ‖∑ j, v p j * ((k j-p j : ℤ):ℂ)‖ ≤
      mass v p * Real.sqrt (latticeSq (k-p) : ℝ) := by
    apply (norm_sum_le _ _).trans
    unfold mass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_intCast]
    have h : ((k-p) j)^2 ≤ latticeSq (k-p) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ((k-p) i)) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (by exact_mod_cast h)) (norm_nonneg _)
  have comp (p : Mode d) (i : Fin d) :
      ‖(∑ j, v p j * ((k j-p j : ℤ):ℂ)) * ((2*Real.pi : ℝ) : ℂ) * Complex.I * v (k-p) i‖ ≤
        mass v p * (torusAngularFrequency (k-p) * ‖v (k-p) i‖) := by
    simp only [norm_mul,Complex.norm_I, mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    calc
      _ ≤ (mass v p * Real.sqrt (latticeSq (k-p) : ℝ)) * (2*Real.pi) * ‖v (k-p) i‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (dot p) (by positivity)) (norm_nonneg _)
      _ = _ := by unfold torusAngularFrequency; ring
  apply (leray_mass_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (C_pos d).le
  calc
    _ ≤ ∑ i, ∑ p ∈ unitModes d N, mass v p * (torusAngularFrequency (k-p) * ‖v (k-p) i‖) :=
      Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => comp p i)
    _ = _ := by rw [Finset.sum_comm]; simp only [mass,Finset.mul_sum]

theorem convolution_le (S : Finset (Mode d)) (f g : Mode d → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ q, 0 ≤ g q) (support : ∀ q ∉ S, g q = 0) :
    (∑ k ∈ S, ∑ p ∈ S, f p * g (k-p)) ≤ (∑ p ∈ S, f p) * ∑ q ∈ S, g q := by
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hf p)
  classical
  let R := S.image (fun k => k-p)
  have e : ∑ k ∈ R, g k = ∑ k ∈ S, g (k-p) := Finset.sum_image fun _ _ _ _ h => sub_left_inj.mp h
  rw [← e]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (s := R) (t := R∪S) Finset.subset_union_left
    (fun q _ _ => hg q)).trans_eq (Finset.sum_subset Finset.subset_union_right (fun q _ => support q)).symm

/-- Each polynomial weighted nonlinearity is linear in its high moment and
the geometric mean of that moment with its own Laplacian dissipation. -/
theorem forcing_le (s N : ℕ) (v : Coeff d) (supp : ∀ k ∉ unitModes d N, ∀ i, v k i = 0) :
    let w := wienerWeight (d := d) s
    (∑ k ∈ unitModes d N, w k * ∑ i, ‖lerayMode k (transportMode N v k) i‖) ≤
      (C d * 2^s) * (X N w v * periodicDissipation N v +
        periodicMass N v * Real.sqrt (X N w v * Y N w v)) := by
  intro w
  let S := unitModes d N
  let A := mass v
  let M (k) := w k * A k
  let G (k) := torusAngularFrequency k * A k
  let Z (k) := w k * G k
  have hA := mass_nonneg v
  have hM (k) : 0 ≤ M k := mul_nonneg (weight_nonneg s k) (hA k)
  have hG (k) : 0 ≤ G k := mul_nonneg (angular_nonneg k) (hA k)
  have hZ (k) : 0 ≤ Z k := mul_nonneg (weight_nonneg s k) (hG k)
  have off (q) (hq : q ∉ S) : A q = 0 := by simp [A,mass,supp q hq]
  have grad : ∑ k ∈ S, Z k ≤ Real.sqrt (X N w v * Y N w v) := by
    apply Real.le_sqrt_of_sq_le
    unfold X Y
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => hM k)
      (fun k _ => mul_nonneg (mul_nonneg (weight_nonneg s k) (eigenvalue_nonneg k)) (hA k))
    intro k _
    dsimp only [Z,G,M,A]
    rw [← angular_sq]
    exact le_of_eq (by ring)
  have per (k : Mode d) :
      w k * ∑ i, ‖lerayMode k (transportMode N v k) i‖ ≤
      (C d * 2^s) * (∑ p ∈ S, (M p * G (k-p) + A p * Z (k-p))) := by
    apply (mul_le_mul_of_nonneg_left (transport_bound N v k) (weight_nonneg s k)).trans
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have wbound := weight_split s p (k-p)
    rw [show p + (k-p) = k by abel] at wbound
    calc
      _ = C d * (A p * G (k-p)) * w k := by dsimp [A,G]; ring
      _ ≤ C d * (A p * G (k-p)) * (2^s * (w p+w (k-p))) :=
        mul_le_mul_of_nonneg_left wbound (mul_nonneg (C_pos d).le (mul_nonneg (hA p) (hG _)))
      _ = _ := by dsimp [M,Z]; ring
  apply (Finset.sum_le_sum (s := S) (fun k _ => per k)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (C_pos d).le (by positivity))
  simp_rw [Finset.sum_add_distrib]
  exact add_le_add (convolution_le S M G hM hG (fun q hq => by simp [G,off q hq]))
    ((convolution_le S A Z hA hZ (fun q hq => by simp [Z,G,off q hq])).trans
      (mul_le_mul_of_nonneg_left grad (Finset.sum_nonneg (fun k _ => hA k))))

end
end PriorityBase.TransverseMoments
