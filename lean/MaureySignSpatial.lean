import MaureySignTests
import MaureySection5

open scoped BigOperators NNReal

namespace Maurey

variable {I K H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Restricted reference features on different slots are orthogonal when
their spatial supports are disjoint. Orthogonality eliminates the cross
terms pointwise, since every fair sign has square one. -/
theorem signed_norm_sq_eq_of_orthogonal (u : I → H)
    (horth : ∀ i k, i ≠ k → inner ℝ (u i) (u k) = 0) (t : I → Bool) :
    ‖linearCombination u (fairSign t)‖^2 = ∑ i, ‖u i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, linearCombination_apply]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq]
    cases h : t i <;> simp [fairSign, h]
  · intro k _ hki
    rw [horth k i hki]
    simp
  · simp

theorem spatialTest_apply_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (feature : V →ₗ[ℝ] H) (restrict : K → H →ₗ[ℝ] H)
    (allowed : Finset K) {alpha b : ℝ} (ha : 0 < alpha) (hb : 0 ≤ b) (v : V)
    (h : ∀ mask ∈ allowed, ‖restrict mask (feature v)‖ ≤ b) :
    spatialTest feature restrict allowed alpha v ≤ b / alpha := by
  change (↑(Real.toNNReal alpha⁻¹) : ℝ) *
    (allowed.sup (fun mask => (normSeminorm ℝ H).comp
      ((restrict mask).comp feature))) v ≤ b / alpha
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr ha.le), div_eq_mul_inv, mul_comm b]
  exact mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hb h) (inv_nonneg.mpr ha.le)

/-- The finite-mask spatial second moment with an orthogonal reference and
an error array. The reference has squared norm at most twice the mass of
the mask, independently of the signs. The error uses the full Hilbert
norm and its exact sign second moment. -/
theorem sign_spatial_second_le [DecidableEq I]
    (reference error : I → H) (restrict : K → H →ₗ[ℝ] H)
    (allowed : Finset K) (mass : K → I → ℝ)
    {alpha s : ℝ} (ha : 0 < alpha) (hs : 0 ≤ s)
    (hcontraction : ∀ mask ∈ allowed, ∀ x, ‖restrict mask x‖ ≤ ‖x‖)
    (horth : ∀ mask ∈ allowed, ∀ i k, i ≠ k →
      inner ℝ (restrict mask (reference i)) (restrict mask (reference k)) = 0)
    (hslot : ∀ mask ∈ allowed, ∀ i, ‖restrict mask (reference i)‖^2 ≤ 2 * mass mask i)
    (hmass : ∀ mask ∈ allowed, ∑ i, mass mask i ≤ s) :
    (FiniteLaw.uniform (I → Bool)).mean (fun t =>
      (spatialTest (linearCombination (fun i => reference i + error i))
        restrict allowed alpha (fairSign t))^2) ≤
      (4 * s + 2 * ∑ i, ‖error i‖^2) / alpha^2 := by
  let law := FiniteLaw.uniform (I → Bool)
  let err : (I → Bool) → H := fun t => linearCombination error (fairSign t)
  have he (t : I → Bool) (mask : K) :
      restrict mask (linearCombination (fun i => reference i + error i) (fairSign t)) =
      linearCombination (fun i => restrict mask (reference i)) (fairSign t) +
        restrict mask (err t) := by
    simp only [err, linearCombination_apply, smul_add, Finset.sum_add_distrib, map_add,
      map_sum, map_smul]
  have hpoint (t : I → Bool) :
      (spatialTest (linearCombination (fun i => reference i + error i))
        restrict allowed alpha (fairSign t))^2 ≤ (4 * s + 2 * ‖err t‖^2) / alpha^2 := by
    have hu : 0 ≤ 4 * s + 2 * ‖err t‖^2 := by positivity
    have hbound := spatialTest_apply_le (linearCombination (fun i => reference i + error i))
      restrict allowed ha (Real.sqrt_nonneg (4 * s + 2 * ‖err t‖^2)) (fairSign t) ?_
    · exact (pow_le_pow_left₀ (apply_nonneg _ _) hbound 2).trans_eq (by
        rw [div_pow, Real.sq_sqrt hu])
    · intro mask hm
      rw [he t mask]
      set x := linearCombination (fun i => restrict mask (reference i)) (fairSign t)
      have hx : ‖x‖^2 ≤ 2 * s := by
        rw [show ‖x‖^2 = ∑ i, ‖restrict mask (reference i)‖^2 from
          signed_norm_sq_eq_of_orthogonal _ (horth mask hm) t]
        calc
          _ ≤ ∑ i, 2 * mass mask i := Finset.sum_le_sum fun i _ => hslot mask hm i
          _ ≤ 2 * s := by rw [← Finset.mul_sum]; linarith [hmass mask hm]
      have htri := norm_add_le x (restrict mask (err t))
      have hc := hcontraction mask hm (err t)
      refine (htri.trans (add_le_add le_rfl hc)).trans (Real.le_sqrt_of_sq_le ?_)
      nlinarith [sq_nonneg (‖x‖ - ‖err t‖)]
  have hemean : law.mean (fun t => ‖err t‖^2) = ∑ i, ‖error i‖^2 :=
    mean_norm_sq_eq_sum law fairSign fair_sign_covariance error
  calc
    _ ≤ law.mean (fun t => (4 * s + 2 * ‖err t‖^2) / alpha^2) :=
      law.mean_mono hpoint
    _ = (4 * s + 2 * law.mean (fun t => ‖err t‖^2)) / alpha^2 := by
      change (∑ t, law.weight t * ((4 * s + 2 * ‖err t‖^2) / alpha^2)) =
        (4 * s + 2 * ∑ t, law.weight t * ‖err t‖^2) / alpha^2
      calc
        _ = ((∑ t, law.weight t * (4 * s)) +
            ∑ t, 2 * (law.weight t * ‖err t‖^2)) / alpha^2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t _
          ring
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, law.total, one_mul]
    _ = _ := by rw [hemean]

omit [InnerProductSpace ℝ H] in
/-- A uniform per-slot error bound and an outer first-moment estimate
control the outer sum of squared Hilbert errors. The number of slots
can vary with the first list. -/
theorem mean_sum_sq_error_le {L : Type*} [Fintype L] (law : FiniteLaw L)
    (dim : L → ℕ) (error : (s : L) → Fin (dim s) → H) {C rho : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s i, ‖error s i‖ ≤ C)
    (hmean : law.mean (fun s => ∑ i, ‖error s i‖) ≤ rho) :
    law.mean (fun s => ∑ i, ‖error s i‖^2) ≤ C * rho := by
  calc
    _ ≤ law.mean (fun s => C * ∑ i, ‖error s i‖) := by
      apply law.mean_mono
      intro s
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hbound s i) (norm_nonneg _)
    _ = C * law.mean (fun s => ∑ i, ‖error s i‖) := by
      simp only [FiniteLaw.mean, Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean hC

#print axioms signed_norm_sq_eq_of_orthogonal
#print axioms sign_spatial_second_le
#print axioms mean_sum_sq_error_le

end Maurey
