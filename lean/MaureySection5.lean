import MaureyShifts
import MaureyVariance
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped BigOperators

namespace Maurey

variable {Ω Ξ I E H : Type*} [Fintype Ω] [Fintype Ξ] [Fintype I]
  [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace SlotRow

/-- State the local optimization input in its diagonal form g(a • w) = p.
Division by the positive coefficient gives the reciprocal relation. -/
def ofSelfMass (law : FiniteLaw Ω) (occupied : Ω → Bool) (p : ℝ) (hp : 0 ≤ p)
    (w : E) (a : Ω → ℝ) (ha : ∀ t, occupied t = true → 0 < a t)
    (g : Ω → E →L[ℝ] ℝ)
    (hself : ∀ t, occupied t = true → g t (a t • w) = p) : SlotRow Ω E where
  law := law
  occupied := occupied
  mass := p
  mass_nonneg := hp
  direction := w
  coefficient := a
  coefficient_pos := ha
  functional := g
  evaluation := by
    intro t ht
    apply (eq_div_iff (ha t ht).ne').mpr
    simpa only [map_smul, smul_eq_mul, mul_comm] using hself t ht

/-- The expected Hilbert feature, with inactive outcomes zeroed. -/
noncomputable def featureMean (r : SlotRow Ω E) (feature : Ω → H) : H :=
  ∑ t ∈ r.events, r.law.weight t • feature t

/-- Averaging the feature cannot exceed the occupied square-norm bound.
Only the occupied outcomes need satisfy that bound. -/
theorem featureMean_sq_le_mass (r : SlotRow Ω E) (feature : Ω → H)
    (hfeature : ∀ t ∈ r.events, ‖feature t‖^2 ≤ r.mass) :
    ‖r.featureMean feature‖^2 ≤ r.mass := by
  have hb : ∑ t ∈ r.events, r.law.weight t ≤ 1 := by
    rw [← r.law.total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun t _ _ => r.law.nonneg t)
  have hn : ‖r.featureMean feature‖ ≤ Real.sqrt r.mass := by
    calc
      _ ≤ ∑ t ∈ r.events, ‖r.law.weight t • feature t‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ r.events, r.law.weight t * Real.sqrt r.mass := by
        apply Finset.sum_le_sum
        intro t ht
        rw [norm_smul, Real.norm_of_nonneg (r.law.nonneg t)]
        exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hfeature t ht))
          (r.law.nonneg t)
      _ = (∑ t ∈ r.events, r.law.weight t) * Real.sqrt r.mass := by
        rw [Finset.sum_mul]
      _ ≤ Real.sqrt r.mass := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt r.mass_nonneg)

end SlotRow

private noncomputable def realInnerFunctional (u : H) : H →L[ℝ] ℝ :=
  (show H →ₗ[ℝ] ℝ from
    { toFun := fun v => inner ℝ u v
      map_add' := fun x y => inner_add_right u x y
      map_smul' := fun r x => by simp [real_inner_smul_right, smul_eq_mul] }).mkContinuous
    ‖u‖ (fun v => by
      change ‖inner ℝ u v‖ ≤ ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm u v)

private theorem realInnerFunctional_apply (u v : H) :
    realInnerFunctional u v = inner ℝ u v := rfl

/-- The same covariance identity gives the Hilbert second moment. -/
theorem mean_norm_sq_eq_sum (law : FiniteLaw Ξ) (sample : Ξ → I → ℝ)
    (hcov : IdentityCovariance law sample) (u : I → H) :
    law.mean (fun t => ‖linearCombination u (sample t)‖^2) = ∑ i, ‖u i‖^2 := by
  have hpoint (v : I → ℝ) :
      linearCombination (fun i => realInnerFunctional (u i)) v
          (linearCombination u v) = ‖linearCombination u v‖^2 := by
    let x := linearCombination u v
    change linearCombination (fun i => realInnerFunctional (u i)) v x = ‖x‖^2
    rw [← real_inner_self_eq_norm_sq x]
    change linearCombination (fun i => realInnerFunctional (u i)) v x =
      inner ℝ (linearCombination u v) x
    simp only [linearCombination_apply, sum_apply, smul_apply, smul_eq_mul,
      realInnerFunctional_apply, sum_inner, real_inner_smul_left]
  simpa only [hpoint, realInnerFunctional_apply, real_inner_self_eq_norm_sq] using
    (mean_pairing_eq_trace law sample hcov u (fun i => realInnerFunctional (u i)))

/-- The feature part of Section 5's signed second-moment estimate. -/
theorem mean_feature_sq_le_one (rows : I → SlotRow Ω E) (feature : I → Ω → H)
    (hfeature : ∀ i t, t ∈ (rows i).events → ‖feature i t‖^2 ≤ (rows i).mass)
    (hmass : ∑ i, (rows i).mass = 1)
    (law : FiniteLaw Ξ) (sample : Ξ → I → ℝ) (hcov : IdentityCovariance law sample) :
    law.mean (fun t => ‖linearCombination
      (fun i => (rows i).featureMean (feature i)) (sample t)‖^2) ≤ 1 := by
  rw [mean_norm_sq_eq_sum law sample hcov, ← hmass]
  exact Finset.sum_le_sum fun i _ => (rows i).featureMean_sq_le_mass (feature i) (hfeature i)

omit [DecidableEq I] in
/-- The averaged primal map takes values in the trial subspace whenever
the fixed site directions do. -/
theorem linearCombination_primal_mem (rows : I → SlotRow Ω E) (M : Submodule ℝ E)
    (hdir : ∀ i, (rows i).direction ∈ M) (v : I → ℝ) :
    linearCombination (fun i => (rows i).primal) v ∈ M := by
  rw [linearCombination_apply]
  exact Submodule.sum_mem M fun i _ =>
    M.smul_mem _ (M.smul_mem _ (hdir i))

/-- The fixed-list entry point with genuine uniform shift marginals.
The activation lower bound and both scalar trial moments are derived. -/
noncomputable def MomentTrial.ofShiftedRowsAndVariance {d : ℕ}
    (rows : Fin d → SlotRow Ω E) (law : FiniteLaw Ξ) (sample : Ξ → Fin d → ℝ)
    (hcov : IdentityCovariance law sample) (n : Fin d → ℕ) (s : Fin d → ℤ)
    (offset : Fin d → Ω → ℤ)
    (hsite : ∀ i, 1 ≤ s i ∧ s i ≤ (n i : ℤ))
    (hoff : ∀ i, UniformOffsetMarginal (rows i).law (n i) (offset i))
    (hocc : ∀ i t, (rows i).occupied t = true ↔
      1 ≤ s i + offset i t ∧ s i + offset i t ≤ (n i : ℤ))
    (hmass : ∑ i, (rows i).mass = 1)
    (D : Seminorm ℝ (Fin d → ℝ)) (A : ℝ)
    (hP : ∀ v, ‖linearCombination (fun i => (rows i).primal) v‖ ≤ A * D v)
    (hQ : ∀ v, ‖linearCombination (fun i => (rows i).dual) v‖ ≤ A * D v)
    (hmean : law.mean (fun t => D (sample t)) < 1 / 400)
    (hvar : law.variance (fun t => D (sample t)) ≤
      4 * (law.mean (fun t => D (sample t)))^2) : MomentTrial E A :=
  MomentTrial.ofSlotRowsAndVariance rows law sample hcov
    (fun i => (rows i).half_le_activation_of_uniform_offsets
      (hsite i).1 (hsite i).2 (offset i) (hoff i) (hocc i))
    hmass D A hP hQ hmean hvar

#print axioms SlotRow.ofSelfMass
#print axioms mean_feature_sq_le_one
#print axioms linearCombination_primal_mem
#print axioms MomentTrial.ofShiftedRowsAndVariance

end Maurey
