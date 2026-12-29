import MaureyCovariance

open scoped BigOperators

namespace Maurey

namespace FiniteLaw

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] (law : FiniteLaw Ω)

/-- Variance computed from the actual finite weighted law. -/
noncomputable def variance (f : Ω → ℝ) : ℝ :=
  law.mean (fun t => (f t - law.mean f)^2)

theorem variance_eq (f : Ω → ℝ) :
    law.variance f = law.mean (fun t => (f t)^2) - (law.mean f)^2 := by
  let m := law.mean f
  change (∑ t, law.weight t * (f t - m)^2) = (∑ t, law.weight t * (f t)^2) - m^2
  calc
    _ = ∑ t, (law.weight t * (f t)^2 - (2 * m) * (law.weight t * f t) +
        m^2 * law.weight t) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        law.total, show (∑ t, law.weight t * f t) = m from rfl]
      ring

/-- A first-list mean below 1/400 and a variance bound of four times its
square suffice for the second-moment input of Section 8.4. The variance
estimate itself is an assumption. -/
theorem second_lt_one_of_mean_and_variance (f : Ω → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hmean : law.mean f < 1 / 400) (hvar : law.variance f ≤ 4 * (law.mean f)^2) :
    law.mean (fun t => (f t)^2) < 1 := by
  rw [variance_eq] at hvar
  have hsq := pow_le_pow_left₀ (law.mean_nonneg hf) hmean.le 2
  nlinarith

/-- Averaging over the first list produces one fixed list with the desired
bound. The conditional law for the coefficients may depend on that list. -/
theorem exists_list_with_small_mean (inner : Ω → FiniteLaw Ξ) (f : Ω → Ξ → ℝ)
    {r : ℝ} (h : law.mean (fun s => (inner s).mean (f s)) < r) :
    ∃ s, (inner s).mean (f s) < r := by
  by_contra! hn
  have hle : law.mean (fun _ => r) ≤ law.mean (fun s => (inner s).mean (f s)) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hn s) (law.nonneg s)
  rw [mean_const] at hle
  exact (not_lt_of_ge hle) h

end FiniteLaw

variable {Ω Ξ E : Type*} [Fintype Ω] [Fintype Ξ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supply both scalar moment inputs from checked upstream deductions:
the pairing trace from the slots and the small second moment from a
first moment and variance bound. -/
noncomputable def MomentTrial.ofSlotRowsAndVariance {d : ℕ} (rows : Fin d → SlotRow Ω E)
    (law : FiniteLaw Ξ) (sample : Ξ → Fin d → ℝ)
    (hcov : IdentityCovariance law sample)
    (hactive : ∀ i, (1 / 2 : ℝ) ≤ (rows i).activation)
    (hmass : ∑ i, (rows i).mass = 1)
    (D : Seminorm ℝ (Fin d → ℝ)) (A : ℝ)
    (hP : ∀ v, ‖linearCombination (fun i => (rows i).primal) v‖ ≤ A * D v)
    (hQ : ∀ v, ‖linearCombination (fun i => (rows i).dual) v‖ ≤ A * D v)
    (hmean : law.mean (fun t => D (sample t)) < 1 / 400)
    (hvar : law.variance (fun t => D (sample t)) ≤
      4 * (law.mean (fun t => D (sample t)))^2) : MomentTrial E A :=
  MomentTrial.ofSlotRows rows law sample hcov hactive hmass D A hP hQ
    (law.second_lt_one_of_mean_and_variance _ (fun t => apply_nonneg D (sample t)) hmean hvar)

#print axioms FiniteLaw.variance_eq
#print axioms FiniteLaw.second_lt_one_of_mean_and_variance
#print axioms FiniteLaw.exists_list_with_small_mean
#print axioms MomentTrial.ofSlotRowsAndVariance

end Maurey
