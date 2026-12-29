import MaureyShifts
import MaureyCovariance
import Mathlib.Data.Fintype.Sigma

open scoped BigOperators

namespace Maurey

variable {G : Type*} [Fintype G]

/-- A list pays the same total mass to each group, and divides that mass
uniformly between its active sites. -/
noncomputable def groupSlotMass (n : G → ℕ) (s : (g : G) × Fin (n g)) : ℝ :=
  1 / ((Fintype.card G : ℝ) * n s.1)

theorem sum_groupSlotMass [Nonempty G] (n : G → ℕ) (hn : ∀ g, 0 < n g) :
    ∑ s : (g : G) × Fin (n g), groupSlotMass n s = 1 := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg (g : G) : (∑ j : Fin (n g), groupSlotMass n ⟨g, j⟩) =
      1 / (Fintype.card G : ℝ) := by
    have hng : (n g : ℝ) ≠ 0 := by exact_mod_cast (hn g).ne'
    simp only [groupSlotMass, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    field_simp [hc, hng]
  rw [Fintype.sum_sigma]
  simp_rw [hg]
  simp [nsmul_eq_mul, hc]

variable {Ω Ξ E : Type*} [Fintype Ω] [Fintype Ξ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The diagonal lower bound for actual group sizes and central site
indices. Both activation and total slot mass are proved from the data. -/
theorem quarter_le_mean_group_pairing [DecidableEq G] [Nonempty G]
    (n : G → ℕ) (hn : ∀ g, 0 < n g)
    (rows : ((g : G) × Fin (n g)) → SlotRow Ω E)
    (hmass : ∀ s, (rows s).mass = groupSlotMass n s)
    (offset : ((g : G) × Fin (n g)) → Ω → ℤ)
    (hoff : ∀ s, UniformOffsetMarginal (rows s).law (n s.1) (offset s))
    (hocc : ∀ s t, (rows s).occupied t = true ↔
      1 ≤ (s.2.val : ℤ) + 1 + offset s t ∧
        (s.2.val : ℤ) + 1 + offset s t ≤ (n s.1 : ℤ))
    (law : FiniteLaw Ξ) (sample : Ξ → ((g : G) × Fin (n g)) → ℝ)
    (hcov : IdentityCovariance law sample) :
    1 / 4 ≤ law.mean (fun t =>
      linearCombination (fun s => (rows s).dual) (sample t)
        (linearCombination (fun s => (rows s).primal) (sample t))) := by
  refine quarter_le_mean_slot_pairing rows (fun s => ?_) ?_ law sample hcov
  · have hs : s.2.val < n s.1 := s.2.isLt
    exact (rows s).half_le_activation_of_uniform_offsets
      (s := (s.2.val : ℤ) + 1) (by omega) (by omega) (offset s) (hoff s) (hocc s)
  · simpa only [hmass] using sum_groupSlotMass n hn

#print axioms sum_groupSlotMass
#print axioms quarter_le_mean_group_pairing

end Maurey
