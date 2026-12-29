import MaureyLogOptimizer
import MaureySlotPairing
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

open scoped BigOperators

namespace Maurey

variable {I E D : Type*} [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Z : Submodule ℝ D}

/-- The ambient array space, its subspace of arrays with entries in D and
inactive entries zero, and its quotient coordinate and insertion maps. -/
structure QuotientSlotModel (I E D : Type*) [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (Z : Submodule ℝ D) where
  arrays : Submodule ℝ E
  coord : I → arrays →ₗ[ℝ] (D ⧸ Z)
  insert : I → D →L[ℝ] E
  insert_mem : ∀ i x, insert i x ∈ arrays
  insert_coord : ∀ i k x, coord k ⟨insert i x, insert_mem i x⟩ =
    if k = i then Z.mkQ x else 0

namespace QuotientSlotModel

variable (A : QuotientSlotModel I E D Z) (w : I → D ⧸ Z)

/-- Signed feasibility means each quotient coordinate lies on its prescribed
line. Positivity is imposed only in the optimization objective. -/
def signed : Submodule ℝ A.arrays :=
  ⨅ i, (ℝ ∙ w i).comap (A.coord i)

private def coordOnSigned (i : I) : A.signed w →ₗ[ℝ] ℝ ∙ w i :=
  ((A.coord i).domRestrict (A.signed w)).codRestrict (ℝ ∙ w i) fun x =>
    (Submodule.mem_iInf _).mp x.property i

/-- Linear coordinates on the prescribed quotient lines. -/
noncomputable def coefficients (hw : ∀ i, w i ≠ 0) : A.signed w →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => (LinearEquiv.coord ℝ (D ⧸ Z) (w i) (hw i)).toLinearMap.comp
    (A.coordOnSigned w i)

theorem coord_eq_coefficient_smul (hw : ∀ i, w i ≠ 0) (v : A.signed w) (i : I) :
    A.coord i v = A.coefficients w hw v i • w i :=
  (LinearEquiv.coord_apply_smul ℝ (D ⧸ Z) (w i) (hw i) (A.coordOnSigned w i v)).symm

private def signedInsert (i : I) (x : D) (b : ℝ) (hx : Z.mkQ x = b • w i) : A.signed w := by
  refine ⟨⟨A.insert i x, A.insert_mem i x⟩, (Submodule.mem_iInf _).mpr fun k => ?_⟩
  change A.coord k ⟨A.insert i x, A.insert_mem i x⟩ ∈ ℝ ∙ w k
  rw [A.insert_coord]
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl, hx]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [ite_eq_right hk]
    exact Submodule.zero_mem _

private theorem signedInsert_coefficient (hw : ∀ i, w i ≠ 0)
    (i k : I) (x : D) (b : ℝ) (hx : Z.mkQ x = b • w i) :
    A.coefficients w hw (A.signedInsert w i x b hx) k = if k = i then b else 0 := by
  apply smul_left_injective ℝ (hw k)
  change A.coefficients w hw (A.signedInsert w i x b hx) k • w k =
    (if k = i then b else 0) • w k
  rw [← A.coord_eq_coefficient_smul w hw]
  change A.coord k ⟨A.insert i x, A.insert_mem i x⟩ = (if k = i then b else 0) • w k
  rw [A.insert_coord]
  by_cases hk : k = i
  · subst k
    simpa using hx
  · simp [hk]

variable [Fintype I] [IsClosed (Z : Set D)]

/-- The extension is norming on the whole array space. Single-site tests
give its kernel annihilation, its exact slot mass, and the descended
reciprocal evaluations. -/
theorem exists_slot_norming (hw : ∀ i, w i ≠ 0) (p : I → ℝ) (hp : ∑ i, p i = 1)
    (u : A.signed w) (hu : IsWeightedLogMaximum (A.coefficients w hw) p u) :
    ∃ (G : E →L[ℝ] ℝ) (g : I → (D ⧸ Z) →L[ℝ] ℝ),
      ‖u‖ = 1 ∧ ‖G‖ = 1 ∧ G (u : A.arrays) = 1 ∧
      (∀ i x, g i (Z.mkQ x) = G (A.insert i x)) ∧
      (∀ i z, z ∈ Z → G (A.insert i z) = 0) ∧
      (∀ i, g i (w i) = p i / A.coefficients w hw u i) ∧
      (∀ i x, Z.mkQ x = A.coefficients w hw u i • w i → G (A.insert i x) = p i) := by
  obtain ⟨F, hunit, hF, hFu, hFlin⟩ := hu.exists_norming_extension hp
  obtain ⟨G, hG, hGnorm⟩ := exists_extension_norm_eq A.arrays F
  have heval (i : I) (x : D) (b : ℝ) (hx : Z.mkQ x = b • w i) :
      G (A.insert i x) = p i * (b / A.coefficients w hw u i) := by
    let v := A.signedInsert w i x b hx
    change G (v : A.arrays) = _
    rw [hG, hFlin, Finset.sum_eq_single i]
    · rw [A.signedInsert_coefficient, ite_eq_left rfl]
    · intro k _ hki
      rw [A.signedInsert_coefficient, ite_eq_right hki, zero_div, mul_zero]
    · simp
  have hann (i : I) (z : D) (hz : z ∈ Z) : G (A.insert i z) = 0 := by
    have hzq : Z.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz
    simpa using heval i z 0 (by simpa only [zero_smul] using hzq)
  have hker (i : I) : Z ≤ (G.comp (A.insert i)).ker := by
    intro z hz
    exact LinearMap.mem_ker.mpr (hann i z hz)
  let g (i : I) : (D ⧸ Z) →L[ℝ] ℝ := Z.liftQL (G.comp (A.insert i)) (hker i)
  have hg (i : I) (x : D) : g i (Z.mkQ x) = G (A.insert i x) := by
    change (Z.liftQL (G.comp (A.insert i)) (hker i)) (Z.mkQ x) = _
    simp only [Submodule.liftQL_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine ⟨G, g, hunit, hGnorm.trans hF, (hG u).trans hFu, hg, hann, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := Z.mkQ_surjective (w i)
    rw [← hx, hg]
    simpa only [one_div, div_eq_mul_inv, one_mul] using
      heval i x 1 (by simpa only [one_smul] using hx)
  · intro i x hx
    simpa only [div_self (hu.positive i).ne', mul_one] using heval i x _ hx

/-- A smoothness hypothesis serves only to identify the extension with a
specified unit norming functional. -/
theorem eq_of_unique_norming (hw : ∀ i, w i ≠ 0) (p : I → ℝ) (hp : ∑ i, p i = 1)
    (u : A.signed w) (hu : IsWeightedLogMaximum (A.coefficients w hw) p u)
    (J : E →L[ℝ] ℝ) (huniq : ∀ G : E →L[ℝ] ℝ, ‖G‖ = 1 → G (u : A.arrays) = 1 → G = J) :
    ∃ g : I → (D ⧸ Z) →L[ℝ] ℝ,
      (∀ i x, g i (Z.mkQ x) = J (A.insert i x)) ∧
      (∀ i z, z ∈ Z → J (A.insert i z) = 0) ∧
      (∀ i, g i (w i) = p i / A.coefficients w hw u i) ∧
      (∀ i x, Z.mkQ x = A.coefficients w hw u i • w i → J (A.insert i x) = p i) := by
  obtain ⟨G, g, _, hG, hGu, hg, hann, hrecip, hmass⟩ := A.exists_slot_norming w hw p hp u hu
  obtain rfl := huniq G hG hGu
  exact ⟨g, hg, hann, hrecip, hmass⟩

end QuotientSlotModel

/-- The output used at an occupied conditional outcome. Its data may
come from a different optimization problem at each outcome. -/
structure OptimizedQuotientSlot [IsClosed (Z : Set D)] (w : D ⧸ Z) (p : ℝ) where
  coefficient : ℝ
  positive : 0 < coefficient
  functional : (D ⧸ Z) →L[ℝ] ℝ
  evaluation : functional w = p / coefficient

theorem QuotientSlotModel.nonempty_optimizedSlot [Fintype I] [IsClosed (Z : Set D)]
    (A : QuotientSlotModel I E D Z) (w : I → D ⧸ Z) (hw : ∀ i, w i ≠ 0)
    (p : I → ℝ) (hp : ∑ i, p i = 1) (u : A.signed w)
    (hu : IsWeightedLogMaximum (A.coefficients w hw) p u) (i : I) :
    Nonempty (OptimizedQuotientSlot (w i) (p i)) := by
  obtain ⟨_, g, _, _, _, _, _, hrecip, _⟩ := A.exists_slot_norming w hw p hp u hu
  exact ⟨⟨A.coefficients w hw u i, hu.positive i, g i, hrecip i⟩⟩

/-- Assemble the previous finite-law row from the optimizer outputs
at occupied outcomes. No data are required for an inactive outcome. -/
noncomputable def SlotRow.ofOptimizedQuotientSlots {Ω : Type*} [Fintype Ω]
    [IsClosed (Z : Set D)] (law : FiniteLaw Ω) (occupied : Ω → Bool)
    (w : D ⧸ Z) (p : ℝ) (hp : 0 ≤ p)
    (samples : ∀ t, occupied t = true → Nonempty (OptimizedQuotientSlot w p)) :
    SlotRow Ω (D ⧸ Z) where
  law := law
  occupied := occupied
  mass := p
  mass_nonneg := hp
  direction := w
  coefficient t := if ht : occupied t = true then (Classical.choice (samples t ht)).coefficient
    else 0
  coefficient_pos := by
    intro t ht
    simpa only [dite_eq_left ht] using (Classical.choice (samples t ht)).positive
  functional t := if ht : occupied t = true then (Classical.choice (samples t ht)).functional
    else 0
  evaluation := by
    intro t ht
    simpa only [dite_eq_left ht] using (Classical.choice (samples t ht)).evaluation

#print axioms QuotientSlotModel.coord_eq_coefficient_smul
#print axioms QuotientSlotModel.exists_slot_norming
#print axioms QuotientSlotModel.eq_of_unique_norming
#print axioms QuotientSlotModel.nonempty_optimizedSlot
#print axioms SlotRow.ofOptimizedQuotientSlots

end Maurey
