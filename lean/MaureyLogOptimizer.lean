import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

open Filter Set
open scoped BigOperators Topology

namespace Maurey

private theorem affine_tendsto_right (a d : ℝ) :
    Tendsto (fun t : ℝ => a + t * d) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (ht.mul_const d)

private theorem log_one_add_slope_right (d : ℝ) :
    Tendsto (fun t : ℝ => Real.log (1 + t * d) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  have ha := affine_tendsto_right 1 d
  have hlower : Tendsto (fun t : ℝ => d / (1 + t * d)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    change Tendsto ((fun _ : ℝ => d) / (fun t : ℝ => 1 + t * d)) (𝓝[>] (0 : ℝ)) (𝓝 d)
    simpa only [div_one] using tendsto_const_nhds.div ha one_ne_zero
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < 1 + t * d :=
    ha.eventually_const_lt zero_lt_one
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine hlower.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos, htpos] with t hx ht
    apply (le_div_iff₀ ht).mpr
    calc
      d / (1 + t * d) * t = ((1 + t * d) - 1) / (1 + t * d) := by ring
      _ = 1 - (1 + t * d)⁻¹ := by rw [sub_div, div_self hx.ne', one_div]
      _ ≤ Real.log (1 + t * d) := Real.one_sub_inv_le_log_of_pos hx
  · filter_upwards [hpos, htpos] with t hx ht
    apply (div_le_iff₀ ht).mpr
    linarith [Real.log_le_sub_one_of_pos hx]

variable {I : Type*} [Fintype I]

/-- The weighted logarithmic objective on an array of positive coefficients. -/
noncomputable def weightedLog (p a : I → ℝ) : ℝ :=
  ∑ i, p i * Real.log (a i)

private theorem eventually_affine_positive {a : I → ℝ} (ha : ∀ i, 0 < a i)
    (d : I → ℝ) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i, 0 < a i + t * d i :=
  Filter.eventually_all.mpr fun i => (affine_tendsto_right (a i) (d i)).eventually_const_lt (ha i)

/-- The right derivative of the finite objective, expressed as the limit
of its difference quotient. The proof squeezes the scalar log slopes. -/
theorem weightedLog_right_derivative (p a d : I → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun t : ℝ => (weightedLog p (fun i => a i + t * d i) - weightedLog p a) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, p i * (d i / a i))) := by
  have hsum : Tendsto (fun t : ℝ => ∑ i, p i * (Real.log (1 + t * (d i / a i)) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, p i * (d i / a i))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_const_nhds.mul (log_one_add_slope_right (d i / a i))
  refine hsum.congr' ?_
  filter_upwards [eventually_affine_positive ha d] with t ht
  symm
  calc
    _ = ∑ i, (p i * Real.log (a i + t * d i) - p i * Real.log (a i)) * t⁻¹ := by
      unfold weightedLog
      rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hratio : (a i + t * d i) / a i = 1 + t * (d i / a i) := by
        field_simp [(ha i).ne']
      rw [← hratio, Real.log_div (ht i).ne' (ha i).ne']
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Submodule ℝ E} {c : S →ₗ[ℝ] (I → ℝ)} {p : I → ℝ} {u : S}

/-- A maximizer of the genuine weighted log objective on the feasible
unit ball. Its production by compactness is separate from this assertion. -/
structure IsWeightedLogMaximum (c : S →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (u : S) : Prop where
  norm_le_one : ‖u‖ ≤ 1
  positive : ∀ i, 0 < c u i
  maximal : ∀ v : S, ‖v‖ ≤ 1 → (∀ i, 0 < c v i) → weightedLog p (c v) ≤ weightedLog p (c u)

/-- Signed competitors are allowed. The segment is used only for
sufficiently small positive parameters, when its coefficients are positive. -/
theorem IsWeightedLogMaximum.linearized_le (h : IsWeightedLogMaximum c p u)
    (hp : ∑ i, p i = 1) (v : S) (hv : ‖v‖ ≤ 1) :
    (∑ i, p i * (c v i / c u i)) ≤ 1 := by
  let d : I → ℝ := fun i => c v i - c u i
  have hquot :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (weightedLog p (fun i => c u i + t * d i) - weightedLog p (c u)) / t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      eventually_affine_positive h.positive d] with t ht hpos
    let x : S := (1 - t) • u + t • v
    have hc (i : I) : c x i = c u i + t * d i := by
      simp only [x, d, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hball : ‖x‖ ≤ 1 := by
      calc
        ‖x‖ ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
        _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
            Real.norm_of_nonneg ht.1.le]
        _ ≤ (1 - t) * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h.norm_le_one (sub_nonneg.mpr ht.2.le))
            (mul_le_mul_of_nonneg_left hv ht.1.le)
        _ = 1 := by ring
    have hm := h.maximal x hball (fun i => (hc i).symm ▸ hpos i)
    rw [show (fun i => c u i + t * d i) = c x from (funext hc).symm]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) ht.1.le
  have hd : (∑ i, p i * (d i / c u i)) ≤ 0 :=
    le_of_tendsto (weightedLog_right_derivative p (c u) d h.positive) hquot
  have he : (∑ i, p i * (d i / c u i)) = (∑ i, p i * (c v i / c u i)) - 1 := by
    simp only [d, sub_div, div_self (h.positive _).ne', mul_sub, mul_one, Finset.sum_sub_distrib, hp]
  linarith

/-- The linear functional supplied by the right derivative at the optimizer. -/
noncomputable def logLinearization (c : S →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (u : S) :
    S →ₗ[ℝ] ℝ where
  toFun v := ∑ i, p i * (c v i / c u i)
  map_add' v w := by
    simp only [map_add, Pi.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' t v := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The derivative functional has a norm-preserving Hahn–Banach extension.
Both the optimizer's unit norm and the ambient norming property follow. -/
theorem IsWeightedLogMaximum.exists_norming_extension
    (h : IsWeightedLogMaximum c p u) (hp : ∑ i, p i = 1) :
    ∃ G : E →L[ℝ] ℝ, ‖u‖ = 1 ∧ ‖G‖ = 1 ∧ G u = 1 ∧
      ∀ v : S, G v = ∑ i, p i * (c v i / c u i) := by
  let L := logLinearization c p u
  have hunit (v : S) (hv : ‖v‖ ≤ 1) : ‖L v‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    have hn : L (-v) ≤ 1 := h.linearized_le hp (-v) (by simpa only [norm_neg] using hv)
    rw [map_neg] at hn
    exact ⟨by linarith, h.linearized_le hp v hv⟩
  have hbound (v : S) : ‖L v‖ ≤ 1 * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖(v : E)‖ := (norm_pos_iff.mpr hv : 0 < ‖v‖)
    let z : S := ‖(v : E)‖⁻¹ • v
    have hz : ‖z‖ ≤ 1 := by
      change ‖‖(v : E)‖⁻¹ • v‖ ≤ 1
      rw [norm_smul]
      change ‖‖(v : E)‖⁻¹‖ * ‖(v : E)‖ ≤ 1
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hvz : ‖(v : E)‖ • z = v := by
      change ‖(v : E)‖ • (‖(v : E)‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    calc
      ‖L v‖ = ‖L (‖(v : E)‖ • z)‖ := by rw [hvz]
      _ = ‖(v : E)‖ * ‖L z‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg hn.le]
      _ ≤ 1 * ‖(v : E)‖ := by simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (hunit z hz) hn.le
  have hLu : L u = 1 := by
    change (∑ i, p i * (c u i / c u i)) = 1
    simp only [div_self (h.positive _).ne', mul_one, hp]
  have hu : ‖u‖ = 1 := h.norm_le_one.antisymm (by
    simpa only [hLu, norm_one, one_mul] using hbound u)
  let f := L.mkContinuous 1 hbound
  have hfu : f u = 1 := hLu
  have hfnorm : ‖f‖ = 1 := by
    apply (f.opNorm_le_bound zero_le_one hbound).antisymm
    simpa only [hfu, norm_one, hu, mul_one] using f.le_opNorm u
  obtain ⟨G, hG, hnorm⟩ := exists_extension_norm_eq S f
  exact ⟨G, hu, hnorm.trans hfnorm, (hG u).trans hfu, fun v => hG v⟩

#print axioms weightedLog_right_derivative
#print axioms IsWeightedLogMaximum.linearized_le
#print axioms IsWeightedLogMaximum.exists_norming_extension

end Maurey
