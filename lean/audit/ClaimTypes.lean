import MaureyChecks

/- Regression tests for the two conditional statements linked from the paper.
   Every hypothesis on the maximizing point and the variable sign system
   remains an input. -/

open scoped BigOperators
namespace Maurey

example {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} {c : S →ₗ[ℝ] (I → ℝ)} {p : I → ℝ} {u : S}
    (h : IsWeightedLogMaximum c p u) (hp : ∑ i, p i = 1) :
    ∃ G : E →L[ℝ] ℝ, ‖u‖ = 1 ∧ ‖G‖ = 1 ∧ G u = 1 ∧
      ∀ v : S, G v = ∑ i, p i * (c v i / c u i) :=
  h.exists_norming_extension hp

example {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (U : VariableSignSystem E H) :
    ArbitrarilyDistortable E :=
  U.arbitraryDistortion

end Maurey
