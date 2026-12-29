import MaureySignTests

open scoped BigOperators

namespace Maurey

variable {Ω E H : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Global data for the finite-sign route. Candidates are fixed for the
cross-label tests. Coverage supplies a finite outer law for each subspace
and label, with its component budget and site directions on the support. -/
structure SignSystem (Ω E H : Type*) [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  bound : ℝ
  one_le_bound : 1 ≤ bound
  candidates : (j : ℕ) → Set (SignList Ω E H j)
  cross_pairing : ∀ i j, i ≠ j → ∀ S ∈ candidates i, ∀ T ∈ candidates j,
    ∀ v, (∀ c, S.components bound c v ≤ 1) →
    ∀ w, (∀ c, T.components bound c w ≤ 1) →
      |T.dual w (S.primal v)| ≤ rate (min i j) / 8
  coverage : ∀ j (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
    ∃ (m : ℕ) (law : FiniteLaw (Fin m)) (lists : Fin m → SignList Ω E H j),
      law.mean (fun s => (lists s).componentSecond bound) < 1 ∧
      ∀ s, 0 < law.weight s →
        lists s ∈ candidates j ∧ ∀ k, ((lists s).rows k).direction ∈ M

namespace SignSystem

variable (U : SignSystem Ω E H)

private theorem bound_pos : 0 < U.bound :=
  zero_lt_one.trans_le U.one_le_bound

/-- Select the list in each subspace by outer averaging and use the actual
sign moments to pass it to the existing trial system. -/
noncomputable def toTrialSystem : TrialSystem E where
  bound := U.bound
  one_le_bound := U.one_le_bound
  trials j := {t | ∃ S ∈ U.candidates j, ∃ h : S.componentSecond U.bound < 1,
    t = S.toMomentTrial U.bound U.bound_pos h}
  cross_pairing := by
    rintro i j hij _ ⟨S, hS, hsecondS, rfl⟩ _ ⟨T, hT, hsecondT, rfl⟩ v hv w hw
    change |T.dual w (S.primal v)| ≤ _
    have hv' : S.test U.bound v = 1 := hv.1
    have hw' : T.test U.bound w = 1 := hw.1
    exact U.cross_pairing i j hij S hS T hT v
      ((maxTest_le_iff _ _ zero_le_one).mp hv'.le) w
      ((maxTest_le_iff _ _ zero_le_one).mp hw'.le)
  in_subspace := by
    intro j M hM
    obtain ⟨m, law, lists, hbudget, hsupport⟩ := U.coverage j M hM
    obtain ⟨s, hs, hsecond⟩ := exists_sign_list law lists U.bound hbudget
    obtain ⟨hlist, hdir⟩ := hsupport s hs
    exact ⟨(lists s).toMomentTrial U.bound U.bound_pos hsecond,
      ⟨lists s, hlist, hsecond, rfl⟩, (lists s).primal_mem M hdir⟩

include U in
/-- Equivalent norms and sequential witnesses in every infinite-dimensional
subspace, obtained from the finite-sign data. -/
theorem exists_sequential_norms :
    ∃ (L : ℕ → Seminorm ℝ E) (N : Seminorm ℝ E),
      (∀ i, IsEquivalentNorm (L i)) ∧ IsEquivalentNorm N ∧
      (∀ i, L i ≤ N) ∧ (∀ x, N x ≤ ‖x‖) ∧
      ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
        ∃ x ∈ M, N x = 1 ∧ L i x = 1 ∧ ∀ j, i ≠ j → L j x ≤ rate (min i j) / 2 :=
  U.toTrialSystem.simultaneousTests.exists_sequential_norms

include U in
/-- Arbitrary distortion on the original norm sphere. -/
theorem arbitraryDistortion : ArbitrarilyDistortable E :=
  U.toTrialSystem.arbitraryDistortion

end SignSystem

#print axioms SignSystem.toTrialSystem
#print axioms SignSystem.exists_sequential_norms
#print axioms SignSystem.arbitraryDistortion

end Maurey
