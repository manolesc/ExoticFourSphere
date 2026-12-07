import MonopoleEquations.WeightedAnalysis.IndexZeroInvertibility
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedSystemRegularity
open ParametrizedGaugeSystem ScaledGaugeSliceSystem

section
variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) {J : Set ℝ} {G : Type} [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))
  {n : ℕ} (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX)

theorem isAdmissible_and_perturbedSystem_isAdmissible [Fact SliceCompletionAdmissible] [Fact PerturbationExtendsToCompletion] [Fact OperationsPreserveAdmissibility] (hV : 𝒮.IsWellPosed)
    (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hJ : IsOpen J) (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (hO : 𝒮.IsInvariantOpenDomain O)
    (l : RealCoordinateSpace n) : 𝒢.IsAdmissible ∧ (𝒮.perturbedSystem N O 𝒢 l).IsAdmissible := by
  have hG : 𝒢.IsAdmissible := ((Fact.out : SliceCompletionAdmissible) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2 hJ
  have hA := (Fact.out : PerturbationExtendsToCompletion) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ
  have hdom := (hA.2 O hO).1
  have hOI : 𝒢.IsOpenInvariant (𝒢.domain ∩ 𝒮.completedDomain O) :=
    ⟨hG.isOpen_domain.inter hdom.1, fun t x g hx => ⟨hG.act_mem_domain t x g hx.1, hdom.2 t x g hx.2⟩⟩
  have hP : ∀ j, 𝒢.IsEquivariantPerturbation (𝒢.domain ∩ 𝒮.completedDomain O) (𝒮.completedPerturbation (N j)) := fun j =>
    isEquivariantPerturbation_mono 𝒢 (hA.1 _ _ (hN j)).1 (subset_univ _)
  have hS := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ _ 𝒢 hG).2.2.1 (𝒢.domain ∩ 𝒮.completedDomain O)
    (fun t x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x) hOI inter_subset_left (isEquivariantPerturbation_neg_linearCombination 𝒢 _ _ hOI hP l)
  refine ⟨hG, ?_⟩
  have heq : 𝒮.perturbedSystem N O 𝒢 l =
      𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + -∑ j, l j • 𝒮.completedPerturbation (N j) t x) (𝒢.domain ∩ 𝒮.completedDomain O) := by
    simp only [perturbedSystem, ← sub_eq_add_neg]
  rw [heq]
  exact hS.1

theorem perturbedSystem_isFiniteIndex_and_index_eq_zero [Fact ApproximableIsClosedIdeal] [Fact IndexStability] [Fact SliceCompletionFiniteIndex] [Fact PerturbedDeformationKernelSmooth] (hV : 𝒮.IsWellPosed)
    (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hJ : IsOpen J) (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (l : RealCoordinateSpace n) (t : ℝ)
    (u : SX) (hind : index (𝒢.deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u)) = 0) :
    IsFiniteIndex ((𝒮.perturbedSystem N O 𝒢 l).deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u)) ∧ index ((𝒮.perturbedSystem N O 𝒢 l).deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u)) = 0 := by
  have hK := ((Fact.out : PerturbedDeformationKernelSmooth) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ n N DN O hN l t u).2
  have hF := (((Fact.out : SliceCompletionFiniteIndex) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).1 t
    (𝒮.configScale.toCompletedLevel (7 + 1) u)).1
  have hc := ((Fact.out : ApproximableIsClosedIdeal) (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7 × 𝒮.sliceScale.CompletedLevel 7) (𝒮.configScale.CompletedLevel (7 + 1))).2.2.2.2.2.2.2.1 _ hK
  have h := ((Fact.out : IndexStability) _ _ (𝒢.deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u)) hF).2.1 _ hc
  rw [add_sub_cancel] at h
  exact ⟨h.1, h.2.trans hind⟩

end
end PerturbedSystemRegularity
end MonopoleEquations
