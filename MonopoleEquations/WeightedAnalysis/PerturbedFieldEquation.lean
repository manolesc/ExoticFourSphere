import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.ThickenedFiniteIndexSystems.RegularPerturbationTrivialThickening
import MonopoleEquations.ThickenedFiniteIndexSystems.SubmersiveLocusOpen
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GenericRegularity
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem fieldEquation_action_eq_sum_of_eq_sum {n : ℕ} (σ : Fin n → ℝ → X → Y) {O : Set (ℝ × X)} (hV : 𝒢.IsAdmissible) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) {t : ℝ} {x : X} (hx : (t, x) ∈ O) (l : RealCoordinateSpace n)
    (h : 𝒢.fieldEquation t x = ∑ j, l j • σ j t x) (g : G) :
    𝒢.fieldEquation t (𝒢.action t g x) = ∑ j, l j • σ j t (𝒢.action t g x) := by
  rw [hV.equation_act t x g (hOΩ hx), h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, (hP j).apply_action_eq t x g hx]

theorem fieldEquation_eq_sum_of_tendsto {n : ℕ} (σ : Fin n → ℝ → X → Y) {O : Set (ℝ × X)} (hV : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O)
    (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) {t : ℝ} {x₀ : X} (hx₀ : (t, x₀) ∈ O)
    (y : ℕ → X) (l : ℕ → RealCoordinateSpace n) (l₀ : RealCoordinateSpace n) (hy : Tendsto y atTop (𝓝 x₀))
    (hl : Tendsto l atTop (𝓝 l₀)) (h : ∀ i, 𝒢.fieldEquation t (y i) = ∑ j, l i j • σ j t (y i)) :
    𝒢.fieldEquation t x₀ = ∑ j, l₀ j • σ j t x₀ := by
  have hF : Tendsto (fun i => 𝒢.fieldEquation t (y i)) atTop (𝓝 (𝒢.fieldEquation t x₀)) :=
    (SurjectiveThickeningExistence.differentiableAt_fieldEquation_of_mem_domain 𝒢 hV (hOΩ hx₀)).continuousAt.tendsto.comp hy
  have hS : Tendsto (fun i => ∑ j, l i j • σ j t (y i)) atTop (𝓝 (∑ j, l₀ j • σ j t x₀)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have h1 : Tendsto (fun i => l i j) atTop (𝓝 (l₀ j)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto l₀).comp hl
    exact h1.smul ((SurjectiveThickeningExistence.differentiableAt_of_isEquivariantPerturbation 𝒢 hO (hP j) hx₀).continuousAt.tendsto.comp hy)
  refine tendsto_nhds_unique hF ?_
  simp_rw [h]; exact hS

theorem isEquivariantPerturbation_neg_sum_smul {n : ℕ} (σ : Fin n → ℝ → X → Y) {O : Set (ℝ × X)} (hO : 𝒢.IsOpenInvariant O)
    (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) (l : RealCoordinateSpace n) : 𝒢.IsEquivariantPerturbation O (fun t x => -∑ j, l j • σ j t x) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ContDiffOn.neg ?_
    exact ContDiffOn.sum fun j _ => (hP j).contDiffOn.const_smul (l j)
  · intro t x g hx
    simp only [map_neg, map_sum, map_smul, (hP _).apply_action_eq t x g hx]
  · intro t x hx
    have hfd : HasFDerivAt (fun y => -∑ j, l j • σ j t y) (-∑ j, l j • fderiv ℝ (σ j t) x) x := by
      have := (HasFDerivAt.sum (u := Finset.univ)
        fun j _ => ((SurjectiveThickeningExistence.differentiableAt_of_isEquivariantPerturbation 𝒢 hO (hP j) hx).hasFDerivAt.const_smul (l j))).neg
      convert this using 1
      ext y; simp [Finset.sum_apply]
    rw [hfd.fderiv]
    exact RegularPerturbationExistence.isFiniteRankLimit_neg_sum_smul l _ fun j => (hP j).isFiniteRankLimit_fderiv t x hx

theorem isAdmissible_withFieldEquation_sub_sum [Fact OperationsPreserveAdmissibility] {n : ℕ} (σ : Fin n → ℝ → X → Y) {O : Set (ℝ × X)}
    (hV : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) (l : RealCoordinateSpace n) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x - ∑ j, l j • σ j t x) O).IsAdmissible := by
  have h := (((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hV).2.2.1 O _ hO hOΩ (isEquivariantPerturbation_neg_sum_smul 𝒢 σ hO hP l)).1
  convert h using 2
  funext t x
  simp [sub_eq_add_neg]

end GenericRegularity
end MonopoleEquations
