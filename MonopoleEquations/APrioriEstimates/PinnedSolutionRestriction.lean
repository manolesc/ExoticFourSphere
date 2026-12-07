import MonopoleEquations.APrioriEstimates.PinnedSolutionLocalEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PinnedSolutionLocalEstimates

theorem pinnedSolution_restr_of_subset {D : LocalConfiguration 2 2 RepresentationSpace} {U V : Set RealFourSpace} {n : RepresentationSpace → RankTwoGaugeAlgebra} {f ρ lam : RealFourSpace → ℝ}
    (h : (D.restrict U).IsPinnedSolution n f ρ lam) (hV : IsOpen V) (hVU : V ⊆ U) : (D.restrict V).IsPinnedSolution n f ρ lam :=
  { isSmooth := ⟨⟨hV, h.isSmooth.frame_isSmoothOn.contDiffOn.mono hVU, fun y hy => h.isSmooth.frame_isSmoothOn.isInvertible y (hVU hy)⟩, h.isSmooth.potential_contDiffOn.mono hVU,
      h.isSmooth.spinor_contDiffOn.mono hVU⟩
    contDiffOn_f := h.contDiffOn_f.mono hVU
    contDiffOn_rho := h.contDiffOn_rho.mono hVU
    contDiffOn_lam := h.contDiffOn_lam.mono hVU
    curvatureResidual_eq := fun b y hy => h.curvatureResidual_eq b y (hVU hy)
    chiralOperator_eq := fun y hy => h.chiralOperator_eq y (hVU hy) }

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem exists_isUnitaryGaugeSolution_norm_fieldStrength_eq [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    {S : ConformalStructureData B} {Ω : Set X} (hS : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {lam : X → ℝ}
    {O : Set X} (hsol : S.IsPinnedSolutionOn n 1 lam O c) {a : Fin 𝒜.numCharts} {x : RealFourSpace} {ρ₀ δ : ℝ}
    (hb : ball x ρ₀ ⊆ 𝒜.chartTargetOver O a) (hτ : ∀ y ∈ ball x ρ₀, -1 ≤ 𝒜.localize S.depth a y)
    (hl : ∀ y ∈ ball x ρ₀, 1 ≤ 𝒜.localize lam a y) (hd : ∀ y ∈ ball x ρ₀, distSeedOrbit (c.matterField a y) < δ) (hδ : δ ≤ δ₀) :
    ∃ α φ, IsUnitaryGaugeSolution (S.metric.frame a) (ball x ρ₀) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) α φ ∧ (∀ y ∈ ball x ρ₀, ‖φ y‖ < δ) ∧
      ∀ y ∈ ball x ρ₀, ‖antiSelfDualFieldStrength (S.metric.frame a) (fun z => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α z) y‖ =
        ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) y‖ := by
  have hP : ((S.metric.localConfiguration c a).restrict (ball x ρ₀)).IsPinnedSolution n (𝒜.localize S.conformalFactor a) (fun y => 1 * 𝒜.localize S.cutoff a y)
      (𝒜.localize lam a) := pinnedSolution_restr_of_subset (hsol a) isOpen_ball hb
  set D : LocalConfiguration 2 2 RepresentationSpace := (S.metric.localConfiguration c a).restrict (ball x ρ₀) with hD
  have hUG := (@Fact.out LocalUnitaryGaugeExistsUnique _ : LocalUnitaryGaugeExistsUnique) δ₀ n hT D (𝒜.localize S.conformalFactor a) hP.isSmooth hP.contDiffOn_f
  obtain ⟨α, φ, hug, hφ, hloc⟩ := hUG.1 fun y hy => (hd y hy).trans_le hδ
  obtain ⟨_, hPin, hinv⟩ := hUG.2.2 _ _ hloc
  have hSB := (@Fact.out SeedAndUnitaryGaugeReduction _ : SeedAndUnitaryGaugeReduction) (S.metric.frame a) (ball x ρ₀) (𝒜.localize S.conformalFactor a) hP.isSmooth.frame_isSmoothOn hP.contDiffOn_f
  have hsolU := hSB.2.2.2.2.2.2.2 δ₀ n _ _ α φ hT hug (fun y hy => ⟨hφ y hy, ?_, hl y hy⟩)
    (hPin _ _ hP)
  · refine ⟨α, φ, hsolU, fun y hy => ?_, fun y hy => (hinv y hy).2.2.2.2.1⟩
    have h1 := (hinv y hy).1
    have h2 := (hT.apply_seed_add_of_mem_normalSlice (φ y) (hug.mem_normalSlice y hy) (hφ y hy)).2
    rw [h2] at h1
    rw [h1]
    exact hd y hy
  · show 1 * S.cutoff ((𝒜.chart a).symm y) = 1
    rw [hS.cutoff_eq_one_of_neg_one_le_depth _ (hτ y hy), one_mul]
end

end PinnedSolutionLocalEstimates
end MonopoleEquations
