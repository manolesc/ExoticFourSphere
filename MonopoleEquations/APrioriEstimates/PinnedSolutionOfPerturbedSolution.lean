import MonopoleEquations.APrioriEstimates.SmoothConfigurationGaugeInvariantOpen
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.PinnedPerturbation
open MonopoleEquations

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem contMDiff_slice {lam : ℝ → X → ℝ}
    (hl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => lam z.1 z.2)) (s : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (lam s) :=
  hl.comp (contMDiff_const.prodMk contMDiff_id)

theorem isPinnedSolutionOn_of_isPerturbedSolution [Fact AtlasPropertiesHold] {n : RepresentationSpace → RankTwoGaugeAlgebra} (S : ConformalStructureData B) {Ω : Set X} (hS : S.Admissible Ω) (σ : ℝ)
    {lam : X → ℝ} (hl : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace))
    (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (hO : IsOpen O)
    (hX : ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, ∀ᶠ y in 𝓝 x, Xp a y (c.matterField a y) = 0)
    (hs : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n σ lam + Xp) c) : S.IsPinnedSolutionOn n σ lam O c := by
  intro a
  have hU : IsOpen (𝒜.chartTargetOver O a) := (finiteAtlas_properties 𝒜).isOpen_chartImage O hO a
  have hsub : 𝒜.chartTargetOver O a ⊆ 𝒜.chartTarget a := inter_subset_left
  have hsol : ∀ x ∈ 𝒜.chartTargetOver O a, (WithLp.toLp 2 (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x,
      bifundamentalDoubletFirstRep.chiralOperator (S.metric.frame a) (c.potential a) (c.matterField a) x) : EquationFibre 2 2 RepresentationSpace) = S.pinnedPerturbation n σ lam a x (c.matterField a x) := by
    intro x hx
    have h := hs.2 a x (hsub hx)
    have h0 : Xp a x (c.matterField a x) = 0 := (hX a x hx).self_of_nhds
    simp only [Pi.add_apply, h0, add_zero, Pi.zero_apply, sub_zero] at h
    exact h
  refine ⟨⟨(S.metric.frame_isSmoothOn a).mono hU hsub, (hs.1.isConnection.smooth a).mono hsub, (hs.1.isSmoothSection.1 a).mono hsub⟩,
    ((finiteAtlas_properties 𝒜).isSmooth_localize hS.contMDiff_conformalFactor a).mono hsub, (contDiffOn_const.mul ((finiteAtlas_properties 𝒜).isSmooth_localize hS.contMDiff_cutoff a)).mono hsub,
    ((finiteAtlas_properties 𝒜).isSmooth_localize hl a).mono hsub, fun b x hx => ?_, fun x hx => ?_⟩
  · have h := congrArg (fun y : EquationFibre 2 2 RepresentationSpace => y.fst b) (hsol x hx)
    exact h
  · have h := congrArg (fun y : EquationFibre 2 2 RepresentationSpace => y.snd) (hsol x hx)
    exact h

end MonopoleEquations.PinnedPerturbation
