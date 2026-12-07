import MonopoleEquations.ThinTubeGluing.ZetaFrameRightHandSideBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions RotatedNonlinearity

theorem rightHandSideProperties_holds [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] [Fact ExistsOrbitTubularNeighborhood] : RightHandSideProperties := by
  refine ⟨fun R₁ R₂ N hR hN => ⟨contDiff_rhsFromZetaFrame (by linarith) hN, fun x δ μ => rhsFromZetaFrame_ofCoords N x δ μ,
      fun x v h => rhsFromZetaFrame_eq_zero_of_outside_support hN x v h, fun L ρ e N' hB => isTubeBackground_add_rhsFromZetaFrame hR hN hB, fun om h x v => norm_rhsFromZetaFrame_le h x v,
      fun om h x v => norm_fderiv_rhsFromZetaFrame_le hN h x v, fun k => exists_bound_iteratedFDeriv_rhsFromZetaFrame (by linarith) hN k,
      fun c N' hN' => ⟨admissiblePerturbation_smul_add hN hN' c, rhsFromZetaFrame_smul_add N N' c⟩⟩,
    fun R₁ R₂ R₁' R₂' N h1 h2 hN => admissiblePerturbation_mono h1 h2 hN,
    fun R₁ R₂ e _ he => ⟨admissiblePerturbation_fibreCutoffPolynomial he, fun x v hv => rhsFromZetaFrame_fibreCutoffPolynomial_eventuallyEq x v hv⟩,
    fun R₁ R₂ n e k he => exists_jetBoundedBy_fibreCutoffPolynomial_linearCombination e k he,
    fun x v g hg => framedDistSeedOrbit_groupAction x v hg, fun x v w => abs_framedDistSeedOrbit_sub_le x v w, continuousOn_framedDistSeedOrbit,
    fun L x v h hh => ⟨fun hx => framedDistSeedOrbit_screwMotion L x v hh hx, framedDistSeedOrbit_translation L x v⟩,
    fun x v δ => framedDistSeedOrbit_lt_iff x v δ, fun x v => norm_le_add_framedDistSeedOrbit x v, fun y x v => framedDistSeedOrbit_branchedFrameChange y x v⟩

instance instFactRightHandSideProperties [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] [Fact ExistsOrbitTubularNeighborhood] :
    Fact RightHandSideProperties := ⟨rightHandSideProperties_holds⟩

end MonopoleEquations
