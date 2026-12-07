import MonopoleEquations.BubblingCompactness.ChiralResidualBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Filter Set
noncomputable section
namespace MonopoleEquations
open PerturbationScaleBounds

theorem backgroundJetBoundOfFieldJets [Fact EquivariantCovariantJetChainRule] [Fact UniformContDiffBoundClosure] [Fact RepresentationBracketIdentities] : BackgroundJetBoundOfFieldJets := by
  intro r s V _ _ _ P τ hP k K M
  have hN : EquivariantCovariantJetChainRule := Fact.out
  have hU : UniformContDiffBoundClosure := Fact.out
  have hR : RepresentationBracketIdentities := Fact.out
  obtain ⟨C0, hC0, hη⟩ := norm_iteratedCovariantDerivAlong_curvatureResidual_le P hN hP τ k K
  obtain ⟨Cz, hζ⟩ := norm_iteratedCovariantDerivAlong_chiralSecondOrderResidual_le P hN hU hR hP τ k K M
  obtain ⟨Cf, hCf⟩ := exists_bound_iteratedCovariantDeriv_frameData hU (k + 2) K
  set C := max (max 1 (max Cf Cz)) (max (C0 * max 1 √M ^ (k + 2)) (max √M K)) with hCdef
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCf' : Cf ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCz : Cz ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hC0' : C0 * max 1 √M ^ (k + 2) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCM : √M ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCK : K ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, hC1, ?_⟩
  intro D NF ND hs x hx t ht hM hk hk1
  have ht0 : 0 ≤ t := by linarith
  refine ⟨⟨by positivity, ?_, ?_, ?_⟩, fieldJetBound_of_jetNormSq_le P D k M t x hM hk hk1 ht K C (hs.norm_spinor_le x hx) hC1 hCM hCK⟩
  · intro i j m I hI
    exact le_mul_pow_of_le_const (by omega) (((hCf D.frame D.domain hs.isSmooth.frame_isSmoothOn hs.frameBoundedOn x hx I (by omega)).1 i j m).trans hCf')
      hC1 ht
  · intro a I hI
    exact le_mul_pow_of_le_const_mul_pow (by omega) (hη D NF ND hs x hx M t ht hM hk hk1 a I (by omega)) hC0' hC1 ht0
  · intro I hI
    exact le_mul_pow_of_le_const_mul_pow (by omega) (hζ D NF ND hs x hx t ht hM hk hk1 I (by omega)) hCz hC1 ht0

instance instFactBackgroundJetBoundOfFieldJets [Fact EquivariantCovariantJetChainRule] [Fact UniformContDiffBoundClosure] [Fact RepresentationBracketIdentities] :
    Fact BackgroundJetBoundOfFieldJets := ⟨backgroundJetBoundOfFieldJets⟩

end MonopoleEquations
