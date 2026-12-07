import MonopoleEquations.ThinTubeGluing.TubeKernelLimitSymmetry
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

structure ApproxKernelCounterexampleSeq (N₀ : RealFourSpace → MatterSpace → EquationSpace) (Z : RealFourSpace → FieldSpace) (h : GaugeAmbientAlgebra 2 2) (R₀ η : ℝ) (J θ θ' ρ : ℕ → ℝ)
    (L : ℕ → DeckLattice) (N : ℕ → RealFourSpace → MatterSpace → EquationSpace) (c w : ℕ → RealFourSpace → FieldSpace)
    (a : ℕ → RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget) (b : ℕ → RealFourSpace → FieldSpace →L[ℝ] DeformationTarget) : Prop where
  twist_mem_unitary : h ∈ unitary (GaugeAmbientAlgebra 2 2)
  contDiff_limitRhs : ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2
  limitRhs_equivariant : ∀ x, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N₀ x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N₀ x v)
  contDiff_limitConfig : ContDiff ℝ ∞ Z
  limitConfig_deckEquivariant : ∀ n, IsDeckEquivariantField (L n) (ρ n) h Z
  isTubeBackground_limitRhs : ∀ n, IsTubeBackground (L n) (ρ n) branchedCoverMetric.orthonormalFrame N₀
  natCast_le_radius : ∀ n : ℕ, (n : ℝ) ≤ J n
  innerRadius_le_radius : ∀ n, R₀ ≤ J n
  one_le_innerRadius : 1 ≤ R₀
  radius_lt_tubeRadius : ∀ n, J n < ρ n
  tendsto_errorBound_zero : Tendsto θ atTop (𝓝 0)
  tendsto_perturbationBound_zero : Tendsto θ' atTop (𝓝 0)
  perturbationBound_nonneg : ∀ n, 0 ≤ θ' n
  isTubeBackground : ∀ n, IsTubeBackground (L n) (ρ n) branchedCoverMetric.orthonormalFrame (N n)
  mesh_le_errorBound : ∀ n, (L n).mesh ≤ θ n
  contDiffOn_config : ∀ n, ContDiffOn ℝ ∞ (c n) (tube (ρ n))
  config_deckEquivariant : ∀ n, IsDeckEquivariantField (L n) (ρ n) h (c n)
  contDiffOn_approxKernel : ∀ n, ContDiffOn ℝ ∞ (w n) (tube (ρ n))
  approxKernel_deckEquivariant : ∀ n, IsDeckEquivariantField (L n) (ρ n) h (w n)
  normalizedIntegral_sq_le_one : ∀ n, (L n).normalizedIntegral 0 (J n) (fun x => ‖w n x‖ ^ 2) ≤ 1
  normalizedIntegral_operator_sq_le_errorBound : ∀ n, (L n).normalizedIntegral 0 (J n) (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) ≤ θ n
  lt_normalizedIntegral_innerRadius : ∀ n, η < (L n).normalizedIntegral 0 R₀ (fun x => ‖w n x‖ ^ 2)
  contDiffOn_firstOrderCoeff : ∀ n, ContDiffOn ℝ ∞ (a n) (tube (ρ n))
  contDiffOn_zeroOrderCoeff : ∀ n, ContDiffOn ℝ ∞ (b n) (tube (ρ n))
  coeff_jet_le_perturbationBound : ∀ n, ∀ x ∈ box 4 (J n), jetNormSq 0 (a n) x ≤ θ' n ∧ jetNormSq 0 (b n) x ≤ θ' n
  operator_eq_limit_sub_perturbation : ∀ n, ∀ x ∈ tube (ρ n), DifferentiableAt ℝ (w n) x →
    deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x = deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x - firstOrderOp (a n) (b n) (w n) x

variable {N₀ : RealFourSpace → MatterSpace → EquationSpace} {Z : RealFourSpace → FieldSpace} {h : GaugeAmbientAlgebra 2 2} {R₀ η : ℝ} {J θ θ' ρ : ℕ → ℝ}
  {L : ℕ → DeckLattice} {N : ℕ → RealFourSpace → MatterSpace → EquationSpace} {c w : ℕ → RealFourSpace → FieldSpace}
  {a : ℕ → RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget} {b : ℕ → RealFourSpace → FieldSpace →L[ℝ] DeformationTarget}

theorem orthonormalFrame_isSmoothOn_tube (hC : CoverCoordinateDeckProperties) (r : ℝ) : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube r) :=
  ⟨(hC.2.2.2.2.2.2.2.2.2.2.1 r).1, hC.1.contDiffOn.mono (subset_univ _), fun x _ => hC.1.isInvertible x (mem_univ _)⟩

theorem ApproxKernelCounterexampleSeq.tendsto_tubeRadius_atTop (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) : Tendsto ρ atTop atTop :=
  tendsto_atTop_mono (fun n => ((H.natCast_le_radius n).trans (H.radius_lt_tubeRadius n).le)) tendsto_natCast_atTop_atTop

theorem ApproxKernelCounterexampleSeq.tendsto_integrationRadius_atTop (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) : Tendsto J atTop atTop :=
  tendsto_atTop_mono H.natCast_le_radius tendsto_natCast_atTop_atTop

theorem ApproxKernelCounterexampleSeq.tendsto_mesh_zero (hC : CoverCoordinateDeckProperties) (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) :
    Tendsto (fun n => (L n).mesh) atTop (𝓝 0) :=
  squeeze_zero (fun n => (deckTransform_properties hC (L n)).2.1.le) H.mesh_le_errorBound H.tendsto_errorBound_zero

theorem ApproxKernelCounterexampleSeq.continuousOn_field (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) (n : ℕ) : ContinuousOn (w n) (tube (ρ n)) :=
  (H.contDiffOn_approxKernel n).continuousOn

theorem ApproxKernelCounterexampleSeq.continuousOn_and_isDeckInvariant_densities (hC : CoverCoordinateDeckProperties) (hO : DeformationOperatorCalculus) (hE : DeformationOperatorDeckEquivariance) (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b)
    (n : ℕ) :
    ContinuousOn (deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n)) (tube (ρ n)) ∧ ContinuousOn (deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n)) (tube (ρ n)) ∧
    IsDeckInvariant (L n) (ρ n) (fun x => ‖w n x‖ ^ 2) ∧ IsDeckInvariant (L n) (ρ n) (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) ∧
    IsDeckInvariant (L n) (ρ n) (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x‖ ^ 2) := by
  have o1 := ((hO.2 branchedCoverMetric.orthonormalFrame (tube (ρ n)) (N n) (c n) (orthonormalFrame_isSmoothOn_tube hC _) (H.isTubeBackground n).contDiffOn_rhs (H.contDiffOn_config n) (H.isTubeBackground n).map_groupAction).2.2.2.1
    (w n) (H.contDiffOn_approxKernel n)).1
  have o2 := ((hO.2 branchedCoverMetric.orthonormalFrame (tube (ρ n)) N₀ Z (orthonormalFrame_isSmoothOn_tube hC _) H.contDiff_limitRhs.contDiffOn H.contDiff_limitConfig.contDiffOn
    (fun x _ => H.limitRhs_equivariant x)).2.2.2.1 (w n) (H.contDiffOn_approxKernel n)).1
  have e1 := ((hE _ _ _ _ (H.isTubeBackground n)).2 h H.twist_mem_unitary (c n) (H.contDiffOn_config n) (H.config_deckEquivariant n)).2.2.2.2.2.2.1 (w n) (H.contDiffOn_approxKernel n) (H.approxKernel_deckEquivariant n)
  have e2 := ((hE _ _ _ _ (H.isTubeBackground_limitRhs n)).2 h H.twist_mem_unitary Z H.contDiff_limitConfig.contDiffOn (H.limitConfig_deckEquivariant n)).2.2.2.2.2.2.1 (w n) (H.contDiffOn_approxKernel n)
    (H.approxKernel_deckEquivariant n)
  exact ⟨o1.continuousOn, o2.continuousOn, e1.1, e1.2.1, e2.2.1⟩

end PeriodicTubeKernelCompactness
end MonopoleEquations
