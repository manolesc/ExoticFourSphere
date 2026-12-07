import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DeformationVanishing
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem hasSmoothSectionCalculus_of_fact [h : Fact HasSmoothSectionCalculus] : HasSmoothSectionCalculus := h.out
theorem measureProperties_of_fact [h : Fact IntegralPropertiesHold] : IntegralPropertiesHold := h.out
theorem integralDivergenceEqZero_of_fact [h : Fact IntegralDivergenceEqZero] : IntegralDivergenceEqZero := h.out
theorem deformationExpansion_of_fact [h : Fact DeformationExpansion] : DeformationExpansion := h.out

theorem eq_zero_of_sub_fold_eq_zero {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : GaugeFixedEquationFibre r s V) (y : EquationFibre r s V) (h : w - EquationFibre.toGaugeFixedEquationFibre y = 0) :
    w.fst.fst = 0 ∧ (WithLp.toLp 2 (w.fst.snd, w.snd) : EquationFibre r s V) - y = 0 := by
  rw [sub_eq_zero] at h
  subst h
  refine ⟨by simp [EquationFibre.toGaugeFixedEquationFibre], ?_⟩
  rw [sub_eq_zero]
  simp [EquationFibre.toGaugeFixedEquationFibre]
  rfl

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem isSmoothSection_inner_components {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    {w : 𝒜.LocalFamily (CotangentTensor W)} (hu : κ.IsSmoothSection u) (hw : (κ.cotangentTensor G).IsSmoothSection w) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection (fun a x => (WithLp.toLp 2 fun i => ⟪u a x, w a x i⟫ : RealFourSpace)) := by
  refine ⟨fun a => contDiffOn_toLp fun i => ?_, fun a b x hx => ?_⟩
  · exact (hu.1 a).inner ℝ ((contDiffOn_piLp_iff.1 (hw.1 a)) i)
  · have h1 := hu.2 a b x hx
    have h2 := hw.2 a b x hx
    have hi := (hasSmoothSectionCalculus_of_fact G κ κ).inner_apply_apply_eq hκ a b x hx
    ext i
    simp only [TransitionCocycle.cotangentTensor, TransitionCocycle.trivial] at h2 ⊢
    rw [h1, h2]
    simp [cotangentTensorMap_apply, inner_sum, inner_smul_right, hi]

variable {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem eq_zero_of_infinitesimalAction_of_deformation_fst_eq_zero [Fact DeformationExpansion] [Fact IntegralDivergenceEqZero] (hX : B.configCocycle.IsOrthogonalCocycle) (hAd : B.adjointCocycle.IsOrthogonalCocycle) (M : CompatibleMetric B)
    (z : Configuration 𝒜 2 2 RepresentationSpace) (v : 𝒜.LocalFamily FieldSpace) (hv : B.configCocycle.IsSmoothSection v) (ξ : 𝒜.LocalFamily GaugeAlgebra) (hξ : B.adjointCocycle.IsSmoothSection ξ)
    (hvξ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, v a x = bifundamentalDoubletFirstRep.infinitesimalGaugeAction (M.frame a) (z.potential a) (z.matterField a) (ξ a) x)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings (M.frame a) (z.potential a) (z.matterField a) (v a) x).fst.fst = 0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, v a x = 0 := by
  set G := M.frameGeometry with hG
  have hC := hasSmoothSectionCalculus_of_fact G (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle
  have hvf : (B.adjointCocycle.cotangentTensor G).IsSmoothSection (fun a x => (v a x).fst) := (hasSmoothSectionCalculus_of_fact G B.configCocycle (B.cotangentTensorCocycle B.adjointCocycle)).isSmoothSection_map hC.hom_orthogonalSumFst hv
  have hpair := isSmoothSection_inner_components G B.adjointCocycle hAd hξ hvf
  have hdiv := integralDivergenceEqZero_of_fact G _ hpair
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖v a x‖ ^ 2 = -1 *
      divergence (G.frame a) (0 : Connection ℝ) (fun y => (WithLp.toLp 2 fun i => ⟪ξ a y, (v a y).fst i⟫ : RealFourSpace)) x := by
    intro a x hx
    have hU : 𝒜.chartTarget a ∈ 𝓝 x := (M.frame_isSmoothOn a).isOpen.mem_nhds hx
    have hg := deformationExpansion_of_fact.inner_infinitesimalGaugeAction_add_inner_eq_neg_divergence (P := bifundamentalDoubletFirstRep) firstRepCouplings (e := M.frame a) (A := z.potential a) (Φ := z.matterField a) (ξ := ξ a) (u := v a) (x := x)
      (((hξ.1 a).contDiffAt hU).differentiableAt (by simp))
      (((hv.1 a).contDiffAt hU).differentiableAt (by simp))
    rw [h0 a x hx, inner_zero_right, add_zero, ← hvξ a x hx, real_inner_self_eq_norm_sq] at hg
    rw [hg, neg_one_mul]; rfl
  have hf := ((hasSmoothSectionCalculus_of_fact G B.configCocycle B.configCocycle).isSmooth_norm_sq hX hv).2.1
  have hM := measureProperties_of_fact G
  have e1 : G.integral (fun a x => ‖v a x‖ ^ 2) = 0 := by
    rw [hM.integral_congr hpt, hM.integral_const_mul]
    simp only at hdiv
    rw [hdiv, mul_zero]
  have hz := hM.eq_zero_of_integral_nonpos hf (fun a x _ => sq_nonneg _) e1.le
  intro a x hx
  simpa using hz a x hx

end DeformationVanishing
open DeformationVanishing PlanarFieldEquations DeckPeriodicTubeSolutions

theorem isRegular_of_deformationExpansion [Fact DeformationOperatorProperties] [Fact LocalOperatorsExist] [Fact DeformationExpansion] [Fact IntegralDivergenceEqZero] [Fact BundleCocyclesOrthogonal] : RegularOfKernelTangent := by
  intro X _ _ _ _ _ _ _ 𝒜 B M N z hN hind hsol _ hker
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hRT : DeformationOperatorProperties := Fact.out
  have hMk : LocalOperatorsExist := Fact.out
  have hKV : BundleCocyclesOrthogonal := Fact.out
  obtain ⟨hK1, -, hK3, -⟩ := hKV X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B
  obtain ⟨⟨T, hT⟩, -, hT3, -, -⟩ := hRT X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B M firstRepCouplings N hN z hsol.1
  refine ⟨T, hT, (hT3 T hT).2.2 hind ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hTv
  have hsplit : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings (M.frame a) (z.potential a) (z.matterField a) (v.1 a) x).fst.fst = 0 ∧
      periodicLinearizedEquations (M.frame a) (N a) (z.toFields a) (v.1 a) x = 0 := by
    intro a x hx
    have h := hT v a x hx
    rw [hTv] at h
    exact eq_zero_of_sub_fold_eq_zero _ _ h.symm
  obtain ⟨ξ, hξ, hvξ⟩ := hker v.1 v.2.1 fun a x hx => (hsplit a x hx).2
  have hz := eq_zero_of_infinitesimalAction_of_deformation_fst_eq_zero hK1 hK3 M z v.1 v.2.1 ξ hξ (fun a x hx => hvξ a x hx) fun a x hx => (hsplit a x hx).1
  exact (hMk X 𝒜 _ B.configCocycle hK1 _ B.configCocycle hK1).1 v 0 fun a x hx => hz a x hx

instance instFactEllipticRegularity
    [Fact DeformationOperatorProperties] [Fact LocalOperatorsExist] [Fact DeformationExpansion] [Fact IntegralDivergenceEqZero] [Fact BundleCocyclesOrthogonal] : Fact RegularOfKernelTangent :=
  ⟨isRegular_of_deformationExpansion⟩

end MonopoleEquations
