import MonopoleEquations.LinearizationLimits.CurvatureEquationDerivLinearity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationLinearity

theorem chiralOperator_add_smul {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (e : Frame) (A : GaugePotential r s) {f g : RealFourSpace → V} (k : ℝ) {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    P.chiralOperator e A (fun y => f y + k • g y) x = P.chiralOperator e A f x + k • P.chiralOperator e A g x :=
  firstOrderOperator_add_smul _ _ _ k hf hg

theorem chiralOperatorAdjoint_add_smul {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (e : Frame) (A : GaugePotential r s) {f g : RealFourSpace → V} (k : ℝ) {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    P.chiralOperatorAdjoint e A (fun y => f y + k • g y) x = P.chiralOperatorAdjoint e A f x + k • P.chiralOperatorAdjoint e A g x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply]
  rw [firstOrderOperator_add_smul _ _ _ k hf hg]
  module

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isSmoothSection_curvatureEquationDeriv (hDG : DeformationOperatorGlobalProperties) (hMA : HasSmoothOperations) (hCA : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P)
    (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c) (τ : GaugeFactor r s → ℝ) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : B.configCocycle.IsSmoothSection u) : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (E.curvatureEquationDeriv M c u τ) := by
  obtain ⟨-, -, -, -, hWpI, hWnegI, hXI, -, hOps⟩ := hDG r s V X P 𝒜 B M hP
  have hA := hMA M τ hP
  have hS := hCA M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)
  have hPP := hCA M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  obtain ⟨hu1, hu2⟩ := (hXI u).1 hu
  have hχ : B.negativeFieldCocycle.IsSmoothSection fun a x => orthogonalSumMk (0 : V) ((u a x).fst) :=
    (hWnegI _).2 ⟨(hCA M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmoothSection_zero, hu1⟩
  have h1 : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x =>
      (codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (fun y => (u a y).fst) x).snd :=
    ((hWpI _).1 ((hOps c.potential hc.isConnection).2.2.2.1 _ hχ)).2.2
  have h2 := hA.isSmoothSection_scaledMomentMap (hPP.isSmoothSection_map (hom_sum_smul_projection hE (E.blockWeight (E.blockSqNorms M c))) hu2) hc.isSmoothSection
  have h3 := hA.isSmoothSection_scaledMomentMap (hPP.isSmoothSection_map (hom_sum_smul_projection hE (E.blockWeight (E.blockSqNorms M c))) hc.isSmoothSection) hu2
  have h4 := hA.isSmoothSection_scaledMomentMap (hPP.isSmoothSection_map (hom_sum_smul_projection hE fun β => fderiv ℝ E.blockWeight (E.blockSqNorms M c) (E.blockSqNormsDeriv M c u) β) hc.isSmoothSection) hc.isSmoothSection
  unfold BlockWeightedExtension.curvatureEquationDeriv
  exact hS.isSmoothSection_sub (hS.isSmoothSection_sub (hS.isSmoothSection_sub h1 h2) h3) h4

theorem isSmoothSection_chiralOperator_add_sum_action (hMA : HasSmoothOperations) (hCA : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
    (hc : M.IsSmoothConfiguration c) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : B.configCocycle.IsSmoothSection u) :
    B.negativeActionCocycle.IsSmoothSection fun a x => P.chiralOperator (M.frame a) (c.potential a) (fun y => (u a y).snd) x +
      ∑ i, P.symbol i (P.infinitesimalAction ((u a x).fst i) (c.matterField a x)) := by
  have hA := hMA M 1 hP
  have hd := hA.isSmoothSection_deformationOperator (c := c) (u := u) hc hu
  have h2 := (hCA M.frameGeometry ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) B.negativeActionCocycle).isSmoothSection_map
    (hCA M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.negativeActionCocycle).hom_orthogonalSumSnd hd
  refine (hCA M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmoothSection_congr h2 fun a x _ => ?_
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, orthogonalSumSnd]

theorem isSmoothSection_sum_action_chiralOperator (hDG : DeformationOperatorGlobalProperties) (hMA : HasSmoothOperations) (hCA : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
    (hc : M.IsSmoothConfiguration c) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : B.configCocycle.IsSmoothSection u) :
    B.positiveActionCocycle.IsSmoothSection fun a x => ∑ i, P.adjointSymbol i (P.infinitesimalAction ((u a x).fst i) (P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) x)) := by
  obtain ⟨-, -, -, hcpm, hWpI, hWnegI, hXI, -, -⟩ := hDG r s V X P 𝒜 B M hP
  have hA := hMA M 1 hP
  have hPP := hCA M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  obtain ⟨hu1, -⟩ := (hXI u).1 hu
  have hχ : B.negativeFieldCocycle.IsSmoothSection fun a x => orthogonalSumMk (P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
    (hWnegI _).2 ⟨hA.isSmoothSection_chiralOperator hc.isConnection hc.isSmoothSection, (hCA M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle).isSmoothSection_zero⟩
  have h := ((hWpI _).1 ((hcpm _ hu1).2 _ hχ)).1
  refine hPP.isSmoothSection_congr (hPP.isSmoothSection_neg h) fun a x _ => ?_
  simp only [adjointOperatorPerturbation_orthogonalSumMk_zero_fst, neg_neg]

end
end WordCombinationLinearity
end MonopoleEquations
