import MonopoleEquations.LinearizationLimits.WeightOperatorInnerBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedDensityMaxBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem isContinuous_const_mul {f : 𝒜.LocalFamily ℝ} (c : ℝ) (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous (fun a x => c * f a x) :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

theorem norm_snd_snd_le {W₁ W₂ W₃ : Type} [NormedAddCommGroup W₁] [NormedAddCommGroup W₂] [NormedAddCommGroup W₃]
    (v : WithLp 2 (W₁ × WithLp 2 (W₂ × W₃))) : ‖v.snd.snd‖ ≤ ‖v‖ :=
  (WithLp.norm_snd_le _ _).trans (WithLp.norm_snd_le _ _)

theorem inner_weightOperator_matterField_le_of_isSolution [Fact BlockWeightedExtensionIdentities] [Fact BilinearProductRule] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact SpinorSecondOrderCurvatureIdentities] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)
    (p : ThickeningChoice 𝒜 r s V) (hE : p.extension.IsAdmissible P) (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V p.numWords)
    (hz : z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation) {A m cp Cg H Cμ C0 : ℝ}
    (hUγ : 𝒜.IsNormBoundedBy (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.spinorParameter) (1 / (1 + A)))
    (hUγF : 𝒜.IsNormBoundedBy (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.curvatureParameter) (1 / (1 + A)))
    (hA0 : 0 ≤ A) (hwA : ∀ v, ‖p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) v‖ ^ 2 ≤
      A * ⟪p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) v, v⟫)
    (hm : 0 < m) (hτ : ∀ f, m ≤ 𝒟.coupling z.time f)
    (hcp : 0 < cp) (hprop : ∀ n v, cp * ⟪p.extension.weightOperator n v, v⟫ ^ 2 ≤ ‖P.scaledMomentMap 1 (p.extension.weightOperator n v) v‖ ^ 2)
    (hCμ0 : 0 ≤ Cμ) (hCμ : ∀ n v, ‖P.scaledMomentMap 1 (p.extension.weightOperator n v) v‖ ≤ Cμ * ⟪p.extension.weightOperator n v, v⟫)
    (hCg : 0 ≤ Cg) (hsc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |((𝒟.metric z.time).frame a).scalarCurvature x| ≤ Cg)
    (hH : 0 ≤ H) (hη : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖𝒟.perturbation z.time a x‖ ≤ H)
    (hC0 : max 1 ((Cg / 4 + (H + 1) * Cμ + 2) / (m * cp)) ≤ C0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ⟪p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) (z.configuration.matterField a x), z.configuration.matterField a x⟫ ≤ C0 := by
  have hθ : 1 / (1 + A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  intro a x hx
  refine (inner_weightOperator_matterField_le_max hP hE (B'.metric 𝒟.metric z.time) z.configuration hz.isSmoothConfiguration (𝒟.coupling z.time) (𝒟.perturbation z.time)
    (fun a x => (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.curvatureParameter a x).snd.snd) (fun a x => (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.spinorParameter a x).fst)
    hz.curvature_eq hz.chiralOperatorAdjoint_chiralOperator_eq hm hτ hcp hprop hCg hH hCμ0 hA0 hCμ hsc hη
    (fun a x hx => (norm_snd_snd_le _).trans ((hUγF a x hx).trans hθ))
    (fun a x hx => (WithLp.norm_fst_le _ _).trans (hUγ a x hx)) hwA a x hx).trans hC0

end WeightedDensityMaxBound
end MonopoleEquations
