import MonopoleEquations.LinearizationLimits.WeightOperatorBoundForSolutions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedDensityMaxBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem selfDualCurvature_eq_of_isSolution {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V p.numWords)
    (hz : z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    selfDualFieldStrength ((𝒟.metric z.time).frame a) (z.configuration.potential a) x = 𝒟.perturbation z.time a x + (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.curvatureParameter a x).snd.snd +
      P.scaledMomentMap (𝒟.coupling z.time) (p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) (z.configuration.matterField a x)) (z.configuration.matterField a x) := by
  have := hz.curvature_eq a x hx
  simp only [BlockWeightedExtension.selfDualCurvatureMinusMoment] at this
  rw [← this]
  show selfDualFieldStrength ((𝒟.metric z.time).frame a) (z.configuration.potential a) x = selfDualFieldStrength ((𝒟.metric z.time).frame a) (z.configuration.potential a) x - _ + _
  abel

theorem localSelfDualCurvature_isNormBoundedBy_of_isSolution [Fact BlockWeightedExtensionIdentities] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)
    (p : ThickeningChoice 𝒜 r s V) (hE : p.extension.IsAdmissible P) (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V p.numWords)
    (hz : z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation) {A T H Cμ C0 : ℝ}
    (hUγF : 𝒜.IsNormBoundedBy (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.curvatureParameter) (1 / (1 + A))) (hA0 : 0 ≤ A)
    (hτ : ∀ f, |𝒟.coupling z.time f| ≤ T) (hT : 0 ≤ T)
    (hCμ0 : 0 ≤ Cμ) (hCμ : ∀ n v, ‖P.scaledMomentMap 1 (p.extension.weightOperator n v) v‖ ≤ Cμ * ⟪p.extension.weightOperator n v, v⟫)
    (hη : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖𝒟.perturbation z.time a x‖ ≤ H)
    (hf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ⟪p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) (z.configuration.matterField a x), z.configuration.matterField a x⟫ ≤ C0) :
    𝒜.IsNormBoundedBy ((𝒟.metric z.time).localSelfDualCurvature z.configuration.potential) (H + 1 + T * (Cμ * C0)) := by
  have hθ : 1 / (1 + A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  intro a x hx
  show ‖selfDualFieldStrength ((𝒟.metric z.time).frame a) (z.configuration.potential a) x‖ ≤ _
  rw [selfDualCurvature_eq_of_isSolution 𝒟 p B' z hz a x hx]
  set w := p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration)
  have h1 := norm_scaledMomentMap_le hT hτ (P := P) (w (z.configuration.matterField a x)) (z.configuration.matterField a x)
  have h2 := hCμ (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) (z.configuration.matterField a x)
  have h3 : Cμ * ⟪w (z.configuration.matterField a x), z.configuration.matterField a x⟫ ≤ Cμ * C0 := mul_le_mul_of_nonneg_left (hf a x hx) hCμ0
  have h4 : ‖(p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.curvatureParameter a x).snd.snd‖ ≤ 1 := (norm_snd_snd_le _).trans ((hUγF a x hx).trans hθ)
  have h5 := norm_add₃_le (a := 𝒟.perturbation z.time a x) (b := (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.curvatureParameter a x).snd.snd)
    (c := P.scaledMomentMap (𝒟.coupling z.time) (w (z.configuration.matterField a x)) (z.configuration.matterField a x))
  have h6 : T * ‖P.scaledMomentMap 1 (w (z.configuration.matterField a x)) (z.configuration.matterField a x)‖ ≤ T * (Cμ * C0) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) hT
  linarith [hη a x hx]

theorem neg_mul_le_inner_divCovariantDeriv_of_isSolution [Fact BlockWeightedExtensionIdentities] [Fact SpinorSecondOrderCurvatureIdentities] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)
    (p : ThickeningChoice 𝒜 r s V) (hE : p.extension.IsAdmissible P) (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V p.numWords)
    (hz : z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation) {A Cg C1 K Cmv : ℝ}
    (hUγ : 𝒜.IsNormBoundedBy (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.spinorParameter) (1 / (1 + A))) (hA0 : 0 ≤ A)
    (hsc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |((𝒟.metric z.time).frame a).scalarCurvature x| ≤ Cg)
    (hF : 𝒜.IsNormBoundedBy ((𝒟.metric z.time).localSelfDualCurvature z.configuration.potential) C1) (hK0 : 0 ≤ K) (hK : ∀ v w : V, ‖P.scaledMomentMap 1 v w‖ ≤ K * (‖v‖ * ‖w‖))
    (hCmv : Cg / 4 + C1 * K + 1 ≤ Cmv) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, -(Cmv * (1 + ‖z.configuration.matterField a x‖ ^ 2)) ≤
      ⟪divCovariantDeriv ((𝒟.metric z.time).frame a) (P.positiveSpinorConnection ((𝒟.metric z.time).frame a) (z.configuration.potential a)) (z.configuration.matterField a) x, z.configuration.matterField a x⟫ := by
  obtain ⟨-, -, -, -, -, -, hcl, -⟩ := (Fact.out : BlockWeightedExtensionIdentities) _ _ V P 1 hP p.extension hE
  have hθ : 1 / (1 + A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  intro a x hx
  have hc := hz.isSmoothConfiguration
  have hW := (@Fact.out SpinorSecondOrderCurvatureIdentities _).chiralOperatorAdjoint_comp_eq hP (((B'.metric 𝒟.metric) z.time).frame_isSmoothOn a) (hc.isConnection.smooth a)
    (hc.isSmoothSection.1 a) x hx
  rw [hz.chiralOperatorAdjoint_chiralOperator_eq a x hx] at hW
  set Φ := z.configuration.matterField a x
  set Ug := (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.spinorParameter a x).fst
  set F := selfDualFieldStrength ((𝒟.metric z.time).frame a) (z.configuration.potential a) x
  set sc := ((𝒟.metric z.time).frame a).scalarCurvature x
  have hL : divCovariantDeriv ((𝒟.metric z.time).frame a) (P.positiveSpinorConnection ((𝒟.metric z.time).frame a) (z.configuration.potential a)) (z.configuration.matterField a) x =
      (sc / 4) • Φ + P.imQuaternionTensorAction (fun b => F b) Φ - Ug := by
    have : Ug = -divCovariantDeriv ((𝒟.metric z.time).frame a) (P.positiveSpinorConnection ((𝒟.metric z.time).frame a) (z.configuration.potential a)) (z.configuration.matterField a) x + (sc / 4) • Φ +
      P.imQuaternionTensorAction (fun b => F b) Φ := hW
    rw [this]; abel
  rw [hL, inner_sub_left, inner_add_left, real_inner_smul_left, hcl, real_inner_self_eq_norm_sq]
  have nΦ := norm_nonneg Φ
  have i1 : -(Cg / 4) * ‖Φ‖ ^ 2 ≤ sc / 4 * ‖Φ‖ ^ 2 := by
    have := neg_abs_le sc; have := hsc a x hx; nlinarith [sq_nonneg ‖Φ‖]
  have i2 : -(C1 * (K * (‖Φ‖ * ‖Φ‖))) ≤ ⟪F, P.scaledMomentMap 1 Φ Φ⟫ := by
    have h1 := abs_real_inner_le_norm F (P.scaledMomentMap 1 Φ Φ)
    have h2 := neg_abs_le (⟪F, P.scaledMomentMap 1 Φ Φ⟫)
    have h3 : ‖F‖ * ‖P.scaledMomentMap 1 Φ Φ‖ ≤ C1 * (K * (‖Φ‖ * ‖Φ‖)) :=
      mul_le_mul (hF a x hx) (hK Φ Φ) (norm_nonneg _) ((norm_nonneg _).trans (hF a x hx))
    linarith
  have i3 : ⟪Ug, Φ⟫ ≤ 1 + ‖Φ‖ ^ 2 := by
    have h1 := real_inner_le_norm Ug Φ
    have h2 : ‖Ug‖ ≤ 1 := (WithLp.norm_fst_le _ _).trans ((hUγ a x hx).trans hθ)
    have h3 : ‖Ug‖ * ‖Φ‖ ≤ 1 * ‖Φ‖ := mul_le_mul_of_nonneg_right h2 nΦ
    nlinarith [sq_nonneg (‖Φ‖ - 1)]
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (hF a x hx)
  have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hsc a x hx)
  have hCmv0 : 0 ≤ Cmv := by nlinarith [mul_nonneg hC1 hK0]
  have : (Cg / 4 + C1 * K + 1) * (1 + ‖Φ‖ ^ 2) ≤ Cmv * (1 + ‖Φ‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hCmv (by positivity)
  nlinarith [mul_nonneg hC1 hK0, sq_nonneg ‖Φ‖]

end WeightedDensityMaxBound
end MonopoleEquations
