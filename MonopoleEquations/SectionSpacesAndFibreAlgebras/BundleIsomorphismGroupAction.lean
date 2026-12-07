import MonopoleEquations.SectionSpacesAndFibreAlgebras.BundleIsoNaturality
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeTransformDeformationOperator
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BundleIsomorphismNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem isBundleIsomorphism_symm {B₁ B₂ : LiftedPrincipalBundle P 𝒜} {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (H : IsBundleIsomorphism B₁ B₂ h) :
    IsBundleIsomorphism B₂ B₁ (fun a x => star (h a x)) := by
  refine ⟨fun a => ⟨(starCLM r s).contDiff.comp_contDiffOn (H.1 a).contDiffOn,
    fun x hx => Unitary.star_mem ((H.1 a).mem_unitary x hx)⟩, fun a b x hx => ?_⟩
  have e := H.2 a b x hx
  have ua := (H.1 a).mem_unitary x hx.1
  have ub := (H.1 b).mem_unitary _ (transition_mem_chartTarget hx)
  calc star (h a x) * SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x
      = star (h a x) * SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x * (h b (𝒜.transition a b x) * star (h b (𝒜.transition a b x))) := by
        rw [Unitary.mul_star_self_of_mem ub, mul_one]
    _ = star (h a x) * (SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x * h b (𝒜.transition a b x)) * star (h b (𝒜.transition a b x)) := by
        simp only [mul_assoc]
    _ = star (h a x) * (h a x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x) * star (h b (𝒜.transition a b x)) := by rw [← e]
    _ = SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x * star (h b (𝒜.transition a b x)) := by
        rw [← mul_assoc (star (h a x)), Unitary.star_mul_self_of_mem ua, one_mul]

theorem isBundleIsomorphism_trans {B₁ B₂ B₃ : LiftedPrincipalBundle P 𝒜} {h h' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (H : IsBundleIsomorphism B₁ B₂ h)
    (H' : IsBundleIsomorphism B₂ B₃ h') : IsBundleIsomorphism B₁ B₃ (fun a x => h' a x * h a x) := by
  refine ⟨fun a => ⟨(H'.1 a).contDiffOn.mul (H.1 a).contDiffOn,
    fun x hx => Submonoid.mul_mem _ ((H'.1 a).mem_unitary x hx) ((H.1 a).mem_unitary x hx)⟩, fun a b x hx => ?_⟩
  calc h' a x * h a x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x = h' a x * (h a x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x) := by rw [mul_assoc]
    _ = h' a x * SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x * h b (𝒜.transition a b x) := by rw [H.2 a b x hx, mul_assoc]
    _ = SpinGaugeMonoid.gaugePart (B₃.liftedTransition a b) x * (h' b (𝒜.transition a b x) * h b (𝒜.transition a b x)) := by
        rw [H'.2 a b x hx, mul_assoc]

theorem hasSameSpinTransitions_of_common_left {B B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h1 : HasSameSpinTransitions B B₁) (h2 : HasSameSpinTransitions B B₂) : HasSameSpinTransitions B₁ B₂ := fun a b x hx =>
  ⟨(h2 a b x hx).1.trans (h1 a b x hx).1.symm, (h2 a b x hx).2.trans (h1 a b x hx).2.symm⟩

theorem integral_congr_of_frame_eq [MeasurableSpace X] {G G' : OrthonormalFrameMetric 𝒜} (he : G.frame = G'.frame) {f f' : 𝒜.LocalFamily ℝ}
    (hf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = f' a x) : G.integral f = G'.integral f' := by
  have hμ : G.frameVolumeMeasure = G'.frameVolumeMeasure := by unfold OrthonormalFrameMetric.frameVolumeMeasure; rw [he]
  have hg : 𝒜.globalize f = 𝒜.globalize f' := funext fun p =>
    hf _ _ ((𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec)
  unfold OrthonormalFrameMetric.integral; rw [hμ, hg]

theorem inner_groupAction_of_mem_unitary (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v w : V) :
    ⟪P.groupAction g v, P.groupAction g w⟫ = ⟪v, w⟫ := by
  rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
    hP.groupAction_one]; rfl

theorem norm_groupAction_of_mem_unitary (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    ‖P.groupAction g v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_groupAction_of_mem_unitary hP hg, ← norm_eq_sqrt_real_inner]

theorem blockProjection_groupAction {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) (g : GaugeAmbientAlgebra r s) (v : V) :
    E.blockProjection β (P.groupAction g v) = P.groupAction g (E.blockProjection β v) := by
  have := congrArg (fun L : V →L[ℝ] V => L v) ((hE.blocks.isEquivariantProjection β).2.2.2 g)
  simpa using this

theorem weightOperator_groupAction {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ) (g : GaugeAmbientAlgebra r s) (v : V) :
    E.weightOperator n (P.groupAction g v) = P.groupAction g (E.weightOperator n v) := by
  unfold BlockWeightedExtension.weightOperator
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun β _ => by rw [blockProjection_groupAction hE]

theorem blockSqNorms_congr_of_unitary (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) [MeasurableSpace X] {B₁ B₂ : LiftedPrincipalBundle P 𝒜}
    (M₁ : CompatibleMetric B₁) (M₂ : CompatibleMetric B₂) (he : M₂.frame = M₁.frame) (c₁ c₂ : Configuration 𝒜 r s V) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hu : ∀ a, ∀ x ∈ 𝒜.chartTarget a, h a x ∈ unitary (GaugeAmbientAlgebra r s))
    (hΦ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, c₂.matterField a x = P.groupAction (h a x) (c₁.matterField a x)) : E.blockSqNorms M₂ c₂ = E.blockSqNorms M₁ c₁ :=
  funext fun β => integral_congr_of_frame_eq he fun a x hx => by rw [hΦ a x hx, blockProjection_groupAction hE, norm_groupAction_of_mem_unitary hP (hu a x hx)]

theorem momentMap_groupAction [Fact FieldEquationTransitionCovariance] (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (τ : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap τ (P.groupAction g v) (P.groupAction g w) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (P.scaledMomentMap τ v w) := by
  have := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary (P := P) (k := ((1, 1, g) : SpinGaugeMonoid r s)) hP
    (AtlasGaugeEquivariance.mk_one_one_mem_unitary hg)).2.2.2.2.2.2.2 τ v w
  rw [AtlasGaugeEquivariance.positiveAction_one_one P hP] at this
  exact this

theorem selfDualFieldStrength_of_gaugeTransform [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    {A A' : GaugePotential r s} (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) (hA' : ContDiffOn ℝ ∞ A' U)
    (hAA : ∀ x ∈ U, A x = gaugeTransform e g A' x) : ∀ x ∈ U,
    selfDualFieldStrength e A x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x)) (selfDualFieldStrength e A' x) ∧
      (∀ f, topologicalChargeDensity f (fieldStrength e A x) = topologicalChargeDensity f (fieldStrength e A' x)) ∧ ‖selfDualFieldStrength e A x‖ = ‖selfDualFieldStrength e A' x‖ := by
  intro x hx
  obtain ⟨htr, htA⟩ := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary
  have hAA' : ∀ x ∈ U, A x = transitionPotential e id (fun y => ((1, 1, g y) : SpinGaugeMonoid r s)) A' x := fun y hy => by
    rw [htA]; exact hAA y hy
  have h := (Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition htr hA' hAA' x hx
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem chiralOperator_of_gaugeTransform [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V}
    (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) (hA' : ContDiffOn ℝ ∞ A' U) (hΦ' : ContDiffOn ℝ ∞ Φ' U)
    (hDΦ' : ContDiffOn ℝ ∞ (P.chiralOperator e A' Φ') U)
    (hAA : ∀ x ∈ U, A x = gaugeTransform e g A' x) (hΦΦ : ∀ x ∈ U, Φ x = P.groupAction (g x) (Φ' x)) :
    ∀ x ∈ U, P.chiralOperator e A Φ x = P.groupAction (g x) (P.chiralOperator e A' Φ' x) ∧
      P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x = P.groupAction (g x) (P.chiralOperatorAdjoint e A' (P.chiralOperator e A' Φ') x) := by
  obtain ⟨htr, htA⟩ := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary
  have hAA' : ∀ x ∈ U, A x = transitionPotential e id (fun y => ((1, 1, g y) : SpinGaugeMonoid r s)) A' x := fun y hy => by
    rw [htA]; exact hAA y hy
  have hΦP : ∀ x ∈ U, Φ x = P.positiveAction (((1, 1, g x) : SpinGaugeMonoid r s)) (Φ' (id x)) := fun y hy => by
    rw [AtlasGaugeEquivariance.positiveAction_one_one P hP]; exact hΦΦ y hy
  have h1 := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition hP htr hA' hΦ' hAA').1 hΦP
  have hD : ∀ x ∈ U, P.chiralOperator e A Φ x = P.negativeAction (((1, 1, g x) : SpinGaugeMonoid r s)) (P.chiralOperator e A' Φ' (id x)) :=
    fun x hx => (h1 x hx).1
  have h2 := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition hP htr hA' hDΦ' hAA').2 hD
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [(h1 x hx).1, AtlasGaugeEquivariance.negativeAction_one_one P hP]; rfl
  · rw [h2 x hx, AtlasGaugeEquivariance.positiveAction_one_one P hP]; rfl

variable [FiniteDimensional ℝ V]
theorem positiveGaugeAction_sum [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {N : ℕ} (g : GaugeAmbientAlgebra r s) (γ : Fin N → ℝ)
    (v : Fin N → DeformationDomainFiber r s V) : P.positiveGaugeAction g (∑ i, γ i • v i) = ∑ i, γ i • P.positiveGaugeAction g (v i) := by
  obtain ⟨Gp, -, -, -, -, -, hGp, -⟩ := ((Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP).2.2.2.2.2.2.2.1
  rw [← hGp, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hGp]

end BundleIsomorphismNaturality
end MonopoleEquations
