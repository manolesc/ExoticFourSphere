import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantPathDegree

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem eventuallyEq_of_eqOnTargets {α : Type} {f g : 𝒜.LocalFamily α} (h : 𝒜.EqOnTargets f g) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    f a =ᶠ[𝓝 x] g a :=
  (h a).eventuallyEq_of_mem ((isOpen_chartTarget a).mem_nhds hx)

theorem mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a := hx.1

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem isSmoothSection_congr {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u u' : 𝒜.LocalFamily W} (h : κ.IsSmoothSection u) (he : 𝒜.EqOnTargets u u') : κ.IsSmoothSection u' :=
  ⟨fun a => (h.1 a).congr (fun x hx => (he a hx).symm), fun a b x hx => by
    rw [← he a (mem_chartTarget_of_mem_overlap hx), ← he b (transition_mem_chartTarget hx)]; exact h.2 a b x hx⟩

theorem isSmoothConfiguration_congr [Fact HasSmoothOperations] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {cf cf' : Configuration 𝒜 r s V} (h : M.IsSmoothConfiguration cf)
    (hA : 𝒜.EqOnTargets cf.potential cf'.potential) (hΦ : 𝒜.EqOnTargets cf.matterField cf'.matterField) : M.IsSmoothConfiguration cf' :=
  ⟨((@Fact.out HasSmoothOperations _) M 0 hP).isConnection_congr h.isConnection (fun a x hx => (hA a hx).symm), isSmoothSection_congr h.isSmoothSection hΦ⟩

theorem curvatureResidual_congr (c : GaugeFactor r s → ℝ) (e : Frame) {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {x : RealFourSpace}
    (hA : A =ᶠ[𝓝 x] A') (hΦ : Φ x = Φ' x) : P.curvatureResidual c e A Φ x = P.curvatureResidual c e A' Φ' x := by
  have hd : ∀ i j, e.directionalDeriv i (fun y => A y j) x = e.directionalDeriv i (fun y => A' y j) x := fun i j =>
    CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq rfl (hA.fun_comp (fun w => w j)) i
  have hx : A x = A' x := hA.eq_of_nhds
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength, hd, hx, hΦ]

theorem chiralOperator_congr (e : Frame) {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {x : RealFourSpace}
    (hA : A x = A' x) (hΦ : Φ =ᶠ[𝓝 x] Φ') : P.chiralOperator e A Φ x = P.chiralOperator e A' Φ' x := by
  have hd : ∀ i, e.directionalDeriv i Φ x = e.directionalDeriv i Φ' x := fun i => CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq rfl hΦ i
  have hx : Φ x = Φ' x := hΦ.eq_of_nhds
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, hd, hA, hx]

theorem isPerturbedSolution_congr (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (N : 𝒜.LocalFamily (V → EquationFibre r s V))
    {cf cf' : Configuration 𝒜 r s V} (h : M.IsPerturbedSolution c η N cf) (h' : M.IsSmoothConfiguration cf')
    (hA : 𝒜.EqOnTargets cf.potential cf'.potential) (hΦ : 𝒜.EqOnTargets cf.matterField cf'.matterField) : M.IsPerturbedSolution c η N cf' := by
  refine ⟨h', fun a x hx => ?_⟩
  rw [← curvatureResidual_congr c (M.frame a) (eventuallyEq_of_eqOnTargets hA hx) (hΦ a hx), ← chiralOperator_congr (M.frame a) (hA a hx) (eventuallyEq_of_eqOnTargets hΦ hx),
    ← hΦ a hx]
  exact h.2 a x hx

theorem infinitesimalGaugeAction_congr (e : Frame) {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s) {x : RealFourSpace}
    (hA : A x = A' x) (hΦ : Φ x = Φ' x) : P.infinitesimalGaugeAction e A Φ ξ x = P.infinitesimalGaugeAction e A' Φ' ξ x := by
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, adjointConnection, hA, hΦ]

theorem gaugeTransform_congr (M : CompatibleMetric B) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) {cf cf' : Configuration 𝒜 r s V}
    (hA : 𝒜.EqOnTargets cf.potential cf'.potential) (hΦ : 𝒜.EqOnTargets cf.matterField cf'.matterField) :
    𝒜.EqOnTargets (M.applyGauge g cf).potential (M.applyGauge g cf').potential ∧ 𝒜.EqOnTargets (M.applyGauge g cf).matterField (M.applyGauge g cf').matterField :=
  ⟨fun a x hx => by simp only [CompatibleMetric.applyGauge, gaugeTransform, hA a hx], fun a x hx => by simp only [CompatibleMetric.applyGauge, hΦ a hx]⟩

theorem isIrreducible_congr (M : CompatibleMetric B) {cf cf' : Configuration 𝒜 r s V} (h : M.HasTrivialStabilizer cf)
    (hA : 𝒜.EqOnTargets cf.potential cf'.potential) (hΦ : 𝒜.EqOnTargets cf.matterField cf'.matterField) : M.HasTrivialStabilizer cf' := by
  refine ⟨fun ξ hξ h0 => h.1 ξ hξ (fun a x hx => ?_), fun g hg h1 h2 => h.2 g hg (fun a x hx => ?_)
    (fun a x hx => ?_)⟩
  · rw [infinitesimalGaugeAction_congr (M.frame a) (ξ a) (hA a hx) (hΦ a hx)]; exact h0 a x hx
  · rw [hA a hx, h1 a hx]; exact ((gaugeTransform_congr M g hA hΦ).1 a hx).symm
  · rw [hΦ a hx, h2 a hx]; exact ((gaugeTransform_congr M g hA hΦ).2 a hx).symm

theorem deformationOperator_congr (c : GaugeFactor r s → ℝ) (e : Frame) (A A' : GaugePotential r s) (Φ Φ' : RealFourSpace → V)
    (u : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (x : RealFourSpace) (hA : A x = A' x) (hΦ : Φ x = Φ' x) :
    P.deformationOperator c e A Φ u x = P.deformationOperator c e A' Φ' u x := by
  simp only [QuaternionicRepresentation.deformationOperator, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.chiralOperator, adjointConnection, QuaternionicRepresentation.positiveSpinorConnection, Connection.cotangentTensor, hA, hΦ]

theorem isDeformationOperator_congr (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)) {cf cf' : Configuration 𝒜 r s V}
    (hA : 𝒜.EqOnTargets cf.potential cf'.potential) (hΦ : 𝒜.EqOnTargets cf.matterField cf'.matterField) (T : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections) :
    M.IsDeformationOperator c N cf T ↔ M.IsDeformationOperator c N cf' T := by
  have key : ∀ (v : 𝒜.LocalFamily (ConfigurationFibre r s V)) a, ∀ x ∈ 𝒜.chartTarget a, P.deformationOperator c (M.frame a) (cf.potential a) (cf.matterField a) (v a) x -
      EquationFibre.toGaugeFixedEquationFibre (fderiv ℝ (N a x) (cf.matterField a x) (v a x).snd) =
      P.deformationOperator c (M.frame a) (cf'.potential a) (cf'.matterField a) (v a) x -
      EquationFibre.toGaugeFixedEquationFibre (fderiv ℝ (N a x) (cf'.matterField a x) (v a x).snd) := fun v a x hx => by
    rw [deformationOperator_congr c (M.frame a) _ _ _ _ (v a) x (hA a hx) (hΦ a hx), hΦ a hx]
  constructor
  · intro h v a x hx; rw [h v a x hx]; exact key v.1 a x hx
  · intro h v a x hx; rw [h v a x hx]; exact (key v.1 a x hx).symm

theorem isRegular_congr (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)) {cf cf' : Configuration 𝒜 r s V}
    (hA : 𝒜.EqOnTargets cf.potential cf'.potential) (hΦ : 𝒜.EqOnTargets cf.matterField cf'.matterField) : M.IsRegular c N cf ↔ M.IsRegular c N cf' := by
  unfold CompatibleMetric.IsRegular
  simp only [isDeformationOperator_congr M c N hA hΦ]

theorem configurationRelativeSign_congr (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)) {cf cf' d d' : Configuration 𝒜 r s V}
    (hA : 𝒜.EqOnTargets cf.potential cf'.potential) (hΦ : 𝒜.EqOnTargets cf.matterField cf'.matterField) (hA' : 𝒜.EqOnTargets d.potential d'.potential) (hΦ' : 𝒜.EqOnTargets d.matterField d'.matterField) :
    M.configurationRelativeSign c N cf d = M.configurationRelativeSign c N cf' d' := by
  unfold CompatibleMetric.configurationRelativeSign
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun σ σ' T T' h3 h4 h5 h6 => h1 σ σ' T T' h3 h4 ((isDeformationOperator_congr M c N hA hΦ T).2 h5)
      ((isDeformationOperator_congr M c N hA' hΦ' T').2 h6)) h2
  · exact absurd (fun σ σ' T T' h3 h4 h5 h6 => h2 σ σ' T T' h3 h4 ((isDeformationOperator_congr M c N hA hΦ T).1 h5)
      ((isDeformationOperator_congr M c N hA' hΦ' T').1 h6)) h1
  · rfl

end ConstantPathDegree
end MonopoleEquations
