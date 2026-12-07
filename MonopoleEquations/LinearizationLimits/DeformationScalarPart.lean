import MonopoleEquations.LinearizationLimits.ScalarPartIntegralCalculus
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem smoothSectionCalculus [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') : TransitionCocycle.SmoothSectionCalculus G κ κ' := (@Fact.out HasSmoothSectionCalculus _) G κ κ'

def deformationScalarPart {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) (c : Configuration 𝒜 r s V) (w : 𝒜.LocalFamily (ConfigurationFibre r s V)) : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s) :=
  fun a x => (P.deformationOperator 0 (M₀.frame a) (c.potential a) (c.matterField a) (w a) x).fst.fst

def gaugeAlgebraComponent (σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s) := fun a x => (σ a x).snd.fst

theorem isSmoothSection_gaugeAlgebraComponent [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (hσ : B₀.positiveFieldCocycle.IsSmoothSection σ) : B₀.adjointCocycle.IsSmoothSection (gaugeAlgebraComponent σ) :=
  (((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B₀ M₀ hP).2.2.2.2.1 σ).mp hσ |>.2.1

theorem gaugeAlgebraComponent_mem_smoothSections [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (hσ : σ ∈ B₀.positiveFieldCocycle.smoothSections) : gaugeAlgebraComponent σ ∈ B₀.adjointCocycle.smoothSections :=
  ⟨isSmoothSection_gaugeAlgebraComponent hP M₀ hσ.1, fun a x hx => by simp [gaugeAlgebraComponent, hσ.2 a x hx]⟩

theorem isSmoothSection_deformationScalarPart [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀)
    {c : Configuration 𝒜 r s V} (hc : M₀.IsSmoothConfiguration c) {w : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hw : B₀.configCocycle.IsSmoothSection w) :
    B₀.adjointCocycle.IsSmoothSection (deformationScalarPart M₀ c w) := by
  have h1 := ((@Fact.out HasSmoothOperations _) M₀ 0 hP).isSmoothSection_deformationOperator (u := w) hc hw
  have h2 := (smoothSectionCalculus M₀.frameGeometry _ _).isSmoothSection_map (smoothSectionCalculus M₀.frameGeometry (B₀.adjointCocycle.orthogonalSum (B₀.selfDualCocycle B₀.adjointCocycle)) B₀.negativeActionCocycle).hom_orthogonalSumFst h1
  have h3 := (smoothSectionCalculus M₀.frameGeometry _ _).isSmoothSection_map (smoothSectionCalculus M₀.frameGeometry B₀.adjointCocycle (B₀.selfDualCocycle B₀.adjointCocycle)).hom_orthogonalSumFst h2
  exact h3

omit [FiniteDimensional ℝ V] [MeasurableSpace X] [BorelSpace X] in
theorem vanishesOn_deformationScalarPart [Fact AtlasPropertiesHold] {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) (c : Configuration 𝒜 r s V) {w : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    {O : Set X} (hO : IsOpen O) (hw : 𝒜.VanishesOn O w) : 𝒜.VanishesOn O (deformationScalarPart M₀ c w) := by
  intro a x hx
  refine deformationOperator_fst_fst_eq_zero_of_eventuallyEq_zero P _ _ _ ?_
  filter_upwards [((finiteAtlas_isAdmissible 𝒜).isOpen_chartImage O hO a).mem_nhds hx] with y hy using hw a y hy

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem norm_fst_sum_symbol_le (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    ‖(∑ i, e.directionalDeriv i f x • codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i w).fst‖ ≤
      (∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) * ‖covariantDeriv e (0 : Connection ℝ) f x‖ * ‖w‖ := by
  refine (WithLp.norm_fst_le _ _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul]
  have h1 : ‖e.directionalDeriv i f x‖ ≤ ‖covariantDeriv e (0 : Connection ℝ) f x‖ := by
    have := PiLp.norm_apply_le (covariantDeriv e (0 : Connection ℝ) f x) i
    simpa [covariantDeriv, covariantDerivAlong] using this
  calc ‖e.directionalDeriv i f x‖ * ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i w‖ ≤ ‖covariantDeriv e (0 : Connection ℝ) f x‖ * (‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖ * ‖w‖) :=
        mul_le_mul h1 ((codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i).le_opNorm w) (norm_nonneg _) (norm_nonneg _)
    _ = ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖ * ‖covariantDeriv e (0 : Connection ℝ) f x‖ * ‖w‖ := by ring

theorem exists_deformationScalarPart_eq_gaugeAlgebraComponent [Fact DeformationOperatorGaugePartSurjective] [Fact DeformationOperatorGlobalProperties] [Fact StandardRepresentationsCompatible] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary)
    {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) {c : Configuration 𝒜 r s V} (hc : M₀.IsSmoothConfiguration c)
    (hfree : ∀ ξ ∈ B₀.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M₀.frame a) (c.potential a) (c.matterField a) (ξ a) x = 0) → ξ = 0)
    {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hσ : σ ∈ B₀.positiveFieldCocycle.smoothSections) :
    ∃ v ∈ B₀.configCocycle.smoothSections, 𝒜.EqOnTargets (gaugeAlgebraComponent σ) (deformationScalarPart M₀ c v) ∧ ∃ K, 0 ≤ K ∧ 𝒜.IsNormBoundedBy v K ∧ 𝒜.IsNormBoundedBy (deformationScalarPart M₀ c v) K := by
  obtain ⟨v, hv, heq⟩ := ((@Fact.out DeformationOperatorGaugePartSurjective _) r s V X P 𝒜 B₀ M₀ hP c hc).1 hfree (gaugeAlgebraComponent σ) (gaugeAlgebraComponent_mem_smoothSections hP M₀ hσ)
  obtain ⟨⟨oAd, -, -, -, -, -, -, oX, -, -⟩, ⟨eAd, -, -, -, -, -, -, eX, -, -⟩, -, hV⟩ :=
    (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B₀ M₀ hP
  have vX : B₀.configCocycle.IsOrthogonalCocycle := eX ▸ hV _ _ oX
  have vAd : B₀.adjointCocycle.IsOrthogonalCocycle := eAd ▸ hV _ _ oAd
  obtain ⟨K1, h1⟩ := exists_isNormBoundedBy_of_isSmoothSection M₀.frameGeometry vX hv.1
  obtain ⟨K2, h2⟩ := exists_isNormBoundedBy_of_isSmoothSection M₀.frameGeometry vAd (gaugeAlgebraComponent_mem_smoothSections hP M₀ hσ).1
  refine ⟨v, hv, heq, max (max K1 K2) 0, le_max_right _ _, fun a x hx => (h1 a x hx).trans ?_,
    fun a x hx => ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [show deformationScalarPart M₀ c v a x = gaugeAlgebraComponent σ a x from (heq a hx).symm]
    exact (h2 a x hx).trans ((le_max_right _ _).trans (le_max_left _ _))

end DeformationScalarPartLimit
end MonopoleEquations
