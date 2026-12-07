import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.SectionSpacesAndFibreAlgebras.KernelPullbackFinrank
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.ThickenedKernelDimension

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem smoothSections_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem isSmoothConfigurationSection_configuration (hGE : GeometricSystemExists) (hGD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B) (t : ℝ) (u : B.configCocycle.smoothSections) :
    (𝒟.metric t).IsSmoothConfigurationSection (𝒟.configuration t u.1) := by
  obtain ⟨𝒮, h𝒮⟩ := hGE X 𝒜 r s V P hP B 𝒟
  have hc := ((hGD X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 t).1 u)
  refine ⟨hc, hc.isSmoothSection, fun a x hx => ?_⟩
  show (u.1 a x).snd = 0
  rw [u.2.2 a x hx]; rfl

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] [FiniteDimensional ℝ V] in
theorem wordCombination_add (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ γ' : StandardInnerSpace p.numWords) :
    p.wordCombination M c (γ + γ') = p.wordCombination M c γ + p.wordCombination M c γ' := by
  funext a x; simp [ThickeningChoice.wordCombination, add_smul, Finset.sum_add_distrib]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] [FiniteDimensional ℝ V] in
theorem wordCombination_smul (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (k : ℝ) (γ : StandardInnerSpace p.numWords) :
    p.wordCombination M c (k • γ) = k • p.wordCombination M c γ := by
  funext a x; simp [ThickeningChoice.wordCombination, mul_smul, Finset.smul_sum]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] [FiniteDimensional ℝ V] in
theorem wordCombination_neg (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ : StandardInnerSpace p.numWords) :
    p.wordCombination M c (-γ) = -p.wordCombination M c γ := by
  funext a x; simp [ThickeningChoice.wordCombination, Finset.sum_neg_distrib]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] [FiniteDimensional ℝ V] in
theorem wordCombination_single (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (i : Fin p.numWords) :
    p.wordCombination M c (EuclideanSpace.single i 1) = M.wordValue p.shift c (p.word i) := by
  funext a x; simp [ThickeningChoice.wordCombination]

def gaugeAlgebraComponentSection (hCoc : HasSmoothSectionCalculus) (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
    (hU : ∀ γ, p.wordCombination M c γ ∈ B.positiveFieldCocycle.smoothSections) : StandardInnerSpace p.numWords →ₗ[ℝ] (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).smoothSections where
  toFun γ := ⟨fun a x => (p.wordCombination M c γ a x).snd,
    (hCoc M.frameGeometry (B.positiveActionCocycle.orthogonalSum (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))) (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).isSmoothSection_map
      (hCoc M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).hom_orthogonalSumSnd
      (hU γ).1,
    fun a x hx => by show (p.wordCombination M c γ a x).snd = 0; rw [(hU γ).2 a x hx]; rfl⟩
  map_add' γ γ' := by
    apply Subtype.ext; funext a x; simp [wordCombination_add]
  map_smul' k γ := by
    apply Subtype.ext; funext a x; simp [wordCombination_smul]

end MonopoleEquations.ThickenedKernelDimension
