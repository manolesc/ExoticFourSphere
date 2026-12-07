import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ModuliLimitConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

lemma integrable_inner_of_mem_smoothSections [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ V] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 V)
    (hκ : κ.IsOrthogonalCocycle) {u v : 𝒜.LocalFamily V} (hu : u ∈ κ.smoothSections) (hv : v ∈ κ.smoothSections) :
    Integrable (𝒜.globalize fun a x => ⟪u a x, v a x⟫) G.frameVolumeMeasure := by
  have hA : TransitionCocycle.SmoothSectionCalculus G κ κ := (@Fact.out HasSmoothSectionCalculus _) G κ κ
  have hu' : κ.IsSmoothSection u ∧ _ := hu
  have hv' : κ.IsSmoothSection v ∧ _ := hv
  refine (((@Fact.out IntegralOfCompatibleFamily _) X 𝒜 G).2.1 _ ?_ ?_).2.1
  · intro a b x hx
    simp only
    rw [hu'.1.2 a b x hx, hv'.1.2 a b x hx, hA.inner_apply_apply_eq hκ a b x hx]
  · intro a
    exact ((hu'.1.1 a).continuousOn).inner ((hv'.1.1 a).continuousOn)

lemma spinorParameterInner_comm [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N : ℕ} (ξ η : ThickenedTargetSpace 𝒜 V N) :
    ThickeningChoice.spinorParameterInner M ξ η = ThickeningChoice.spinorParameterInner M η ξ := by
  simp only [ThickeningChoice.spinorParameterInner, real_inner_comm]

lemma spinorParameterInner_sum_smul_right [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ V] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary)
    {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N k : ℕ} (ξ : ThickenedTargetSpace 𝒜 V N) (η : Fin k → ThickenedTargetSpace 𝒜 V N) (c : Fin k → ℝ)
    (hξ : ξ.1 ∈ B.negativeActionCocycle.smoothSections) (hη : ∀ i, (η i).1 ∈ B.negativeActionCocycle.smoothSections) :
    ThickeningChoice.spinorParameterInner M ξ (∑ i, c i • η i) = ∑ i, c i * ThickeningChoice.spinorParameterInner M ξ (η i) := by
  have hBA : LiftedPrincipalBundle.HasOrthogonalAssociatedCocycles B B.negativeActionCocycle := (@Fact.out HasAssociatedBundleCocycles _) B.negativeActionCocycle hP
  have hI : ∀ i, Integrable (𝒜.globalize fun a x => ⟪ξ.1 a x, (η i).1 a x⟫) M.frameGeometry.frameVolumeMeasure :=
    fun i => integrable_inner_of_mem_smoothSections M.frameGeometry B.negativeActionCocycle hBA.negativeActionCocycle_isOrthogonalCocycle hξ (hη i)
  have hg : (𝒜.globalize fun a x => ⟪ξ.1 a x, (∑ i, c i • η i).1 a x⟫) =
      fun p => ∑ i, c i * 𝒜.globalize (fun a x => ⟪ξ.1 a x, (η i).1 a x⟫) p := by
    funext p
    simp [FiniteAtlas.globalize, Prod.fst_sum, Finset.sum_apply, inner_sum, inner_smul_right]
  simp only [ThickeningChoice.spinorParameterInner, OrthonormalFrameMetric.integral, hg]
  rw [integral_finsetSum _ (fun i _ => (hI i).const_mul (c i))]
  simp only [integral_const_mul]
  simp [Prod.snd_sum, Prod.fst_sum, Prod.smul_fst, Prod.smul_snd, inner_sum, inner_smul_right, Finset.sum_add_distrib, mul_add]

lemma spinorParameterInner_self_eq_sum_sq [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ V] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary)
    {B : LiftedPrincipalBundle P 𝒜} (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) {k : ℕ}
    (χ : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (hχ : p.IsOrthonormalSolutionBasis M c χ) (ξ : ThickenedTargetSpace 𝒜 V p.numWords) (hξ : ξ ∈ p.chiralAdjointSolutionSet M c) :
    ThickeningChoice.spinorParameterInner M ξ ξ = ∑ j, (ThickeningChoice.spinorParameterInner M ξ (χ j)) ^ 2 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hχ.2.2 ξ hξ)
  have hS : ∀ i, (χ i).1 ∈ B.negativeActionCocycle.smoothSections := fun i => (hχ.1 i).1
  have hξS : ξ.1 ∈ B.negativeActionCocycle.smoothSections := hξ.1
  have hcoef : ∀ j, ThickeningChoice.spinorParameterInner M ξ (χ j) = a j := by
    intro j
    rw [spinorParameterInner_comm, ← ha, spinorParameterInner_sum_smul_right hP M (χ j) χ a (hS j) hS]
    simp [hχ.2.1]
  have h2 : ThickeningChoice.spinorParameterInner M ξ ξ = ThickeningChoice.spinorParameterInner M ξ (∑ i, a i • χ i) := by rw [ha]
  rw [h2, spinorParameterInner_sum_smul_right hP M ξ χ a hξS hS]
  simp [hcoef, sq]

end ModuliLimitConvergence
end MonopoleEquations
