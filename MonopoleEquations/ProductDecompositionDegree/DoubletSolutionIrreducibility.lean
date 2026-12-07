import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.APrioriEstimates.ConformalStructureData
import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DoubletMatterNonvanishing

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary [Fact JointRepresentationAlgebraThreeBlock] : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := by
  obtain ⟨_, _, _, _, _, _, hJ, -⟩ := (@Fact.out JointRepresentationAlgebraThreeBlock _)
  exact hJ.isQuaternionicUnitary.2.1

theorem projInl_add_projInr [Fact ExamplesSatisfyAlgebraicHypotheses] (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : QuaternionInnerProductSpace.projInl v + QuaternionInnerProductSpace.projInr v = v := by
  have h := ((@Fact.out ExamplesSatisfyAlgebraicHypotheses _).2.2.1).sum_eq_one
  rw [Fin.sum_univ_two] at h
  have := congrArg (fun L : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) →L[ℝ] QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) => L v) h
  simpa using this

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem doubletFactor_eq_of_hasDiagonalTransitions {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (h : B.HasDiagonalTransitions) (f : Fin 2) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B.liftedTransition a b x).2.2.1 f = (B.liftedTransition a b x).1 := by
  intro a b x hx
  have := congrArg (fun k : SpinGaugeMonoid 2 2 => k.2.2.1 f) (h a b x hx)
  simp only [diagonalGaugeElement] at this
  rw [this]; fin_cases f <;> rfl

theorem topologicalCharge_doublet_eq_one [Fact SpinorBundleChargeEqOne] [Fact JointRepresentationAlgebraThreeBlock] (hT : Nonempty (InversionChartPair X)) {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (M : CompatibleMetric B) (h : B.HasDiagonalTransitions) {A : Fin 𝒜.numCharts → GaugePotential 2 2} (hA : M.IsConnection A) (f : Fin 2) :
    M.topologicalCharge (.inl f) A = 1 :=
  ((@Fact.out SpinorBundleChargeEqOne _) M f bifundamentalDoubletFirstRep_isQuaternionicUnitary (doubletFactor_eq_of_hasDiagonalTransitions h f)).2.2 hT A hA

theorem exists_projInl_matterField_ne_zero [Fact MomentMapNonzeroOfPosCharge] [Fact SpinorBundleChargeEqOne] [Fact JointRepresentationAlgebraThreeBlock] [Fact ExamplesSatisfyAlgebraicHypotheses] (hT : Nonempty (InversionChartPair X))
    {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (M : CompatibleMetric B) (h : B.HasDiagonalTransitions) {t : GaugeFactor 2 2 → ℝ} {c : Configuration 𝒜 2 2 _}
    (hc : M.IsSolution t 0 c) : ∃ a, ∃ x ∈ 𝒜.chartTarget a, QuaternionInnerProductSpace.projInl (c.matterField a x) ≠ 0 := by
  obtain ⟨a, x, hx, m, α, hα, hmu⟩ := (@Fact.out MomentMapNonzeroOfPosCharge _) M bifundamentalDoubletFirstRep_isQuaternionicUnitary hc (.inl 1)
    (by rw [topologicalCharge_doublet_eq_one hT M h hc.isSmoothConfiguration.isConnection]; norm_num)
  refine ⟨a, x, hx, fun h0 => hmu ?_⟩
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, hx1, -⟩ := (@Fact.out JointRepresentationAlgebraThreeBlock _)
  have hv : c.matterField a x = QuaternionInnerProductSpace.projInr (c.matterField a x) := by
    have := projInl_add_projInr (c.matterField a x)
    rw [h0, zero_add] at this
    exact this.symm
  rcases α with ⟨f, m'⟩ | b
  · simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.inl.injEq] at hα
    subst hα
    rw [hv]; exact hx1 _ _ _
  · simp [GaugeAlgebraBasisIndex.factor] at hα

theorem exists_projInr_matterField_ne_zero [Fact MetricNotionsCongrOfFrameEqOn] [Fact TopologicalChargeIndepConnection] [Fact JointRepresentationAlgebraThreeBlock] {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜}
    {M₁ : ℝ → CompatibleMetric B₁} {M₂ : ℝ → CompatibleMetric B₂} {c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ}
    (hS : IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂) (c : Configuration 𝒜 2 2 _) (hc : (M₁ 1).IsSolution (c₁ 1) 0 c) :
    ∃ a, ∃ x ∈ 𝒜.chartTarget a, QuaternionInnerProductSpace.projInr (c.matterField a x) ≠ 0 := by
  have hMC := (@Fact.out MetricNotionsCongrOfFrameEqOn _) X 𝒜 2 2 _ bifundamentalDoubletFirstRep B₁ (M₁ 1) (M₁ 1) bifundamentalDoubletFirstRep_isQuaternionicUnitary (fun _ _ _ => rfl)
  have hoff : GaugeEquivalentOffFinite B₁ B₁ := hMC.2.2.2.2.2.2
  have hMC' := (@Fact.out MetricNotionsCongrOfFrameEqOn _) X 𝒜 2 2 _ bifundamentalDoubletFirstRep B₁ (M₁ 1) ((M₁ 1).ofSameSpinTransitions hoff.1) bifundamentalDoubletFirstRep_isQuaternionicUnitary
    (fun _ _ _ => rfl)
  refine hS.exists_projInr_ne_zero_of_isSolution 1 ⟨zero_le_one, le_rfl⟩ ⟨B₁, hoff⟩ c (hMC'.2.1 _ _ _ hc) ?_
  intro A hA f
  have h1 := (hMC'.1 c.potential hc.isSmoothConfiguration.isConnection).2 f
  show _ ≤ ((M₁ 1).ofSameSpinTransitions hoff.1).topologicalCharge f c.potential
  rw [h1]; exact le_of_eq ((@Fact.out TopologicalChargeIndepConnection _) (M₁ 1) bifundamentalDoubletFirstRep_isQuaternionicUnitary hA hc.isSmoothConfiguration.isConnection f)

end DoubletMatterNonvanishing

open DoubletMatterNonvanishing in
theorem firstDoubletEndSolutions_irreducible [Fact JointRepresentationAlgebraThreeBlock] [Fact MetricNotionsCongrOfFrameEqOn] [Fact SolutionsGenericOnSphere] [Fact ExamplesSatisfyAlgebraicHypotheses] [Fact SpinorBundleChargeEqOne]
    [Fact MomentMapNonzeroOfPosCharge] [Fact TopologicalChargeIndepConnection] : FirstDoubletEndSolutionsIrreducible := by
  intro X _ _ _ _ _ _ _ 𝒜 hT B₁ B₂ M₁ M₂ c₁ c₂ hS c hc
  have hx := exists_projInr_matterField_ne_zero hS c hc
  refine ⟨?_, hx⟩
  have hC := (@Fact.out ExamplesSatisfyAlgebraicHypotheses _)
  have hG := (@Fact.out SolutionsGenericOnSphere _) (M₁ 1) (π := ![QuaternionInnerProductSpace.projInl, QuaternionInnerProductSpace.projInr]) bifundamentalDoubletFirstRep_isQuaternionicUnitary hT hC.2.2.1
    hC.2.2.2.2.2.2.1 hc (fun a x g _ => by simp)
    (fun f => by rw [topologicalCharge_doublet_eq_one hT (M₁ 1) hS.bundle_isDiagonal hc.isSmoothConfiguration.isConnection]; norm_num)
    (fun β => by
      fin_cases β
      · simpa using exists_projInl_matterField_ne_zero hT (M₁ 1) hS.bundle_isDiagonal hc
      · simpa using hx)
  exact hG.stabilizerActsTrivially

instance instFactFirstDoubletEndSolutionsIrreducible
    [Fact JointRepresentationAlgebraThreeBlock] [Fact MetricNotionsCongrOfFrameEqOn] [Fact SolutionsGenericOnSphere] [Fact ExamplesSatisfyAlgebraicHypotheses] [Fact SpinorBundleChargeEqOne]
    [Fact MomentMapNonzeroOfPosCharge] [Fact TopologicalChargeIndepConnection] : Fact FirstDoubletEndSolutionsIrreducible := ⟨firstDoubletEndSolutions_irreducible⟩

end MonopoleEquations
