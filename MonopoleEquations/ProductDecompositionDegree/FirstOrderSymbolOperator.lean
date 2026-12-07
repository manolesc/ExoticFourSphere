import MonopoleEquations.ProductDecompositionDegree.BilinearCouplingTransition
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.CompatibleDataExistence
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V W V₁ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]

theorem orthogonalSumMap_zero_isHom_of_comm {W₁ W₂ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] (κ₁ : TransitionCocycle 𝒜 W₁) (κ₂ : TransitionCocycle 𝒜 W₂) (f : W₂ →L[ℝ] W₂)
    (hf : ∀ a b, ∀ x ∈ 𝒜.overlap a b, κ₂ a b x ∘L f = f ∘L κ₂ a b x) :
    (κ₁.orthogonalSum κ₂).IsConstantBundleMap (κ₁.orthogonalSum κ₂) (orthogonalSumMap 0 f) := by
  intro a b x hx
  have e := hf a b x hx
  ext1 w
  have e' := congrArg (fun L => L w.snd) e
  simp only [ContinuousLinearMap.comp_apply] at e'
  simp [TransitionCocycle.orthogonalSum, orthogonalSumMap, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, e']

theorem compressedBlockProjection_commute {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    {ρ : V →L[ℝ] V₁} (hsub : IsSubrepresentation P₁ P σ ι ρ) (π1 : V →L[ℝ] V) (hb : P.IsEquivariantProjection π1)
    (hρa : ∀ g v, ρ (P.groupAction g v) = P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ v)) (hρq : ∀ a v, ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v))
    (p : ℍ) (g : GaugeAmbientAlgebra r s) :
    (P₁.quaternionMul p * P₁.groupAction (GaugeAmbientAlgebra.restrict σ g)) ∘L (ρ ∘L π1 ∘L ι) = (ρ ∘L π1 ∘L ι) ∘L (P₁.quaternionMul p * P₁.groupAction (GaugeAmbientAlgebra.restrict σ g)) := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply]
  rw [← hsub.quaternionMul_incl, ← hsub.groupAction_incl]
  have h1 := congrArg (fun L => L (P.groupAction g (ι v))) (hb.2.2.1 p)
  have h2 := congrArg (fun L => L (ι v)) (hb.2.2.2 g)
  simp only [ContinuousLinearMap.mul_apply] at h1 h2
  rw [h1, h2, hρq, hρa]

end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isFirstOrderSymbolOperator_of_hasSymbol {G : OrthonormalFrameMetric 𝒜} {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G) {P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections}
    (h : IsFirstOrderWithSymbol G C.symbol P) : IsAnticommutingSymbolOp G P := by
  obtain ⟨B, hB, hP⟩ := h
  refine ⟨C.symbol, B, hB, fun i j v w => ?_, hP⟩
  rw [hC.inner_symbol_eq_inner_adjointSymbol, hC.inner_symbol_eq_inner_adjointSymbol j, ← inner_add_right, hC.adjointSymbol_comp_symbol_add_swap]
  split_ifs <;> simp [inner_smul_right]

theorem bounded_succ_of_hasSymbol (hCD : CoordinateScaleDifferentialBounds) {G : OrthonormalFrameMetric 𝒜} {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G)
    {σ : InnerProductScale C.sourceCocycle.smoothSections} {σ' : InnerProductScale C.targetCocycle.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') {P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections}
    (h : IsFirstOrderWithSymbol G C.symbol P) (k : ℕ) : σ.IsBoundedLinear σ' (k + 1) k P :=
  (hCD X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source W' C.targetCocycle hC.isOrthogonalCocycle_target σ σ' hσ hσ' P k).1
    ((hCD X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source W' C.targetCocycle hC.isOrthogonalCocycle_target σ σ' hσ hσ' P k).2.2 G (isFirstOrderSymbolOperator_of_hasSymbol hC h)).1

end
end MonopoleEquations.CompatibleDataExistence
