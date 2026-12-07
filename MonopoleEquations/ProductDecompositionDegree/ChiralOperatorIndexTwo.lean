import MonopoleEquations.ProductDecompositionDegree.EquivariantComplexStructure
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.ChiralOperatorFiniteIndex
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : QuaternionicRepresentation r s W} {BQ : LiftedPrincipalBundle Q 𝒜} {σ : InnerProductScale BQ.positiveActionCocycle.smoothSections} {σ' : InnerProductScale BQ.negativeActionCocycle.smoothSections}

theorem exists_chiralOperator_finiteIndex_eq_two (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) (hDR : ExistsOperatorsWithSymbols) (hCP : BundlePairAxioms) (hCE : OperatorsWithSymbolElliptic)
    (hQ : Q.IsQuaternionicUnitary) (MQ : CompatibleMetric BQ) (e : Fin 𝒜.numCharts → Frame) (A : Fin 𝒜.numCharts → GaugePotential r s) (he : MQ.frame = e)
    (hA : MQ.IsConnection A) (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (hind : BQ.spinorPair.index MQ.frameGeometry = 2)
    (D₀ : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel 7)
    (hD₀ : ExtendsLocalOperator σ σ' (7 + 1) 7 (fun u a x => Q.chiralOperator (e a) (A a) (u a) x) D₀) :
    ∃ T : BQ.positiveActionCocycle.smoothSections →ₗ[ℝ] BQ.negativeActionCocycle.smoothSections, (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = Q.chiralOperator (e a) (A a) (u.1 a) x) ∧
      (∀ u, D₀ (σ.toCompletedLevel (7 + 1) u) = σ'.toCompletedLevel 7 (T u)) ∧ IsFiniteIndex D₀ ∧ index D₀ = 2 := by
  obtain ⟨T, hRep, hT⟩ := (hDR X 𝒜 r s W Q BQ MQ hQ).2.1 A hA
  have hval := (hCP X 𝒜 r s W Q BQ MQ hQ).1
  have hvM : BQ.negativeActionCocycle.IsOrthogonalCocycle := hval.isOrthogonalCocycle_target
  have uq := (hM X 𝒜 W BQ.negativeActionCocycle hvM W BQ.negativeActionCocycle hvM).1
  have hT' : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = Q.chiralOperator (e a) (A a) (u.1 a) x := fun u a x hx => by
    rw [hT u a x hx, he]
  have hTD : ∀ u, D₀ (σ.toCompletedLevel (7 + 1) u) = σ'.toCompletedLevel 7 (T u) := fun u => by
    obtain ⟨v, hv, h⟩ := hD₀ u
    rw [h]; congr 1
    exact uq _ _ fun a x hx => by rw [hv a hx, hT' u a x hx]
  have hext := (hE _ σ _ σ' (7 + 1) 7).2.2.2.2.2.2.2.2.2.1 T D₀ hTD
  have hce := (hCE X 𝒜 MQ.frameGeometry W W BQ.spinorPair hval).2 T hRep
  have hf : IsFiniteIndex D₀ ∧ index D₀ = InnerProductScale.algebraicIndex T := by
    rw [← hext.2]; exact (hce.2.1 σ σ' hσ hσ').hasEllipticRegularity.isFiniteIndex_and_index_eq 7
  exact ⟨T, hT', hTD, hf.1, by rw [hf.2, hce.1, hind]⟩

theorem chiralOperator_extension_comm_complexStructure (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) (hκM : BQ.negativeActionCocycle.IsOrthogonalCocycle) {Jf : W →L[ℝ] W} (hJ : IsEquivariantComplexStructure Q Jf)
    (e : Fin 𝒜.numCharts → Frame) (A : Fin 𝒜.numCharts → GaugePotential r s) (T : BQ.positiveActionCocycle.smoothSections →ₗ[ℝ] BQ.negativeActionCocycle.smoothSections)
    (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = Q.chiralOperator (e a) (A a) (u.1 a) x)
    (D₀ : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel 7) (hTD : ∀ u, D₀ (σ.toCompletedLevel (7 + 1) u) = σ'.toCompletedLevel 7 (T u))
    (J : σ.CompletedLevel (7 + 1) →L[ℝ] σ.CompletedLevel (7 + 1)) (J' : σ'.CompletedLevel 7 →L[ℝ] σ'.CompletedLevel 7)
    (hJ1 : ExtendsFibreMap σ σ (7 + 1) (7 + 1) Jf J) (hJ2 : ExtendsFibreMap σ' σ' 7 7 Jf J') :
    D₀ ∘L J = J' ∘L D₀ := by
  have uq := (hM X 𝒜 W BQ.negativeActionCocycle hκM W BQ.negativeActionCocycle hκM).1
  refine continuousLinearMap_eq_of_denseRange (hE _ σ _ σ (7 + 1) (7 + 1)).2.2.1 fun u => ?_
  obtain ⟨v₁, hv₁, e₁⟩ := hJ1 u
  obtain ⟨v₂, hv₂, e₂⟩ := hJ2 (T u)
  simp only [ContinuousLinearMap.comp_apply]
  rw [e₁, hTD, hTD, e₂]
  congr 1
  refine uq _ _ fun a x hx => ?_
  have hev : v₁.1 a =ᶠ[𝓝 x] fun y => Jf (u.1 a y) :=
    Filter.eventuallyEq_of_mem ((𝒜.chart a).open_target.mem_nhds hx) fun y hy => hv₁ a hy
  have h2 : v₂.1 a x = Jf ((T u).1 a x) := hv₂ a hx
  rw [hT v₁ a x hx, h2, hT u a x hx, chiralOperator_eq_apply_of_eventuallyEq_comp hJ (e a) (A a) _ _ x hev]
end
end MonopoleEquations.ChiralOperatorFiniteIndex
