import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeAlgebraComponentSections
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.ThickenedKernelDimension

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem thickeningData_surjective_of_isBlockwiseSurjective (hCoc : HasSmoothSectionCalculus) (hOP : ExistsPrimalDecomposition) (hGTD : GeometricThickeningFormulas) (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B)
    (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B) (Θ : B.SectionThickening p.numWords) (hΘ : 𝒟.IsGeometricThickening p Θ)
    (t : ℝ) (u : B.configCocycle.smoothSections) (h0 : (𝒟.metric t).IsSmoothConfigurationSection (𝒟.configuration t u.1)) (hO : p.IsBlockwiseSurjective (𝒟.metric t) (𝒟.configuration t u.1)) :
    Function.Surjective (Θ.kernelOperator t u) := by
  intro φ
  have hS := hOP r s V X P 𝒜 B (𝒟.metric t) hP p (𝒟.configuration t u.1) hp h0 hO
  have hσ : (fun a x => orthogonalSumMk (φ.1 a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) ∈ B.positiveFieldCocycle.smoothSections := by
    refine ⟨(hCoc (𝒟.metric t).frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).isSmoothSection_pair φ.2.1
      (hCoc (𝒟.metric t).frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.positiveActionCocycle).isSmoothSection_zero, fun a x hx => ?_⟩
    show orthogonalSumMk (φ.1 a x) 0 = 0
    rw [φ.2.2 a x hx]; rfl
  obtain ⟨χ, hχ, γ, γ', hE⟩ := hS _ hσ
  let ψ : B.negativeActionCocycle.smoothSections := ⟨fun a x => (χ a x).fst,
    (hCoc (𝒟.metric t).frameGeometry (B.negativeActionCocycle.orthogonalSum B.cotangentAdjointCocycle) B.negativeActionCocycle).isSmoothSection_map (hCoc (𝒟.metric t).frameGeometry B.negativeActionCocycle B.cotangentAdjointCocycle).hom_orthogonalSumFst hχ.1,
    fun a x hx => by show (χ a x).fst = 0; rw [hχ.2 a x hx]; rfl⟩
  refine ⟨(ψ, -γ, 0), smoothSections_ext fun a x hx => ?_⟩
  have hD := (hGTD X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 p hp Θ hΘ t u).2.2.2.2.1 a x hx (ψ, -γ, 0)
  rw [hD]
  have h1 := congrArg WithLp.fst (hE a hx)
  simp [orthogonalSumMk, CompatibleMetric.localDeformationAdjoint, QuaternionicRepresentation.adjointChiralCodiffOperator] at h1
  simp [wordCombination_neg]
  rw [h1]

theorem exists_add_gaugeAlgebraComponentSection_eq (hCoc : HasSmoothSectionCalculus) (hOP : ExistsPrimalDecomposition) (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B)
    (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (h0 : M.IsSmoothConfigurationSection c) (hO : p.IsBlockwiseSurjective M c) (hU : ∀ γ, p.wordCombination M c γ ∈ B.positiveFieldCocycle.smoothSections)
    (T : B.cotangentAdjointCocycle.smoothSections →ₗ[ℝ] (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).smoothSections)
    (hT : ∀ α a, ∀ x ∈ 𝒜.chartTarget a, (T α).1 a x = codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (α.1 a) x) :
    ∀ y, ∃ α γ, T α + gaugeAlgebraComponentSection hCoc p M c hU γ = y := by
  intro y
  have hS := hOP r s V X P 𝒜 B M hP p c hp h0 hO
  have hσ : (fun a x => orthogonalSumMk (0 : V) (y.1 a x)) ∈ B.positiveFieldCocycle.smoothSections := by
    refine ⟨(hCoc M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).isSmoothSection_pair
      (hCoc M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).isSmoothSection_zero y.2.1, fun a x hx => ?_⟩
    show orthogonalSumMk 0 (y.1 a x) = 0
    rw [y.2.2 a x hx]; rfl
  obtain ⟨χ, hχ, γ, γ', hE⟩ := hS _ hσ
  let α : B.cotangentAdjointCocycle.smoothSections := ⟨fun a x => (χ a x).snd,
    (hCoc M.frameGeometry (B.negativeActionCocycle.orthogonalSum B.cotangentAdjointCocycle) B.cotangentAdjointCocycle).isSmoothSection_map (hCoc M.frameGeometry B.negativeActionCocycle B.cotangentAdjointCocycle).hom_orthogonalSumSnd hχ.1,
    fun a x hx => by show (χ a x).snd = 0; rw [hχ.2 a x hx]; rfl⟩
  refine ⟨α, γ', smoothSections_ext fun a x hx => ?_⟩
  have h1 := congrArg WithLp.snd (hE a hx)
  simp [orthogonalSumMk, CompatibleMetric.localDeformationAdjoint, QuaternionicRepresentation.adjointChiralCodiffOperator] at h1
  show (T α).1 a x + (p.wordCombination M c γ' a x).snd = y.1 a x
  rw [hT α a x hx, h1]

end MonopoleEquations.ThickenedKernelDimension
