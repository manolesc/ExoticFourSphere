import MonopoleEquations.SectionSpacesAndFibreAlgebras.EquivariantProjectionDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem fst_sum {ι : Type} (S : Finset ι) (w : ι → OrthogonalSum W W') :
    (∑ i ∈ S, w i).fst = ∑ i ∈ S, (w i).fst :=
  map_sum (WithLp.fstₗ 2 ℝ W W') w S
theorem snd_sum {ι : Type} (S : Finset ι) (w : ι → OrthogonalSum W W') :
    (∑ i ∈ S, w i).snd = ∑ i ∈ S, (w i).snd :=
  map_sum (WithLp.sndₗ 2 ℝ W W') w S
end

theorem exists_linearMap_apply_eq_snd_of_equivariant (hMk : LocalOperatorsExist) (hX : B.configCocycle.IsOrthogonalCocycle) (L : V →L[ℝ] V)
    (hL : ∀ k w, L (P.positiveAction k w) = P.positiveAction k (L w)) :
    ∃ T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = WithLp.toLp 2 (0, L (u.1 a x).snd) := by
  let L' : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V := orthogonalSumProd 0 (L ∘L orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)
  have hom : B.configCocycle.IsConstantBundleMap B.configCocycle L' := by
    intro a b x hx
    refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ ?_
    · show (B.cotangentTensorCocycle B.adjointCocycle a b x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) = (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))
      exact map_zero _
    · show B.positiveActionCocycle a b x (L w.snd) = L (B.positiveActionCocycle a b x w.snd)
      exact (hL _ _).symm
  obtain ⟨T, hT⟩ := (hMk X 𝒜 (ConfigurationFibre r s V) B.configCocycle hX (ConfigurationFibre r s V) B.configCocycle hX).2.2.2.1 L' hom
  exact ⟨T, fun u a x hx => hT u a x hx⟩

variable (𝒟 : DeformationPath B)

theorem extensionTerm_eq_neg_quadratic_add_sum (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮) {E : BlockWeightedExtension V}
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace E.numConstraints} (hσ : 𝒟.IsGeometricExtension E σ κ) (t : ℝ)
    (T0 : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (hT0 : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T0 u).1 a x = WithLp.toLp 2 (0, (u.1 a x).snd))
    (T : Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (hT : ∀ β u a, ∀ x ∈ 𝒜.chartTarget a, (T β u).1 a x = WithLp.toLp 2 (0, E.blockProjection β (u.1 a x).snd))
    (w : B.configCocycle.smoothSections) :
    σ t w = (-1 : ℝ) • 𝒮.quadraticTerm t (T0 w) (T0 w) +
      ∑ β, E.blockWeight (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t w.1)) β • 𝒮.quadraticTerm t (T β w) (T0 w) := by
  refine smoothSections_ext fun a x hx => ?_
  have hQ : ∀ y y' : B.configCocycle.smoothSections, (𝒮.quadraticTerm t y y').1 a x = P.equationQuadraticPart (𝒟.coupling t) (y.1 a x) (y'.1 a x) :=
    fun y y' => h𝒮.quadraticTerm_apply t y y' a x hx
  rw [hσ.extensionTerm_eq t w a x hx]
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, hQ, hT0 w a x hx, hT _ w a x hx, equationQuadraticPart_toLp_zero]
  apply orthogonalSum_ext
  · simp only [WithLp.add_fst, WithLp.smul_fst, fst_sum, fst_toLp, BlockWeightedExtension.weightOperator, ContinuousLinearMap.coe_sum',
      Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, scaledMomentMap_sum_left, scaledMomentMap_smul_left]
    simp only [smul_neg, Finset.sum_neg_distrib, neg_smul, one_smul, neg_neg]
    abel
  · simp [snd_sum]

end ExtendedConfigurationCorrespondence
end MonopoleEquations
