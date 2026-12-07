import MonopoleEquations.SectionSpacesAndFibreAlgebras.EquivariantQuadraticTerm
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPerturbationExtension

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem section_ext_of_eq_on_chartTarget (hM : LocalOperatorsExist) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (u v : κ.smoothSections) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v :=
  (hM X 𝒜 W κ hκ W κ hκ).1 u v fun a _ hx => h a _ hx

theorem section_eq_zero_of_not_mem_chartTarget {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∉ 𝒜.chartTarget a) : u.1 a x = 0 := u.2.2 a x hx

theorem exists_sectionMap_sndComponentMap (hM : LocalOperatorsExist) (hX : B.configCocycle.IsOrthogonalCocycle) {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) :
    ∃ T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = sndComponentMap π (u.1 a x) :=
  (hM X 𝒜 _ B.configCocycle hX _ B.configCocycle hX).2.2.2.1 (sndComponentMap π) (sndComponentMap_isHom_of_isEquivariantProjection B hπ)

theorem exists_sectionBilinear_quadraticTermBilinear (hM : LocalOperatorsExist) (hTE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) (hX : B.configCocycle.IsOrthogonalCocycle) (hY : B.equationCocycle.IsOrthogonalCocycle)
    {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (f : GaugeFactor r s) :
    ∃ Q : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections,
      ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (Q u v).1 a x = quadraticTermBilinear P π f (u.1 a x) (v.1 a x) :=
  (hM X 𝒜 _ B.configCocycle hX _ B.configCocycle hX).2.2.2.2 _ B.equationCocycle hY (quadraticTermBilinear P π f) (quadraticTermBilinear_transition_eq B hTE hP hπ f)

variable (𝒟 : DeformationPath B) (E : BlockWeightedExtension V)

def pathBlockSqNorms (t : ℝ) (u : B.configCocycle.smoothSections) : Fin E.numBlocks → ℝ := E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)

def weightedPerturbation (Q : GaugeFactor r s → Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections) (t : ℝ) (u : B.configCocycle.smoothSections) :
    B.equationCocycle.smoothSections := ∑ β, ∑ f, (𝒟.coupling t f * (1 - E.blockWeight (pathBlockSqNorms 𝒟 E t u) β)) • Q f β u u

def pathConstraints (t : ℝ) (u : B.configCocycle.smoothSections) : RealCoordinateSpace E.numConstraints := WithLp.toLp 2 (E.constraint (pathBlockSqNorms 𝒟 E t u))

theorem weightedPerturbation_apply (hB : P.IrreducibleDecomposition E.numBlocks E.blockProjection)
    (Q : GaugeFactor r s → Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hQ : ∀ f β u v a, ∀ x ∈ 𝒜.chartTarget a, (Q f β u v).1 a x = quadraticTermBilinear P (E.blockProjection β) f (u.1 a x) (v.1 a x))
    (t : ℝ) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (weightedPerturbation 𝒟 E Q t u).1 a x = WithLp.toLp 2
      (P.scaledMomentMap (𝒟.coupling t) (u.1 a x).snd (u.1 a x).snd -
        P.scaledMomentMap (𝒟.coupling t) (E.weightOperator (pathBlockSqNorms 𝒟 E t u) (u.1 a x).snd) (u.1 a x).snd, 0) := by
  rw [scaledMomentMap_sub_weightOperator_eq_sum P E hB]
  simp only [weightedPerturbation, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, hQ _ _ _ _ a x hx,
    quadraticTermBilinear_apply]
  apply WithLp.ofLp_injective
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem isGeometricExtension_weightedPerturbation (hB : P.IrreducibleDecomposition E.numBlocks E.blockProjection)
    (Q : GaugeFactor r s → Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hQ : ∀ f β u v a, ∀ x ∈ 𝒜.chartTarget a, (Q f β u v).1 a x = quadraticTermBilinear P (E.blockProjection β) f (u.1 a x) (v.1 a x)) :
    𝒟.IsGeometricExtension E (weightedPerturbation 𝒟 E Q) (pathConstraints 𝒟 E) :=
  ⟨fun t u a x hx => weightedPerturbation_apply 𝒟 E hB Q hQ t u a x hx, fun t u j => rfl⟩

theorem eq_weightedPerturbation_of_isGeometricExtension (hM : LocalOperatorsExist) (hY : B.equationCocycle.IsOrthogonalCocycle) (hB : P.IrreducibleDecomposition E.numBlocks E.blockProjection)
    (Q : GaugeFactor r s → Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hQ : ∀ f β u v a, ∀ x ∈ 𝒜.chartTarget a, (Q f β u v).1 a x = quadraticTermBilinear P (E.blockProjection β) f (u.1 a x) (v.1 a x))
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace E.numConstraints} (h : 𝒟.IsGeometricExtension E σ κ) :
    σ = weightedPerturbation 𝒟 E Q ∧ κ = pathConstraints 𝒟 E := by
  refine ⟨funext fun t => funext fun u => section_ext_of_eq_on_chartTarget hM hY _ _ fun a x hx => ?_,
    funext fun t => funext fun u => ?_⟩
  · rw [h.extensionTerm_eq t u a x hx, weightedPerturbation_apply 𝒟 E hB Q hQ t u a x hx]; rfl
  · ext j; rw [h.constraint_eq t u j]; rfl

end WeightedPerturbationExtension
end MonopoleEquations
