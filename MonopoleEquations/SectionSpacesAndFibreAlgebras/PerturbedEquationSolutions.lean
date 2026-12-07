import MonopoleEquations.SectionSpacesAndFibreAlgebras.WeightedPerturbationEquivariance
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPerturbationExtension

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem} (E : BlockWeightedExtension V)

theorem perturbedEquation_eq_zero_iff_isSolution (hM : LocalOperatorsExist) (hGD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) (hE : E.IsAdmissible P) (geo : 𝒟.IsGeometric 𝒮)
    (hY : B.equationCocycle.IsOrthogonalCocycle) (Q : GaugeFactor r s → Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hQ : ∀ f β u v a, ∀ x ∈ 𝒜.chartTarget a, (Q f β u v).1 a x = quadraticTermBilinear P (E.blockProjection β) f (u.1 a x) (v.1 a x))
    (t : ℝ) (u : B.configCocycle.smoothSections) :
    (𝒮.equation t u + weightedPerturbation 𝒟 E Q t u = 0 ∧ pathConstraints 𝒟 E t u = 0) ↔
      E.IsSolution (𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) (𝒟.configuration t u.1) := by
  have gd := hGD X 𝒜 r s V P hP B 𝒟 𝒮 geo t
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.equation t u + weightedPerturbation 𝒟 E Q t u).1 a x = WithLp.toLp 2
      (E.selfDualCurvatureMinusMoment (𝒟.metric t) (𝒟.coupling t) (𝒟.configuration t u.1) a x - 𝒟.perturbation t a x,
        P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x) := by
    intro a x hx
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, (gd.2.2.2.2.2.2 u a x hx).1,
      weightedPerturbation_apply 𝒟 E hE.blocks Q hQ t u a x hx]
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · simp only [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_toLp, QuaternionicRepresentation.curvatureResidual, BlockWeightedExtension.selfDualCurvatureMinusMoment, pathBlockSqNorms, DeformationPath.configuration]
      abel
    · simp
  have hκ : pathConstraints 𝒟 E t u = 0 ↔ E.constraint (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) = 0 := by
    constructor
    · intro h
      have := congrArg WithLp.ofLp h
      simpa [pathConstraints, pathBlockSqNorms] using this
    · intro h
      simp only [pathConstraints, pathBlockSqNorms, h]
      rfl
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, WithLp.toLp 2
        (E.selfDualCurvatureMinusMoment (𝒟.metric t) (𝒟.coupling t) (𝒟.configuration t u.1) a x - 𝒟.perturbation t a x,
          P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x) = (0 : EquationFibre r s V) := by
      intro a x hx
      rw [← hpt a x hx, h1]
      rfl
    refine ⟨gd.1 u, fun a x hx => ?_, fun a x hx => ?_, hκ.1 h2⟩
    · have := congrArg (fun y => (WithLp.ofLp y).1) (h0 a x hx)
      simp only at this
      exact sub_eq_zero.1 (by simpa using this)
    · have := congrArg (fun y => (WithLp.ofLp y).2) (h0 a x hx)
      simpa using this
  · rintro ⟨-, hF, hD, hK⟩
    refine ⟨section_ext_of_eq_on_chartTarget hM hY _ _ fun a x hx => ?_, hκ.2 hK⟩
    rw [hpt a x hx, hF a hx, hD a x hx, sub_self]
    rfl

end WeightedPerturbationExtension
end MonopoleEquations
