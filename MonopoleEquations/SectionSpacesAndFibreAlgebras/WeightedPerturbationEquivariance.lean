import MonopoleEquations.SectionSpacesAndFibreAlgebras.WeightedPerturbationSmoothness
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPerturbationExtension

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem norm_and_scaledMomentMap_equivariant_of_mem_unitary (hTE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) {h : GaugeAmbientAlgebra r s} (hh : h ∈ unitary (GaugeAmbientAlgebra r s)) :
    (∀ v, ‖P.groupAction h v‖ = ‖v‖) ∧
      ∀ t v w, P.scaledMomentMap t (P.groupAction h v) (P.groupAction h w) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction h) (P.scaledMomentMap t v w) := by
  have hk : ((1 : ℍ), (1 : ℍ), h) ∈ unitary (SpinGaugeMonoid r s) := by
    rw [Unitary.mem_iff] at hh ⊢
    exact ⟨Prod.ext (by simp) (Prod.ext (by simp) hh.1), Prod.ext (by simp) (Prod.ext (by simp) hh.2)⟩
  have e : P.positiveAction ((1 : ℍ), (1 : ℍ), h) = P.groupAction h := by
    simp [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one]
  have H := hTE.norm_action_of_mem_unitary hP hk
  rw [e] at H
  exact ⟨H.1, H.2.2.2.2.2.2.2⟩

theorem weightOperator_groupAction (E : BlockWeightedExtension V) (hB : P.IrreducibleDecomposition E.numBlocks E.blockProjection) (n : Fin E.numBlocks → ℝ) (g : GaugeAmbientAlgebra r s) (v : V) :
    E.weightOperator n (P.groupAction g v) = P.groupAction g (E.weightOperator n v) := by
  simp [BlockWeightedExtension.weightOperator, ContinuousLinearMap.sum_apply, map_groupAction_of_isEquivariantProjection (hB.isEquivariantProjection _), map_sum, map_smul]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem fibreAlgebraAction_snd (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) : (w.actOnConfig u).snd = w.positivePart u.snd := rfl
theorem negDerivMulStar_snd (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) : (FibreAlgebra.negDerivMulStar τ w).snd = 0 := rfl
theorem gaugeAction_snd (geo : 𝒟.IsGeometric 𝒮) (t : ℝ) (w : B.fibreAlgebraCocycle.smoothSections) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : ((𝒮.gaugeAction t w u).1 a x).snd = (w.1 a x).positivePart (u.1 a x).snd := by
  unfold ScaledGaugeSystem.gaugeAction
  rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, WithLp.add_snd, geo.configRep_apply w u a x hx,
    geo.derivCoupling_apply _ w a x hx, fibreAlgebraAction_snd, negDerivMulStar_snd, add_zero]

theorem parts_gaugeToFibreAlgebra (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (h : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra h : FibreAlgebra r s V).adjointPart = InfinitesimalGaugeAlgebra.adjointAction h ∧ (P.gaugeToFibreAlgebra h : FibreAlgebra r s V).positivePart = P.groupAction h ∧ (P.gaugeToFibreAlgebra h : FibreAlgebra r s V).negativePart = P.groupAction h := by
  have H := (hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h (InfinitesimalGaugeAlgebra.adjointAction h) (P.groupAction h) (P.groupAction h)
  exact ⟨H.2.1, H.2.2.1, H.2.2.2⟩

variable (E : BlockWeightedExtension V)

theorem weightedPerturbation_equivariant_pathConstraints_invariant (hM : LocalOperatorsExist) (hTE : FieldEquationTransitionCovariance) (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hE : E.IsAdmissible P) (geo : 𝒟.IsGeometric 𝒮)
    (hY : B.equationCocycle.IsOrthogonalCocycle) (Q : GaugeFactor r s → Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hQ : ∀ f β u v a, ∀ x ∈ 𝒜.chartTarget a, (Q f β u v).1 a x = quadraticTermBilinear P (E.blockProjection β) f (u.1 a x) (v.1 a x)) :
    ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, weightedPerturbation 𝒟 E Q t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (weightedPerturbation 𝒟 E Q t u) ∧
      pathConstraints 𝒟 E t (𝒮.gaugeAction t g u) = pathConstraints 𝒟 E t u := by
  intro t g hg u
  obtain ⟨h, hh, hgh⟩ := (geo.mem_gaugeGroup_iff g).1 hg
  have hsnd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ((𝒮.gaugeAction t g u).1 a x).snd = P.groupAction (h a x) (u.1 a x).snd := by
    intro a x hx
    rw [gaugeAction_snd geo t g u a x hx, hgh a x hx, (parts_gaugeToFibreAlgebra hW hP _).2.1]
  have hn : pathBlockSqNorms 𝒟 E t (𝒮.gaugeAction t g u) = pathBlockSqNorms 𝒟 E t u := by
    funext β
    unfold pathBlockSqNorms BlockWeightedExtension.blockSqNorms
    congr 1
    funext a x
    show ‖E.blockProjection β ((𝒮.gaugeAction t g u).1 a x).snd‖ ^ 2 = ‖E.blockProjection β (u.1 a x).snd‖ ^ 2
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [hsnd a x hx, map_groupAction_of_isEquivariantProjection (hE.blocks.isEquivariantProjection β), (norm_and_scaledMomentMap_equivariant_of_mem_unitary hTE hP (hh.mem_unitary a x hx)).1]
    · rw [section_eq_zero_of_not_mem_chartTarget _ hx, section_eq_zero_of_not_mem_chartTarget u hx]
  refine ⟨section_ext_of_eq_on_chartTarget hM hY _ _ fun a x hx => ?_, by simp only [pathConstraints, hn]⟩
  have G := (norm_and_scaledMomentMap_equivariant_of_mem_unitary hTE hP (hh.mem_unitary a x hx)).2 (𝒟.coupling t)
  rw [weightedPerturbation_apply 𝒟 E hE.blocks Q hQ t _ a x hx, geo.equationRep_apply g _ a x hx, weightedPerturbation_apply 𝒟 E hE.blocks Q hQ t u a x hx,
    hn, hsnd a x hx, weightOperator_groupAction E hE.blocks, G, G, hgh a x hx]
  unfold FibreAlgebra.actOnEquation
  rw [(parts_gaugeToFibreAlgebra hW hP _).1, (parts_gaugeToFibreAlgebra hW hP _).2.2]
  apply WithLp.ofLp_injective
  ext <;> simp [map_sub]
end
