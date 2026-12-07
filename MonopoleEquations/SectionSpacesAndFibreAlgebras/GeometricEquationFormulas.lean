import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeActionCorrespondence
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem equation_apply_eq (hE : DeformationExpansion) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts)
    (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (𝒮.equation t u).1 a x = WithLp.toLp 2
      (P.curvatureResidual (𝒟.coupling t) ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x - 𝒟.perturbation t a x,
        P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x) := by
  have hF : (𝒮.equation t u).1 a x = (𝒮.constantTerm t).1 a x + (𝒮.linearTerm t u).1 a x + (𝒮.quadraticTerm t u u).1 a x := by
    simp only [ScaledGaugeSystem.equation, Submodule.coe_add, Pi.add_apply]
  rw [hF, hG.constantTerm_apply t a x hx, hG.linearTerm_apply t u a x hx, hG.quadraticTerm_apply t u u a x hx]
  have hA : DifferentiableAt ℝ (𝒟.referencePotential t a) x := differentiableAt_of_contDiffOn_chartTarget (((𝒟.isConnection_referencePotential t).smooth) a) hx
  have hu : DifferentiableAt ℝ (u.1 a) x := differentiableAt_of_contDiffOn_chartTarget (u.2.1.1 a) hx
  obtain ⟨h1, h2⟩ := curvatureResidual_chiralOperator_translate P hP hE (𝒟.coupling t) ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (u.1 a) x hA hu
  show _ = WithLp.toLp 2 (P.curvatureResidual (𝒟.coupling t) ((𝒟.metric t).frame a) (fun y => 𝒟.referencePotential t a y + (u.1 a y).fst)
      (fun y => (u.1 a y).snd) x - 𝒟.perturbation t a x,
    P.chiralOperator ((𝒟.metric t).frame a) (fun y => 𝒟.referencePotential t a y + (u.1 a y).fst) (fun y => (u.1 a y).snd) x)
  rw [h1, h2]
  apply orthogonalSum_ext
  · simp only [WithLp.add_fst, WithLp.toLp_fst, DeformationPath.deformationOperator]
    abel
  · simp only [WithLp.add_snd, WithLp.toLp_snd, DeformationPath.deformationOperator]
    abel

theorem deformationOperator_apply_of_isGeometric (hDD : CodiffSelfDualIdentities) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) (u v : B.configCocycle.smoothSections)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (v.1 a) x =
      WithLp.toLp 2 (WithLp.toLp 2 ((𝒮.sliceOperator t u v).1 a x, ((𝒮.linearizedEquation t u v).1 a x).fst),
        ((𝒮.linearizedEquation t u v).1 a x).snd) := by
  have hδ : (𝒮.sliceOperator t u v).1 a x = (𝒟.deformationOperator t v.1 a x).fst.fst + P.gaugeFixingQuadraticPart (u.1 a x) (v.1 a x) := by
    simp only [ScaledGaugeSystem.sliceOperator, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
    rw [hG.sliceBaseOperator_apply t v a x hx, hG.sliceCorrection_apply u v a x hx]
  have hDF : (𝒮.linearizedEquation t u v).1 a x = WithLp.toLp 2 ((𝒟.deformationOperator t v.1 a x).fst.snd, (𝒟.deformationOperator t v.1 a x).snd) +
      P.equationQuadraticPart (𝒟.coupling t) (u.1 a x) (v.1 a x) + P.equationQuadraticPart (𝒟.coupling t) (v.1 a x) (u.1 a x) := by
    simp only [ScaledGaugeSystem.linearizedEquation, LinearMap.add_apply, LinearMap.flip_apply, Submodule.coe_add, Pi.add_apply]
    rw [hG.linearTerm_apply t v a x hx, hG.quadraticTerm_apply t u v a x hx, hG.quadraticTerm_apply t v u a x hx]
  rw [hδ, hDF]
  show P.deformationOperator _ _ (fun y => 𝒟.referencePotential t a y + (u.1 a y).fst) (fun y => (u.1 a y).snd) (v.1 a) x = _
  rw [deformationOperator_translate P hP hDD]
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, DeformationPath.deformationOperator, add_assoc]

theorem infinitesimalAction_apply_of_isGeometric (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.adjointCocycle.smoothSections)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (𝒮.infinitesimalAction t u ξ).1 a x =
      P.infinitesimalGaugeAction ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (ξ.1 a) x := by
  have hd : (𝒮.infinitesimalAction t u ξ).1 a x = (P.infinitesimalToFibreAlgebra (ξ.1 a x)).actOnConfig (u.1 a x) +
      FibreAlgebra.negDerivMulStar (P.fibreAlgebraCovariantDeriv ((𝒟.metric t).frame a) (𝒟.referencePotential t a) ((𝒮.infinitesimalEmbedding ξ).1 a) x) (FibreAlgebra.mk 1 1 1 1) := by
    simp only [ScaledGaugeSystem.infinitesimalAction, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      Submodule.coe_add, Pi.add_apply]
    rw [hG.configRep_apply _ u a x hx, hG.infinitesimalInclusion_apply ξ a x hx, hG.derivCoupling_apply _ _ a x hx, hG.covDeriv_apply t _ a x hx, hG.one_apply a x hx]
  have hξd : DifferentiableAt ℝ (ξ.1 a) x := differentiableAt_of_contDiffOn_chartTarget (ξ.2.1.1 a) hx
  have hev : (𝒮.infinitesimalEmbedding ξ).1 a =ᶠ[𝓝 x] fun y => P.infinitesimalToFibreAlgebra (ξ.1 a y) := eventuallyEq_of_eqOn_chartTarget (fun y hy => hG.infinitesimalInclusion_apply ξ a y hy) hx
  have hn : ∀ i, (P.fibreAlgebraCovariantDeriv ((𝒟.metric t).frame a) (𝒟.referencePotential t a) ((𝒮.infinitesimalEmbedding ξ).1 a) x i).gaugePart =
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (((𝒟.metric t).frame a).directionalDeriv i (ξ.1 a) x) + (InfinitesimalGaugeAlgebra.toGaugeAlgebra (𝒟.referencePotential t a x i) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ.1 a x) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ.1 a x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (𝒟.referencePotential t a x i)) := by
    intro i
    rw [gaugePart_fibreAlgebraCovariantDeriv_of_eventuallyEq hW hP _ _ _ _ x hev (differentiableAt_infinitesimalToFibreAlgebra hW hP hξd) i, hG.infinitesimalInclusion_apply ξ a x hx, gaugePart_infinitesimalToFibreAlgebra hW hP]
    simp only [gaugePart_infinitesimalToFibreAlgebra hW hP]
    rw [Frame.directionalDeriv_continuousLinearMap InfinitesimalGaugeAlgebra.toGaugeAlgebra hξd i, add_sub_assoc]
  rw [hd]
  show _ = P.infinitesimalGaugeAction _ (fun y => 𝒟.referencePotential t a y + (u.1 a y).fst) (fun y => (u.1 a y).snd) (ξ.1 a) x
  rw [infinitesimalGaugeAction_translate]
  apply orthogonalSum_ext
  · refine PiLp.ext fun i => ?_
    simp only [WithLp.add_fst, FibreAlgebra.actOnConfig, FibreAlgebra.negDerivMulStar, WithLp.toLp_fst, PiLp.add_apply, PiLp.sub_apply,
      PiLp.toLp_apply, cotangentTensorMap_one_apply, adjointPart_infinitesimalToFibreAlgebra hW hP, gaugePart_mk_one hW hP, star_one, mul_one, hn i,
      map_add, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]
    rw [← GaugeAlgebraBracketFormulas.bracket_def]
    abel
  · simp only [WithLp.add_snd, FibreAlgebra.actOnConfig, FibreAlgebra.negDerivMulStar, WithLp.toLp_snd, positivePart_infinitesimalToFibreAlgebra hW hP, add_zero]

end ConfigurationCorrespondence
end MonopoleEquations
