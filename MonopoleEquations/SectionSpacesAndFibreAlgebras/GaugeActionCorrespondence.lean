import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraConjugation
import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorTranslation
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {p q : OrthogonalSum W W'} (h1 : p.fst = q.fst)
    (h2 : p.snd = q.snd) : p = q := by
  rw [← toLp_fst_snd p, ← toLp_fst_snd q, h1, h2]

theorem differentiableAt_of_contDiffOn_chartTarget {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A} {a : Fin 𝒜.numCharts}
    (hf : ContDiffOn ℝ ∞ f (𝒜.chartTarget a)) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by simp)

theorem eventuallyEq_of_eqOn_chartTarget {A : Type} {f g : RealFourSpace → A} {a : Fin 𝒜.numCharts} (h : ∀ y ∈ 𝒜.chartTarget a, f y = g y) {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : f =ᶠ[𝓝 x] g :=
  Filter.eventually_of_mem ((𝒜.chart a).open_target.mem_nhds hx) h

theorem configuration_gaugeAction_eq_gaugeTransform (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hg : B.IsGaugeTransformation g) (w : B.fibreAlgebraCocycle.smoothSections) (hw : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x))
    (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (𝒟.configuration t (𝒮.gaugeAction t w u).1).potential a x = ((𝒟.metric t).applyGauge g (𝒟.configuration t u.1)).potential a x ∧
    (𝒟.configuration t (𝒮.gaugeAction t w u).1).matterField a x = ((𝒟.metric t).applyGauge g (𝒟.configuration t u.1)).matterField a x := by
  have hact : (𝒮.gaugeAction t w u).1 a x = (w.1 a x).actOnConfig (u.1 a x) +
      FibreAlgebra.negDerivMulStar (P.fibreAlgebraCovariantDeriv ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (w.1 a) x) (w.1 a x) := by
    show (𝒮.configRep w u + 𝒮.derivCoupling (𝒮.covDeriv t w) w).1 a x = _
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, hG.configRep_apply w u a x hx, hG.derivCoupling_apply _ w a x hx,
      hG.covDeriv_apply t w a x hx]
  have hgx : g a x * star (g a x) = 1 := Unitary.mul_star_self_of_mem (hg.mem_unitary a x hx)
  have hgd : DifferentiableAt ℝ (g a) x := differentiableAt_of_contDiffOn_chartTarget (hg.smooth a) hx
  have hev : w.1 a =ᶠ[𝓝 x] fun y => P.gaugeToFibreAlgebra (g a y) := eventuallyEq_of_eqOn_chartTarget (hw a) hx
  have hn : ∀ i, (P.fibreAlgebraCovariantDeriv ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (w.1 a) x i).gaugePart =
      ((𝒟.metric t).frame a).directionalDeriv i (g a) x + InfinitesimalGaugeAlgebra.toGaugeAlgebra (𝒟.referencePotential t a x i) * g a x -
        g a x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (𝒟.referencePotential t a x i) := by
    intro i
    rw [gaugePart_fibreAlgebraCovariantDeriv_of_eventuallyEq hW hP _ _ _ _ x hev (differentiableAt_gaugeToFibreAlgebra hW hP hgd) i, hw a x hx, gaugePart_gaugeToFibreAlgebra hW hP]
    simp only [gaugePart_gaugeToFibreAlgebra hW hP]
  constructor
  · show 𝒟.referencePotential t a x + ((𝒮.gaugeAction t w u).1 a x).fst =
      gaugeTransform ((𝒟.metric t).frame a) (g a) (fun y => 𝒟.referencePotential t a y + (u.1 a y).fst) x
    rw [hact]
    refine PiLp.ext fun i => ?_
    simp only [WithLp.add_fst, FibreAlgebra.actOnConfig, FibreAlgebra.negDerivMulStar, WithLp.toLp_fst, PiLp.add_apply, PiLp.toLp_apply,
      gaugeTransform, cotangentTensorMap_one_apply, hn i]
    rw [hw a x hx, adjointPart_gaugeToFibreAlgebra hW hP, gaugePart_gaugeToFibreAlgebra hW hP, ← add_adjointAction_sub_ofGaugeAlgebra_eq (g a x) _ hgx]
    abel
  · show ((𝒮.gaugeAction t w u).1 a x).snd = P.groupAction (g a x) (u.1 a x).snd
    rw [hact, hw a x hx]
    simp only [WithLp.add_snd, FibreAlgebra.actOnConfig, FibreAlgebra.negDerivMulStar, WithLp.toLp_snd, positivePart_gaugeToFibreAlgebra hW hP, add_zero]

end ConfigurationCorrespondence
end MonopoleEquations
