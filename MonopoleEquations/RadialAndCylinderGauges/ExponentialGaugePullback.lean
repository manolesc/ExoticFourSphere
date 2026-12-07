import MonopoleEquations.RadialAndCylinderGauges.CylinderGaugePullbackEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderGaugePullback
open PlanarFieldEquations

def expPullback (g : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAmbientAlgebra 2 2 := g (Complex.exp w)

theorem contDiff_expPullback {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge puncturedPlane g) : ContDiff ℝ ∞ (expPullback g) :=
  hg.contDiffOn.comp_contDiff Complex.contDiff_exp (fun w => Complex.exp_ne_zero w)

theorem isSmoothUnitaryGauge_expPullback {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge puncturedPlane g) : IsSmoothUnitaryGauge Set.univ (expPullback g) where
  contDiffOn := (contDiff_expPullback hg).contDiffOn
  mem_unitary := fun w _ => hg.mem_unitary _ (Complex.exp_ne_zero w)

theorem deriv_expPullback_eq_of_gaugeAction (hGF : GaugeActionCoordFormulas) (hCZ : CylinderCoverProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {c c' : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2} (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hg : IsSmoothUnitaryGauge puncturedPlane g)
    (hrel : ∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) (w : ℂ) :
    derivAlongReal (expPullback g) w = expPullback g w * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (cylinderMetric τ) (toCylinderFrame c) w) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (cylinderMetric τ) (toCylinderFrame c') w) * expPullback g w ∧
    derivAlongImag (expPullback g) w = expPullback g w * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (cylinderMetric τ) (toCylinderFrame c) w) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (cylinderMetric τ) (toCylinderFrame c') w) * expPullback g w := by
  have e1 : toCylinderFrame c' = toCylinderFrame (planarGaugeAction (warpedMetric τ) g c) := by
    funext w; simp only [toCylinderFrame, fieldPullback]; rw [hrel _ (Complex.exp_ne_zero w)]
  have e2 : toCylinderFrame (planarGaugeAction (warpedMetric τ) g c) = planarGaugeAction (cylinderMetric τ) (expPullback g) (toCylinderFrame c) := hCZ.2.2.2.2.1 τ hτ g c hg hc
  have hcC : ContDiffOn ℝ ∞ (toCylinderFrame c) Set.univ := ((hCZ.2.1 c).2.2.2.2.1 hc).contDiffOn
  have hG := isSmoothUnitaryGauge_expPullback hg
  have h := (hGF (cylinderMetric τ) Set.univ (cylinderMetric_isSmoothPositiveOn τ hτ) (expPullback g) hG (toCylinderFrame c) hcC).2.2.2 w trivial
  rw [e1, e2]
  obtain ⟨hAt, hAh, -, -, -, -, hdt, hdh, -⟩ := h
  have hu : star (expPullback g w) * expPullback g w = 1 := Unitary.star_mul_self_of_mem (hG.mem_unitary w trivial)
  constructor
  · rw [hAt, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hdt]
    simp only [sub_mul, mul_assoc, hu, mul_one]; abel
  · rw [hAh, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hdh]
    simp only [sub_mul, mul_assoc, hu, mul_one]; abel

theorem torusVector_commute_torusExp (hA : FrameChangeActionProperties) (hT : TypeClassificationProperties) (y : Fin 4 → ℝ) (θ : ℝ) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ = torusExp y θ * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hadd, -, hder, -⟩ := hA
  obtain ⟨-, -, -, -, -, hsm, -⟩ := hT
  have h1 : HasDerivAt (fun t => torusExp y (θ + t)) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y (θ + 0)) 0 :=
    HasDerivAt.comp_const_add θ 0 (hder y (θ + 0))
  have h2 : HasDerivAt (fun t => torusExp y (θ + t)) (torusExp y θ * (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y 0)) 0 := by
    have := (hder y 0).const_mul (torusExp y θ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact hadd y θ t
  have := h1.unique h2
  simpa [(hsm y).2] using this

end CylinderGaugePullback
end MonopoleEquations
