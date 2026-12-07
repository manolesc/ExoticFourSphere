import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace IntertwiningCoefficient
open PlanarFieldEquations

abbrev AmbientAlgebra : Type := GaugeAmbientAlgebra 2 2

def connectionFirstComponent : FieldSpace →L[ℝ] GaugeAlgebra := (PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) 0) ∘L WithLp.fstL 2 ℝ _ _
def connectionThirdComponent : FieldSpace →L[ℝ] GaugeAlgebra := (PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) 2) ∘L WithLp.fstL 2 ℝ _ _
theorem connectionFirstComponent_apply (v : FieldSpace) : connectionFirstComponent v = v.fst 0 := rfl
theorem connectionThirdComponent_apply (v : FieldSpace) : connectionThirdComponent v = v.fst 2 := rfl

def mulRightBilin : AmbientAlgebra →L[ℝ] AmbientAlgebra →L[ℝ] AmbientAlgebra := (ContinuousLinearMap.mul ℝ AmbientAlgebra).flip
def mulLeftBilin : AmbientAlgebra →L[ℝ] AmbientAlgebra →L[ℝ] AmbientAlgebra := ContinuousLinearMap.mul ℝ AmbientAlgebra

def intertwiningCoeff (a a' : ℂ → GaugeAlgebra) (z : ℂ) : AmbientAlgebra →L[ℝ] AmbientAlgebra :=
  (mulRightBilin ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra) (a z) + ((-mulLeftBilin) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra) (a' z)

theorem intertwiningCoeff_apply (a a' : ℂ → GaugeAlgebra) (z : ℂ) (G : AmbientAlgebra) :
    intertwiningCoeff a a' z G = G * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a z) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (a' z) * G := by
  simp [intertwiningCoeff, mulRightBilin, mulLeftBilin, sub_eq_add_neg]

theorem contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h : radialCutoff =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [(continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 2 by norm_num))]
        with w hw
      exact Real.smoothTransition.one_of_one_le (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => 2 - 2 * ‖w‖) z := contDiffAt_const.sub (contDiffAt_const.mul h1)
    exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z h2

theorem one_sub_mul_radialCutoff_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 0 ≤ 1 - (1 - τ) * radialCutoff z := by
  have h1 : 0 ≤ radialCutoff z := Real.smoothTransition.nonneg _
  have h2 : radialCutoff z ≤ 1 := Real.smoothTransition.le_one _
  nlinarith [hτ.1, hτ.2]

theorem warpedMetric_isSmoothPositiveOn {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane where
  isOpen := isOpen_compl_singleton
  contDiffOn_logConformalFactor := fun z hz => by
    have hz' : z ≠ 0 := hz
    exact ((contDiffAt_const.mul contDiff_radialCutoff.contDiffAt).mul
      ((contDiffAt_norm ℝ hz').log (norm_ne_zero_iff.mpr hz'))).contDiffWithinAt
  contDiffOn_firstFiberWarp := (contDiff_const.add ((contDiff_const.sub (contDiff_const.mul contDiff_radialCutoff)).mul
    ((Real.contDiff_cosh.comp Complex.reCLM.contDiff).sub contDiff_const))).contDiffOn
  contDiffOn_secondFiberWarp := (contDiff_const.add ((contDiff_const.sub (contDiff_const.mul contDiff_radialCutoff)).mul
    ((Real.contDiff_cosh.comp Complex.imCLM.contDiff).sub contDiff_const))).contDiffOn
  fiberWarps_pos z _ := by
    have h := one_sub_mul_radialCutoff_nonneg hτ z
    have c1 := Real.one_le_cosh z.re
    have c2 := Real.one_le_cosh z.im
    constructor
    · show 0 < 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1)
      nlinarith [mul_nonneg h (sub_nonneg.mpr c1)]
    · show 0 < 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1)
      nlinarith [mul_nonneg h (sub_nonneg.mpr c2)]

theorem contDiffOn_potentialRe {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (potentialRe (warpedMetric τ) c) puncturedPlane :=
  ((warpedMetric_isSmoothPositiveOn hτ).contDiffOn_logConformalFactor.exp).smul (connectionFirstComponent.contDiff.comp_contDiffOn hc)

theorem contDiffOn_potentialIm {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (potentialIm (warpedMetric τ) c) puncturedPlane :=
  ((warpedMetric_isSmoothPositiveOn hτ).contDiffOn_logConformalFactor.exp).smul (connectionThirdComponent.contDiff.comp_contDiffOn hc)

theorem contDiffOn_intertwiningCoeff {a a' : ℂ → GaugeAlgebra} (ha : ContDiffOn ℝ ∞ a puncturedPlane) (ha' : ContDiffOn ℝ ∞ a' puncturedPlane) :
    ContDiffOn ℝ ∞ (intertwiningCoeff a a') puncturedPlane :=
  ((mulRightBilin ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra).contDiff.comp_contDiffOn ha).add (((-mulLeftBilin) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra).contDiff.comp_contDiffOn ha')

theorem derivAlong_eq_intertwiningCoeff_of_gaugeAction [Fact GaugeActionCoordFormulas] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {c c' : ℂ → FieldSpace} {g : ℂ → AmbientAlgebra}
    (hg : IsSmoothUnitaryGauge puncturedPlane g) (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hcc : ∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) {z : ℂ} (hz : z ∈ puncturedPlane) :
    derivAlongReal g z = intertwiningCoeff (potentialRe (warpedMetric τ) c) (potentialRe (warpedMetric τ) c') z (g z) ∧ derivAlongImag g z = intertwiningCoeff (potentialIm (warpedMetric τ) c) (potentialIm (warpedMetric τ) c') z (g z) := by
  have GF := ((Fact.out : GaugeActionCoordFormulas) (warpedMetric τ) puncturedPlane (warpedMetric_isSmoothPositiveOn hτ) g hg c hc).2.2.2 z hz
  have hu : star (g z) * g z = 1 := Unitary.star_mul_self_of_mem (hg.mem_unitary z hz)
  have eA : potentialRe (warpedMetric τ) c' z = potentialRe (warpedMetric τ) (planarGaugeAction (warpedMetric τ) g c) z := by simp only [potentialRe, hcc z hz]
  have eH : potentialIm (warpedMetric τ) c' z = potentialIm (warpedMetric τ) (planarGaugeAction (warpedMetric τ) g c) z := by simp only [potentialIm, hcc z hz]
  constructor
  · rw [intertwiningCoeff_apply, eA, GF.1, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, GF.2.2.2.2.2.2.1]
    simp only [sub_mul, mul_assoc, hu, mul_one]
    abel
  · rw [intertwiningCoeff_apply, eH, GF.2.1, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, GF.2.2.2.2.2.2.2.1]
    simp only [sub_mul, mul_assoc, hu, mul_one]
    abel

end IntertwiningCoefficient
end MonopoleEquations
