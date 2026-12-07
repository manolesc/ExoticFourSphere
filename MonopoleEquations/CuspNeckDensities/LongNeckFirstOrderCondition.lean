import MonopoleEquations.CuspNeckDensities.DensityFamilyJetBounds
import MonopoleEquations.CuspNeckDensities.DensityTraceSecondDerivLowerBound
import MonopoleEquations.CuspNeckDensities.NeckDiscChartLatticeCount
import MonopoleEquations.CuspNeckDensities.HolomorphicCoordDerivComparison
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem jetBoundedOn_fifteen_of_eventuallyEq_zero {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {C : ℝ} (hC : 0 ≤ C) {S : Set E} {f : E → A} (h : ∀ x ∈ S, f =ᶠ[𝓝 x] fun _ => 0) : JetBoundedOn 15 C S f := by
  intro x hx
  constructor
  · filter_upwards [(h x hx).eventually_nhds] with y hy
    exact contDiffAt_const.congr_of_eventuallyEq hy
  · intro j _
    rw [iteratedFDeriv_congr_of_eventuallyEq (h x hx) j]
    simpa using hC

theorem jetBoundedOn_fifteen_mono {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {C C' : ℝ} (hC : C ≤ C') {S : Set E} {f : E → A} (h : JetBoundedOn 15 C S f) : JetBoundedOn 15 C' S f :=
  fun x hx => ⟨(h x hx).1, fun j hj => ((h x hx).2 j hj).trans hC⟩

theorem exists_isNeckCentre_neckDiscChart_zero_eq [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {τ₀ : ℝ} (hτ : τ₀ ≤ -3) {x₀ : ℂ} (hx : ‖x₀‖ < 1) (hx0 : x₀ ≠ 0)
    (h1 : P.thickRadius ≤ -logNorm (localCoordAtOne (exp x₀))) (h2 : -logNorm (localCoordAtOne (exp x₀)) ≤ 2 * P.baseModulus - P.thickRadius) :
    ∃ ζ X ε, IsNeckCentre P (P.rampedModulus τ₀) ζ X ε ∧ neckDiscChart P (P.rampedModulus τ₀) ε ζ 0 = x₀ := by
  have k := constant_bounds hS
  have hl : 3 * P.baseModulus ≤ P.rampedModulus τ₀ := by
    rw [(hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ₀).2.2.1 (by linarith)]
    have : 3 ≤ Real.exp (-τ₀ - 1) := by linarith [Real.add_one_le_exp (-τ₀ - 1)]
    nlinarith
  have hζ0 : localCoordAtOne (exp x₀) ≠ 0 := by
    have := ((Fact.out : TwoArtanhHalfProperties).norm_localCoord_exp_bounds x₀ hx.le).1
    have p : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    exact norm_pos_iff.mp (by linarith)
  have p0 : 0 < P.baseModulus := by linarith
  have pl : 0 < P.rampedModulus τ₀ := by linarith
  obtain ⟨r1, r2, -⟩ := radialNeckRescale_ne_zero_and_logNorm hS.isAdmissible.isNeckCoordinate p0 pl hζ0
  have hm : P.thickRadius ≤ min (2 * P.baseModulus) (2 * P.rampedModulus τ₀) / 4 := by
    rw [min_eq_left (by linarith)]
    have := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := hS.isAdmissible.one_le_lengthOffset; unfold LengthIndependentData.thickRadius; linarith
  refine ⟨radialNeckMap P.profile P.profileInv P.baseModulus (P.rampedModulus τ₀) (localCoordAtOne (exp x₀)), _, _, ⟨hl, r1, rfl, ?_, ?_, rfl⟩, ?_⟩
  · rw [r2]; exact le_lineNeckRescale hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hm h1
  · rw [r2]; exact lineNeckRescale_le_sub hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hm h2
  · have n := ((hS.modulusChangeSpec.map_near_latticePoint P.baseModulus (P.rampedModulus τ₀) (by linarith) (by linarith) x₀ 0 0).2
      (by rw [latticePoint_zero_zero, sub_zero]; exact hx)).1
    rw [latticePoint_zero_zero, latticePoint_zero_zero, sub_zero, zero_add] at n
    have g := hS.modulusChangeSpec.modulusChange_comp P.baseModulus (P.rampedModulus τ₀) P.baseModulus (by linarith) (by linarith) (by linarith) x₀
    simp only [neckDiscChart, surfacePoint, mul_zero, Complex.exp_zero, mul_one]
    rw [← n, g.1, (hS.modulusChangeSpec.modulusChange_comp P.baseModulus P.baseModulus P.baseModulus (by linarith) (by linarith) (by linarith) x₀).2]

theorem holomorphicCoordFamily_base_eq [Fact NeckRescalingFamilyProperties] (hS : P.StandardHypotheses) {l X ε τ₀ : ℝ} {ζ : ℂ} (c : IsNeckCentre P l ζ X ε) (ξ : ℂ) :
    holomorphicCoordFamily P l X ε τ₀ (τ₀, ξ) = ξ := by
  have k := constant_bounds hS
  have e0 : 0 < ε := by linarith [(c.radius_bounds hS).1]
  have pl : 0 < 2 * l := by linarith [c.three_mul_baseModulus_le]
  simp only [holomorphicCoordFamily, holomorphicCoordAtModulus, modulusOfTime, sub_self, neg_zero, Real.exp_zero, mul_one]
  rw [lineNeckRescale_self hS.isAdmissible.isNeckCoordinate pl, lineNeckRescale_self hS.isAdmissible.isNeckCoordinate pl]
  have : (X - (X - ε * ξ.re)) / ε = ξ.re := by field_simp; ring
  rw [this, Complex.re_add_im]

end MonopoleEquations.LongNeckCharts

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.LongNeckCharts MonopoleEquations.BubbleGluing

theorem neckFirstOrderCondition_holds [Fact CarriesHolomorphicallySpec] [Fact TraceSecondDerivRules] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact SmoothDiffeoFamilyClosure] [Fact NeckRescalingFamilyProperties] [Fact ProfileFunctionProperties]
    [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact NeckRescaleProperties] : NeckFirstOrderConditionHolds := by
  intro P hS
  obtain ⟨C1, a1, hZ⟩ := exists_jetBoundedOn_holomorphicCoordFamily hS
  obtain ⟨C2, a2, hU⟩ := exists_jetBoundedOn_densityFamily hS
  obtain ⟨C3, a3, hL⟩ := exists_norm_le_mul_norm_fderiv_holomorphicCoordAtModulus hS
  obtain ⟨C4, a4, hP⟩ := exists_inv_le_traceSecondDeriv_densityOfHolomorphicCoord hS
  refine ⟨C1 + C2 + C3 + C4, by linarith, fun t _ τ₀ hτ x₀ hx hx0 h1 h2 => ?_⟩
  obtain ⟨ζ, X, ε, c, hctr⟩ := exists_isNeckCentre_neckDiscChart_zero_eq hS hτ hx hx0 h1 h2
  have k := constant_bounds hS
  have hl := c.baseModulus_le hS
  have pl : 0 < P.rampedModulus τ₀ := by linarith
  have hW : ∀ σ ∈ Icc (τ₀ - 1) (τ₀ + 1), σ ≤ -2 ∧ P.rampedModulus τ₀ / 3 ≤ modulusOfTime (P.rampedModulus τ₀) τ₀ σ ∧
      modulusOfTime (P.rampedModulus τ₀) τ₀ σ ≤ 3 * P.rampedModulus τ₀ ∧ P.baseModulus ≤ modulusOfTime (P.rampedModulus τ₀) τ₀ σ := fun σ hσ => by
    obtain ⟨b1, b2⟩ := modulusOfTime_bounds pl (show |σ - τ₀| ≤ 1 from abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    exact ⟨by linarith [hσ.2], b1, b2, by linarith [c.three_mul_baseModulus_le]⟩
  have hbe : ∀ y ∈ ball (0 : ℂ) 1, P.cuspDepthOfData (neckDiscChart P (P.rampedModulus τ₀) ε ζ y) = 0 := fun y hy => cuspDepth_surfacePoint hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hy)
  have hbe0 : P.cuspDepthOfData x₀ = 0 := by rw [← hctr]; exact hbe 0 (mem_ball_self one_pos)
  refine ⟨neckDiscChart P (P.rampedModulus τ₀) ε ζ, holomorphicCoordFamily P (P.rampedModulus τ₀) X ε τ₀, fun _ => 0, densityFamily P (P.rampedModulus τ₀) X ε τ₀, fun _ => 0, MonopoleEquations.LongNeckCharts.angleShear ε, ?_⟩
  refine ⟨hctr, fun ξ hξ => surfacePoint_mem_offPunctures hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hξ), ?_, fun ξ _ => holomorphicCoordFamily_base_eq hS c ξ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · exact ((contDiff_const.mul Complex.imCLM.contDiff).neg).contDiffOn
  · exact jetBoundedOn_fifteen_mono (by linarith) (hZ _ ζ X ε τ₀ c)
  · exact jetBoundedOn_fifteen_of_eventuallyEq_zero (by linarith) (fun _ _ => EventuallyEq.rfl)
  · exact jetBoundedOn_fifteen_mono (by linarith) (hU _ ζ X ε τ₀ c)
  · exact jetBoundedOn_fifteen_of_eventuallyEq_zero (by linarith) (fun _ _ => EventuallyEq.rfl)
  · intro σ hσ ξ hξ v
    obtain ⟨-, b1, b2, -⟩ := hW σ hσ
    have := hL _ ζ X ε _ c b1 b2 ξ hξ v
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro σ hσ ξ hξ
    obtain ⟨b0, -, -, b3⟩ := hW σ hσ
    have := carriesHolomorphicallyAt_neckDiscChart hS c b3 t hξ
    show CarriesHolomorphicallyAt _ (P.fibreData t σ P.baseBound) _ _
    rw [fibreData_baseBound_eq hS b0 t, ← modulusOfTime_eq_rampedModulus hS b0 (show τ₀ ≤ -2 by linarith)]
    exact this
  · intro σ hσ ξ hξ
    obtain ⟨-, b1, b2, -⟩ := hW σ hσ
    obtain ⟨s1, s2⟩ := hP _ ζ X ε _ c b1 b2 ξ hξ
    refine ⟨densityOfHolomorphicCoord P (P.rampedModulus τ₀) (modulusOfTime (P.rampedModulus τ₀) τ₀ σ) X ε, s1, Filter.Eventually.of_forall fun y => rfl, ?_⟩
    refine le_trans ?_ s2
    exact inv_anti₀ (by linarith) (by linarith)
  · intro σ _ ξ hξ
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    rw [hbe y hy]; simp
  · apply jetBoundedOn_fifteen_of_eventuallyEq_zero (by linarith)
    intro ξ hξ
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    rw [hbe y hy, hbe0, sub_self]
  · intro ξ hξ
    have e : (fun ξ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (neckDiscChart P (P.rampedModulus τ₀) ε ζ ξ))) =ᶠ[𝓝 ξ] fun _ => Real.log (P.constants.lengthOffset + 0) := by
      filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
      rw [hbe y hy]
    rw [e.fderiv_eq]; simp
  · intro x
    obtain ⟨T, hT, hT'⟩ := exists_card_le_modulus_neckDiscChart_preimage_lattice hS c x
    refine ⟨T, hT.trans ?_, hT'⟩
    nlinarith

instance instFactNeckFirstOrderConditionHolds
    [Fact CarriesHolomorphicallySpec] [Fact TraceSecondDerivRules] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact SmoothDiffeoFamilyClosure] [Fact NeckRescalingFamilyProperties] [Fact ProfileFunctionProperties]
    [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact NeckRescaleProperties] : Fact NeckFirstOrderConditionHolds := ⟨neckFirstOrderCondition_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
