import MonopoleEquations.CuspNeckDensities.NeckChartParameters
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


variable {P : LengthIndependentData}

def NeckChartParameters.withZeroDeformation (i : NeckChartParameters P) : NeckChartParameters P := { i with perturbation := 0, abs_perturbation_le_one := by simp }
def NeckChartParameters.deformedCoordinate (i : NeckChartParameters P) (q : ℝ × ℂ) : ℂ :=
  ((i.perturbation * (neckRadiusRatio P)⁻¹ * (i.withZeroDeformation.neckCoordinate q / i.radius - i.neckCoordinate q / i.radius) : ℝ) : ℂ) + q.2.im * I

theorem hasUniformDerivBounds_snd_im [Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} : HasUniformDerivBounds k (NeckChartParameters.basePointSet (P := P)) 1 (fun _ q => q.2.im) := by
  have := hasUniformDerivBounds_affine (k := k) (S := NeckChartParameters.basePointSet (P := P)) (fun _ => (0 : ℝ))
    (fun _ => Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    (‖Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)‖ + 1) (fun i => ⟨by linarith, fun x hx => by
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx
      subst hx
      simp only [zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.imCLM_apply,
        Real.norm_eq_abs]
      have := (Complex.abs_im_le_norm i.discPoint).trans i.norm_discPoint_lt_one.le
      linarith [norm_nonneg (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))]⟩)
  simpa using this

theorem hasUniformDerivBounds_deformedCoordinate [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions] [Fact UniformDerivBoundsClosedUnderComp] [Fact NeckRescaleProperties] (hS : P.StandardHypotheses) :
    HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.deformedCoordinate q) := by
  obtain ⟨r0, r1, r2⟩ := neckRadiusRatio_bounds hS
  have h0 : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.withZeroDeformation.neckCoordinate q / i.radius) := hasUniformDerivBounds_reindex NeckChartParameters.withZeroDeformation (hasUniformDerivBounds_neckCoordinate_div_radius hS)
  have h1 := hasUniformDerivBounds_mul (hasUniformDerivBounds_const (k := 15) (S := NeckChartParameters.basePointSet (P := P)) (fun i : NeckChartParameters P => i.perturbation * (neckRadiusRatio P)⁻¹) (neckRadiusRatio P)⁻¹ ?_)
    (hasUniformDerivBounds_sub h0 (hasUniformDerivBounds_neckCoordinate_div_radius hS))
  · have h2 := hasUniformDerivBounds_continuousLinearMap_comp Complex.ofRealCLM h1
    have h3 := hasUniformDerivBounds_continuousLinearMap_comp (((ContinuousLinearMap.mul ℝ ℂ).flip I).comp Complex.ofRealCLM) (hasUniformDerivBounds_snd_im (P := P) (k := 15))
    exact hasUniformDerivBounds_add h2 h3
  · intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr r0)]
    have := i.abs_perturbation_le_one
    have : 0 < (neckRadiusRatio P)⁻¹ := inv_pos.mpr r0
    nlinarith [abs_nonneg i.perturbation]

theorem modulusOfTime_pos {l τ σ : ℝ} (hl : 0 < l) : 0 < modulusOfTime l τ σ := mul_pos hl (Real.exp_pos _)

section
variable [Fact NeckRescalingFamilyProperties] {l X ε τ₀ : ℝ} {ζ : ℂ}

theorem lineNeckRescale_eq_neckCoordinate_of_le (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) (h : X ≤ l) (i : NeckChartParameters P) (hl : i.modulus = l) (hY : i.radius = X) (hs : i.perturbation = 1)
    (hτ : i.centreTime = τ₀) (q : ℝ × ℂ) :
    lineNeckRescale P.profile P.profileInv (2 * l) (2 * modulusOfTime l τ₀ q.1) (X - ε * q.2.re) = i.neckCoordinate q ∧
    lineNeckRescale P.profile P.profileInv (2 * l) (2 * modulusOfTime l τ₀ q.1) X = i.withZeroDeformation.neckCoordinate q ∧ ε = neckRadiusRatio P * i.radius := by
  have he : ε = neckRadiusRatio P * X := by rw [c.radius_eq, min_eq_left (by linarith)]
  refine ⟨?_, ?_, by rw [he, hY]⟩
  · simp only [NeckChartParameters.neckCoordinate, NeckChartParameters.scaledRadius, NeckChartParameters.radialFactor, hl, hY, hs, hτ, he]; congr 1; ring
  · simp only [NeckChartParameters.neckCoordinate, NeckChartParameters.scaledRadius, NeckChartParameters.radialFactor, NeckChartParameters.withZeroDeformation, hl, hY, hτ]; congr 1; ring

theorem lineNeckRescale_eq_sub_neckCoordinate_of_lt (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) (h : l < X) (i : NeckChartParameters P) (hl : i.modulus = l) (hY : i.radius = 2 * l - X)
    (hs : i.perturbation = -1) (hτ : i.centreTime = τ₀) (q : ℝ × ℂ) :
    lineNeckRescale P.profile P.profileInv (2 * l) (2 * modulusOfTime l τ₀ q.1) (X - ε * q.2.re) = 2 * modulusOfTime l τ₀ q.1 - i.neckCoordinate q ∧
    lineNeckRescale P.profile P.profileInv (2 * l) (2 * modulusOfTime l τ₀ q.1) X = 2 * modulusOfTime l τ₀ q.1 - i.withZeroDeformation.neckCoordinate q ∧ ε = neckRadiusRatio P * i.radius := by
  have he : ε = neckRadiusRatio P * (2 * l - X) := by rw [c.radius_eq, min_eq_right (by linarith)]
  have pl : 0 < l := by have := constant_bounds hS; linarith [c.three_mul_baseModulus_le]
  have p2 : 0 < 2 * modulusOfTime l τ₀ q.1 := by have := modulusOfTime_pos (τ := τ₀) (σ := q.1) pl; linarith
  refine ⟨?_, ?_, by rw [he, hY]⟩
  · rw [NeckChartParameters.neckCoordinate, hl, hτ, ← lineNeckRescale_sub_left hS.isAdmissible.isNeckCoordinate (by linarith) p2]
    simp only [NeckChartParameters.scaledRadius, NeckChartParameters.radialFactor, hY, hs, he]; congr 1; ring
  · show _ = _ - lineNeckRescale P.profile P.profileInv (2 * i.modulus) (2 * modulusOfTime i.modulus i.centreTime q.1) (i.withZeroDeformation.scaledRadius q)
    rw [hl, hτ, ← lineNeckRescale_sub_left hS.isAdmissible.isNeckCoordinate (by linarith) p2]
    simp only [NeckChartParameters.scaledRadius, NeckChartParameters.radialFactor, NeckChartParameters.withZeroDeformation, hY]; congr 1; ring

theorem holomorphicCoordFamily_eq_deformedCoordinate_of_le (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) (h : X ≤ l) (i : NeckChartParameters P) (hl : i.modulus = l) (hY : i.radius = X) (hs : i.perturbation = 1)
    (hτ : i.centreTime = τ₀) : holomorphicCoordFamily P l X ε τ₀ = i.deformedCoordinate := by
  funext q
  obtain ⟨a, b, e⟩ := lineNeckRescale_eq_neckCoordinate_of_le hS c h i hl hY hs hτ q
  obtain ⟨r0, -, -⟩ := neckRadiusRatio_bounds hS
  have y0 := (i.modulus_pos_radius_pos hS).2.1
  simp only [holomorphicCoordFamily, holomorphicCoordAtModulus, NeckChartParameters.deformedCoordinate]
  rw [a, b, e, hs]
  congr 2
  field_simp

theorem holomorphicCoordFamily_eq_deformedCoordinate_of_lt (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) (h : l < X) (i : NeckChartParameters P) (hl : i.modulus = l) (hY : i.radius = 2 * l - X)
    (hs : i.perturbation = -1) (hτ : i.centreTime = τ₀) : holomorphicCoordFamily P l X ε τ₀ = i.deformedCoordinate := by
  funext q
  obtain ⟨a, b, e⟩ := lineNeckRescale_eq_sub_neckCoordinate_of_lt hS c h i hl hY hs hτ q
  obtain ⟨r0, -, -⟩ := neckRadiusRatio_bounds hS
  have y0 := (i.modulus_pos_radius_pos hS).2.1
  simp only [holomorphicCoordFamily, holomorphicCoordAtModulus, NeckChartParameters.deformedCoordinate]
  rw [a, b, e, hs]
  congr 2
  field_simp
  ring
end

theorem exists_neckChartParameters_mem_basePointSet (hS : P.StandardHypotheses) {l X ε τ₀ : ℝ} {ζ : ℂ} (c : IsNeckCentre P l ζ X ε) {q : ℝ × ℂ}
    (hq : q ∈ Icc (τ₀ - 1) (τ₀ + 1) ×ˢ ball (0 : ℂ) 1) :
    ∃ i : NeckChartParameters P, i.modulus = l ∧ i.centreTime = τ₀ ∧ q ∈ i.basePointSet ∧
      ((X ≤ l ∧ i.radius = X ∧ i.perturbation = 1) ∨ (l < X ∧ i.radius = 2 * l - X ∧ i.perturbation = -1)) := by
  obtain ⟨⟨q1, q2⟩, q3⟩ := hq
  have hσ : |q.1 - τ₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hξ : ‖q.2‖ < 1 := by simpa using q3
  rcases le_or_gt X l with h | h
  · exact ⟨⟨l, X, 1, τ₀, q.1, q.2, c.three_mul_baseModulus_le, c.thickRadius_le_depth, h, by simp, hσ, hξ⟩, rfl, rfl, rfl, Or.inl ⟨h, rfl, rfl⟩⟩
  · exact ⟨⟨l, 2 * l - X, -1, τ₀, q.1, q.2, c.three_mul_baseModulus_le, by linarith [c.depth_le_two_mul_sub_thickRadius], by linarith, by simp, hσ, hξ⟩, rfl, rfl, rfl,
      Or.inr ⟨h, rfl, rfl⟩⟩

theorem exists_jetBoundedOn_holomorphicCoordFamily [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions] [Fact UniformDerivBoundsClosedUnderComp] [Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] (hS : P.StandardHypotheses) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l ζ X ε τ₀, IsNeckCentre P l ζ X ε →
      JetBoundedOn 15 C (Icc (τ₀ - 1) (τ₀ + 1) ×ˢ ball (0 : ℂ) 1) (holomorphicCoordFamily P l X ε τ₀) := by
  obtain ⟨hsm, C, hC0, hC⟩ := hasUniformDerivBounds_deformedCoordinate hS
  refine ⟨C + 1, by linarith, fun l ζ X ε τ₀ c q hq => ?_⟩
  obtain ⟨i, hl, hτ, hqi, hc⟩ := exists_neckChartParameters_mem_basePointSet hS c hq
  have e : holomorphicCoordFamily P l X ε τ₀ = i.deformedCoordinate := by
    rcases hc with ⟨h, hY, hs⟩ | ⟨h, hY, hs⟩
    · exact holomorphicCoordFamily_eq_deformedCoordinate_of_le hS c h i hl hY hs hτ
    · exact holomorphicCoordFamily_eq_deformedCoordinate_of_lt hS c h i hl hY hs hτ
  rw [e]
  refine ⟨hsm i q hqi, fun j hj => ?_⟩
  have := hC i q hqi j hj
  simp only [Pi.one_apply, mul_one] at this
  linarith

end MonopoleEquations.LongNeckCharts
