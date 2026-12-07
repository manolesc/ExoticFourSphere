import MonopoleEquations.ControlledCharts.ToricPotentialUniformBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace CellToricPotential
open BubbleGluing

theorem complexSecondDeriv_add_const (u : RealFourSpace → ℝ) (c : ℝ) : complexSecondDeriv (fun x => u x + c) = complexSecondDeriv u := by
  have : gradient (fun x => u x + c) = gradient u := by
    funext y; simp only [gradient, fderiv_add_const]
  funext x; unfold complexSecondDeriv; rw [this]

theorem potentialFrame_add_const (u : RealFourSpace → ℝ) (c : ℝ) : potentialFrame (fun x => u x + c) = potentialFrame u := by
  unfold potentialFrame; rw [complexSecondDeriv_add_const]

theorem contDiffAt_comp_realFourSpaceToComplexPair [hLO : Fact OrthogonalComplexStructureFacts] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexTwoSpace → F} {x : RealFourSpace}
    (h : ContDiffAt ℝ ∞ g (realFourSpaceToComplexPair x)) : ContDiffAt ℝ ∞ (g ∘ realFourSpaceToComplexPair) x := by
  obtain ⟨Le, -, hLs⟩ := hLO.out.exists_continuousLinearEquiv_complexPair
  rw [← hLs] at h ⊢
  exact h.comp x Le.symm.contDiff.contDiffAt

theorem scaledLogNormRadius_lt_of_abs_logNorm_lt (g : GluingData) (hL : 0 < g.depth) (κ : ComplexTwoSpace) (h1 : |logNorm κ.1| < g.depth / 25) (h2 : |logNorm κ.2| < g.depth / 25) :
    g.scaledLogNormRadius κ < 40 := by
  have hq : (0 : ℝ) < g.depth / 1000 := by positivity
  have k : ∀ z : ℂ, |logNorm z| < g.depth / 25 → ‖g.scaledLogNorm z‖ < 40 := fun z hz => by
    rw [Real.norm_eq_abs, GluingData.scaledLogNorm, GluingData.heightUnit, abs_div, abs_of_pos hq, div_lt_iff₀ hq]; linarith
  rw [GluingData.scaledLogNormRadius, Prod.norm_def]
  exact max_lt (k _ h1) (k _ h2)

theorem add_pos_of_admissibleToricParams (A t l₁ l₂ : ℝ) (hA : 1 ≤ A) (h : AdmissibleToricParams A t l₁ l₂) : 0 < A + l₁ ∧ 0 < A + l₂ :=
  ⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩

theorem complexSecondDeriv_cellPotential_mem_posDef_of_mem_endDomain [Fact ToricPotentialBoundedStrictlyPsh] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds] [hLj : Fact LogAbsDetFDerivPullbackProperties]
    [Fact ProfileFunctionProperties] (c : ConstantChoice) (g : GluingData) (hA : 1 ≤ c.lengthOffset) (hr : 0 < c.radius) (hr' : c.radius ≤ 1 / 10 ^ 6) (hL : 0 < g.depth)
    (κ : ComplexTwoSpace) (hκ : κ ∈ g.endDomain) : complexSecondDeriv (cellPotential c g ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace κ) ∈ posDefComplexLinearOperators := by
  obtain ⟨b1, b2⟩ := abs_logNorm_lt_of_mem_endDomain g hL κ hκ
  have hadm := admissibleToricParams_cellDepths c g hA hL κ b1.le b2.le
  obtain ⟨p0, p1⟩ := add_pos_of_admissibleToricParams _ _ _ _ hA hadm
  obtain ⟨C, hC, hfam⟩ := exists_uniform_bounds_potentialFrame_toricPotential c.lengthOffset c.radius (2 * Real.log (c.radius ^ 2 / 2)) hA hr hr'
  obtain ⟨hpt, -, -⟩ := hfam _ _ _ hadm
  have ha : 0 < c.radius * (c.lengthOffset + cellDepths g κ 0) := mul_pos hr p0
  have hb : 0 < c.radius * (c.lengthOffset + cellDepths g κ 1) := mul_pos hr p1
  have hhol := isHolomorphicWithSignAt_monomialChart _ _ κ ha hb hκ.1 hκ.2.1 0
  have hsm : IsSmoothNear (cellPotential c g) (monomialChart (c.radius * (c.lengthOffset + cellDepths g κ 0)) (c.radius * (c.lengthOffset + cellDepths g κ 1)) κ 0) := by
    rw [monomialChart_zero]; exact isSmoothNear_cellPotential_of_mem_endDomain c g hA hL κ hκ
  have key := (hLj.out.complexSecondDeriv_pullbackPotential (cellPotential c g) _ 1 0 hhol hsm).2.2.2.1
  rw [monomialChart_zero] at key
  apply key.1
  have hfun : volumeFormPullback (cellPotential c g) (monomialChart (c.radius * (c.lengthOffset + cellDepths g κ 0)) (c.radius * (c.lengthOffset + cellDepths g κ 1)) κ) ∘ realFourSpaceToComplexPair =
      fun x => toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1) x + 2 * Real.log (c.radius ^ 2 / 2) := by
    funext x; exact pullbackPotential_cellPotential_monomialChart_eq c g hr κ hκ.1 hκ.2.1 p0 p1 x
  rw [hfun, complexPairToRealFourSpace_zero]
  obtain ⟨hs0, hlow⟩ := hpt 0 (mem_ball_self one_pos)
  have hs0' : IsSmoothNear (fun x => toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1) x + 2 * Real.log (c.radius ^ 2 / 2)) 0 :=
    hs0.mono (fun y hy => ContDiffAt.add (f := toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1)) hy contDiffAt_const)
  apply ((hLj.out.mem_posDefComplexLinearOperators_iff _ 0 hs0').1).1
  intro v hv
  rw [complexSecondDeriv_add_const]
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hC0 : 0 < C := by linarith
  have : 0 < C⁻¹ * ‖v‖ ^ 2 := by positivity
  exact this.trans_le (hlow v)

theorem carriesFrameFunctionAt_monomialChart [Fact ToricPotentialBoundedStrictlyPsh] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds] [Fact LogAbsDetFDerivPullbackProperties]
    [Fact ProfileFunctionProperties] [hCA : Fact CarriesFrameFunctionProperties] (c : ConstantChoice) (g : GluingData) (hA : 1 ≤ c.lengthOffset) (hr : 0 < c.radius) (hr' : c.radius ≤ 1 / 10 ^ 6)
    (hL : 0 < g.depth) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (κ : ComplexTwoSpace) (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0) (p : ComplexTwoSpace)
    (hp : monomialChart a b κ p ∈ g.endDomain) :
    CarriesFrameFunctionAt (potentialFrame (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair)) (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)) (potentialLogVolume (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair))
      (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap (monomialChart a b κ)) 1 (complexPairToRealFourSpace p) :=
  hCA.out.potentialFrame_of_holomorphic_pullback _ _ _ 1 p (isHolomorphicWithSignAt_monomialChart a b κ ha hb h1 h2 p) (isSmoothNear_cellPotential_of_mem_endDomain c g hA hL _ hp) EventuallyEq.rfl
    (complexSecondDeriv_cellPotential_mem_posDef_of_mem_endDomain c g hA hr hr' hL _ hp)

end CellToricPotential
end MonopoleEquations
