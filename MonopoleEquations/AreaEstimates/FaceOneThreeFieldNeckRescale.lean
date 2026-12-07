import MonopoleEquations.AreaEstimates.FaceOneThreeFieldLocalCoordinates
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceOneThreeField
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

theorem depth_baseModulus_bounds {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) :
    10 < g.depth ∧ 10 < P.baseModulus ∧ P.baseModulus ≤ g.depth ∧ 2000 ≤ P.baseModulus ∧ 1 ≤ P.constants.initialDepth := by
  obtain ⟨-, -, -, -, h1, h2⟩ := par.scaleParameter_spec
  have o := hT.standardHypotheses.isAdmissible
  refine ⟨by linarith, h1, h2, ?_, by linarith [o.twenty_le_initialDepth]⟩
  nlinarith [o.hundred_mul_terminalDepth_add_lengthOffset_le, o.twenty_le_initialDepth, o.initialDepth_add_two_le_terminalDepth, o.one_le_lengthOffset]

theorem thousand_le_exp_half (l : ℝ) (hl : 2000 ≤ l) : 1000 ≤ Real.exp (l / 2) := by
  linarith [Real.add_one_le_exp (l / 2)]

theorem norm_radialNeckRescale (G Gi : ℝ → ℝ) (l l' : ℝ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖radialNeckMap G Gi l l' ζ‖ = Real.exp (-lineNeckRescale G Gi (2 * l) (2 * l') (-logNorm ζ)) := by
  unfold radialNeckMap
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have : ‖ζ‖ = Real.exp (logNorm ζ) := by unfold logNorm; rw [Real.exp_log (norm_pos_iff.2 hζ)]
  rw [this, ← Real.exp_add]; ring_nf

theorem lineNeckRescale_strictMono (nk : NeckRescalingFamilyProperties) (P : LengthIndependentData) (hG : IsNeckCoordinate P.profile P.profileInv) (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A') :
    StrictMono (lineNeckRescale P.profile P.profileInv A A') :=
  strictMono_of_deriv_pos fun x => ((nk P.profile P.profileInv hG).2.2.2.2 A A' hA hA').2.1 x |>.2.2.1

theorem lineNeckRescale_eq_self_of_le (nk : NeckRescalingFamilyProperties) (P : LengthIndependentData) (hG : IsNeckCoordinate P.profile P.profileInv) (A A' x : ℝ) (hA : 0 < A) (hA' : 0 < A')
    (hx : x ≤ min A A' / 4) : lineNeckRescale P.profile P.profileInv A A' x = x :=
  (((nk P.profile P.profileInv hG).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.2.1 hx

theorem lineNeckRescale_eq_sub_add_of_le (nk : NeckRescalingFamilyProperties) (P : LengthIndependentData) (hG : IsNeckCoordinate P.profile P.profileInv) (A A' x : ℝ) (hA : 0 < A) (hA' : 0 < A')
    (hx : A - min A A' / 4 ≤ x) : lineNeckRescale P.profile P.profileInv A A' x = x - A + A' :=
  (((nk P.profile P.profileInv hG).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.2.2.1 hx

theorem modulusChange_eq_twoArtanhHalf_of_norm_lt_one {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) (y : ℂ) (hy : ‖y‖ < 1) :
    ‖P.modulusChange g.depth P.baseModulus y‖ < 1 ∧ P.modulusChange g.depth P.baseModulus y = twoArtanhHalf (radialNeckMap P.profile P.profileInv g.depth P.baseModulus (localCoordAtOne (exp y))) ∧
      localCoordAtOne (exp (P.modulusChange g.depth P.baseModulus y)) = radialNeckMap P.profile P.profileInv g.depth P.baseModulus (localCoordAtOne (exp y)) := by
  obtain ⟨h1, h2, -, -, -⟩ := depth_baseModulus_bounds hT par
  have := hT.standardHypotheses.modulusChangeSpec.map_near_latticePoint g.depth P.baseModulus h1 h2 y 0 0
  simp only [latticePoint_zero_zero, sub_zero, zero_add] at this
  exact ⟨this.1.1 hy, (this.2 hy).1, (this.2 hy).2⟩

end MonopoleEquations.FaceOneThreeField
