import MonopoleEquations.CollarDepthCharts.SliceInverse
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DepthChartInverse
open MonopoleEquations.BubbleGluing

theorem mul_add_le_and_add_le_sqrt_of_mul_sq_le (A C L : ℝ) (hA : 1 ≤ A) (hC : 1 ≤ C) (hL : 10 ^ 14 * (A + C) ^ 2 ≤ L) :
    10 ^ 14 * (A + C) ≤ L ∧ A + C ≤ √L := by
  have h1 : A + C ≤ (A + C) ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [show A + C = √((A + C) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem pos_and_sqrt_le_mul_of_one_le_mul_sqrt (cW L : ℝ) (hL : 0 < L) (h1 : 1 ≤ cW * √L) : 0 < cW ∧ √L ≤ cW * L := by
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have hcw : 0 < cW := by
    by_contra hh; push_neg at hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hs.le]
  have e : cW * L = cW * √L * √L := by rw [mul_assoc, Real.mul_self_sqrt hL.le]
  exact ⟨hcw, by rw [e]; nlinarith⟩

theorem lengthScale_le_widthScale (c : ConstantChoice) (L cW y b : ℝ) (hML : 0 < lengthScale c L) (hy : 0 ≤ y) : lengthScale c L ≤ widthScale c L cW y b := by
  unfold widthScale
  have : 1 ≤ Real.exp (y * smoothStep (Real.log (cW * L / (c.lengthOffset + b)) / (Real.log L / 2))) :=
    Real.one_le_exp (mul_nonneg hy (Real.smoothTransition.nonneg _))
  nlinarith

theorem widthScale_eq_lengthScale (c : ConstantChoice) (L cW y b : ℝ) (hL : 1 < L) (hpos : 0 < c.lengthOffset + b) (hcw : 0 < cW * L)
    (h : cW * L ≤ c.lengthOffset + b) : widthScale c L cW y b = lengthScale c L := by
  unfold widthScale
  have h0 : smoothStep (Real.log (cW * L / (c.lengthOffset + b)) / (Real.log L / 2)) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg
    · exact Real.log_nonpos (div_nonneg hcw.le hpos.le) ((div_le_one hpos).2 h)
    · have := Real.log_pos hL; positivity
  rw [h0]; simp

theorem geometricDepth_eq_logConformalFactor (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y C : ℝ) (x : RealFourSpace)
    (hA : 1 ≤ c.lengthOffset) (hC : 1 ≤ C) (hL : 10 ^ 14 * (c.lengthOffset + C) ^ 2 ≤ g.depth) (hcW1 : 1 ≤ cW * √g.depth)
    (hcW2 : cW ≤ 1 / 10 ^ 6) (hb0 : 0 ≤ be (secondComplexCoordinate x)) (hDge : -C ≤ heightExcess c g be (secondComplexCoordinate x))
    (hD0 : C ≤ be (secondComplexCoordinate x) → heightExcess c g be (secondComplexCoordinate x) = 0)
    (hyp : logConformalFactor c g x ≤ g.depth / 10 ^ 7 ∨ cW * g.depth ≤ c.lengthOffset + be (secondComplexCoordinate x)) :
    geometricDepth c g be S cW y x = logConformalFactor c g x := by
  obtain ⟨n1, n2⟩ := mul_add_le_and_add_le_sqrt_of_mul_sq_le c.lengthOffset C g.depth hA hC hL
  have hL0 : 0 < g.depth := by nlinarith
  obtain ⟨hcw, hcL⟩ := pos_and_sqrt_le_mul_of_one_le_mul_sqrt cW g.depth hL0 hcW1
  have hML : 0 < lengthScale c g.depth := by unfold lengthScale; linarith
  have hcWL : cW * g.depth ≤ 1 / 10 ^ 6 * g.depth := mul_le_mul_of_nonneg_right hcW2 hL0.le
  rw [geometricDepth_eq]
  set z := secondComplexCoordinate x
  set p := c.lengthOffset + logConformalFactor c g x + be z / 2 with hp
  have hP : firstStepDepth S (heightExcess c g be z) (g.depth / 10 ^ 6) p = p := by
    by_cases hbC : C ≤ be z
    · simp [firstStepDepth, hD0 hbC]
    · push_neg at hbC
      have hlam : logConformalFactor c g x ≤ g.depth / 10 ^ 7 := by
        rcases hyp with h | h
        · exact h
        · exfalso; linarith
      unfold firstStepDepth
      rw [S.nearIsometricStep_eq_zero_of_nonpos _ ?_]
      · ring
      · apply div_nonpos_of_nonpos_of_nonneg
        · rw [hp]; linarith
        · exact mul_nonneg (by norm_num) (by linarith)
  rw [hP]
  unfold secondStepDepth
  have hz : (widthScale c g.depth cW y (be z) - lengthScale c g.depth) * S.symmetricStep (p / lengthScale c g.depth) = 0 := by
    rcases le_or_gt (cW * g.depth) (c.lengthOffset + be z) with h | h
    · rw [widthScale_eq_lengthScale c g.depth cW y (be z) (by nlinarith) (by linarith) (by positivity) h]; simp
    · have hlam : logConformalFactor c g x ≤ g.depth / 10 ^ 7 := by
        rcases hyp with h' | h'
        · exact h'
        · exfalso; linarith
      rw [S.symmetricStep_eq_zero_of_le _ ?_, mul_zero]
      rw [div_le_iff₀ hML, hp]; unfold lengthScale; linarith
  rw [hz, hp]; ring

theorem add_geometricDepth_add_half_eq_widthScale_mul (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y C : ℝ) (x : RealFourSpace)
    (hA : 1 ≤ c.lengthOffset) (hC : 1 ≤ C) (hL : 10 ^ 14 * (c.lengthOffset + C) ^ 2 ≤ g.depth)
    (hDge : -C ≤ heightExcess c g be (secondComplexCoordinate x)) (hDle : heightExcess c g be (secondComplexCoordinate x) ≤ 2 * g.depth + C)
    (hx : |x 0 / lengthScale c g.depth| ≤ 1 / 2 - 1 / 10 ^ 5) :
    c.lengthOffset + geometricDepth c g be S cW y x + be (secondComplexCoordinate x) / 2 = widthScale c g.depth cW y (be (secondComplexCoordinate x)) * (1 / 2 - x 0 / lengthScale c g.depth) := by
  obtain ⟨n1, n2⟩ := mul_add_le_and_add_le_sqrt_of_mul_sq_le c.lengthOffset C g.depth hA hC hL
  have hL0 : 0 < g.depth := by nlinarith
  have hML : 0 < lengthScale c g.depth := by unfold lengthScale; linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hx0 : x 0 ≤ (1 / 2 - 1 / 10 ^ 5) * lengthScale c g.depth := (div_le_iff₀ hML).1 hx2
  rw [geometricDepth_eq]
  set z := secondComplexCoordinate x
  set p := c.lengthOffset + logConformalFactor c g x + be z / 2 with hp
  have hp' : p = c.lengthOffset + g.depth + heightExcess c g be z - x 0 := by rw [hp]; unfold heightExcess logConformalFactor; ring
  have harg : 1 ≤ (p - g.depth / 10 ^ 6) / ((1 + 1 / 10 ^ 6) * (heightExcess c g be z + g.depth / 10 ^ 6)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (by linarith))]
    rw [hp']; unfold lengthScale at hx0; linarith
  have hmid : lengthScale c g.depth * (1 / 2 - x 0 / lengthScale c g.depth) = c.lengthOffset + g.depth - x 0 := by
    field_simp; unfold lengthScale; ring
  have hP : firstStepDepth S (heightExcess c g be z) (g.depth / 10 ^ 6) p = lengthScale c g.depth * (1 / 2 - x 0 / lengthScale c g.depth) := by
    unfold firstStepDepth; rw [S.nearIsometricStep_eq_one_of_one_le _ harg, hmid, hp']; ring
  rw [hP]
  unfold secondStepDepth
  rw [mul_div_cancel_left₀ _ hML.ne', S.symmetricStep_eq_self_of_mem _ (by linarith) (by linarith)]
  ring
