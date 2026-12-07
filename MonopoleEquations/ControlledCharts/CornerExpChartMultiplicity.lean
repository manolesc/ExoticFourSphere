import MonopoleEquations.ControlledCharts.DeepCornerPointTubeChartAnalyticity
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma exists_int_eq_mul_pi_I_of_exp_eq_one_or_neg_one (w : ℂ) (h : Complex.exp w = 1 ∨ Complex.exp w = -1) : ∃ m : ℤ, w = m * π * Complex.I := by
  rcases h with h | h
  · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    exact ⟨2 * n, by rw [hn]; push_cast; ring⟩
  · have h1 : Complex.exp (w - π * Complex.I) = 1 := by
      rw [Complex.exp_sub, h, Complex.exp_pi_mul_I]; norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    exact ⟨2 * n + 1, by push_cast; linear_combination hn⟩

lemma exists_int_sub_eq_mul_pi_I_of_mul_exp_eq_sign_mul (a u v s : ℂ) (ha : a ≠ 0) (hs : s = 1 ∨ s = -1) (h : a * Complex.exp u = s * (a * Complex.exp v)) :
    ∃ m : ℤ, u - v = m * π * Complex.I := by
  apply exists_int_eq_mul_pi_I_of_exp_eq_one_or_neg_one
  have h2 : Complex.exp u = s * Complex.exp v := by
    apply mul_left_cancel₀ ha; rw [h]; ring
  rw [Complex.exp_sub, h2, mul_div_assoc, div_self (Complex.exp_ne_zero v), mul_one]
  exact hs

lemma abs_int_le_of_mul_eq_int_mul_pi (m : ℤ) (α a d : ℝ) (hα : 0 < α) (h2 : 2 * α ≤ π * a) (hd : |d| < 2) (h : α * d = m * π) :
    |(m : ℝ)| ≤ a := by
  have hpi := Real.pi_pos
  have e : |(m : ℝ)| * π = α * |d| := by
    rw [← abs_of_pos hpi, ← abs_mul, ← h, abs_mul, abs_of_pos hα]
  have : α * |d| ≤ α * 2 := mul_le_mul_of_nonneg_left hd.le hα.le
  have : |(m : ℝ)| * π ≤ π * a := by linarith
  nlinarith

section
variable {c : ConstantChoice} {D : TubeFace} {j : Fin 3} {z : ComplexTwoSpace}

lemma DeepCornerPoint.one_le_firstExpScale (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) : 1 ≤ firstExpScale c D z := by
  unfold firstExpScale; have := hc.admissibleConstants.one_le_lengthOffset; have := hc.admissibleConstants.one_le_initialDepth; have := hc.terminalDepth_nonneg; linarith [hp.lt_neg_faceMultiplicity_mul_logNorm_fst]
lemma DeepCornerPoint.one_le_secondExpScale (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) : 1 ≤ secondExpScale c D j z := by
  unfold secondExpScale; have := hc.admissibleConstants.one_le_lengthOffset; have := hc.admissibleConstants.one_le_initialDepth; have := hc.terminalDepth_nonneg; linarith [hp.lt_neg_neighborFaceMultiplicity_mul_logNorm_snd]

lemma DeepCornerPoint.exists_multiplicityLe_cornerExpChart_ball [Fact MultiplicityCalculus] [Fact OrthogonalComplexStructureFacts] (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) :
    ∃ n : ℕ, MultiplicityLe (realMapOfComplexPairMap (cornerExpChart c D j z)) (ball 0 1) n ∧ (n : ℝ) ≤ 9 * (firstExpScale c D z * secondExpScale c D j z) := by
  have ha1 := hp.one_le_firstExpScale hc; have ha2 := hp.one_le_secondExpScale hc
  have hr := hc.radius_pos
  have hα : 0 < c.radius * firstExpScale c D z := mul_pos hr (by linarith)
  have hβ : 0 < c.radius * secondExpScale c D j z := mul_pos hr (by linarith)
  have hpi := Real.pi_gt_three
  have hα2 : 2 * (c.radius * firstExpScale c D z) ≤ π * firstExpScale c D z := by
    have := hc.radius_le; nlinarith
  have hβ2 : 2 * (c.radius * secondExpScale c D j z) ≤ π * secondExpScale c D j z := by
    have := hc.radius_le; nlinarith
  suffices key : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ x' ∈ ball (0 : RealFourSpace) 1,
      realMapOfComplexPairMap (cornerExpChart c D j z) x = realMapOfComplexPairMap (cornerExpChart c D j z) x' → ∃ (_ : Unit) (m n : ℤ), |(m : ℝ)| ≤ firstExpScale c D z ∧
        |(n : ℝ)| ≤ secondExpScale c D j z ∧ x' = complexPairToRealFourSpace (realFourSpaceToComplexPair x + ((m : ℂ) * π * Complex.I / (c.radius * firstExpScale c D z : ℝ),
          (n : ℂ) * π * Complex.I / (c.radius * secondExpScale c D j z : ℝ))) by
    obtain ⟨N, hN, hNb⟩ := (Fact.out : MultiplicityCalculus).multiplicityLe_of_integer_translates (κ := Unit) (realMapOfComplexPairMap (cornerExpChart c D j z)) (ball 0 1)
      (firstExpScale c D z) (secondExpScale c D j z)
      (fun _ m n x => complexPairToRealFourSpace (realFourSpaceToComplexPair x + ((m : ℂ) * π * Complex.I / (c.radius * firstExpScale c D z : ℝ),
        (n : ℂ) * π * Complex.I / (c.radius * secondExpScale c D j z : ℝ)))) (by linarith) (by linarith) key
    refine ⟨N, hN, hNb.trans ?_⟩
    simp only [Fintype.card_unit, Nat.cast_one, one_mul]
    nlinarith
  intro x hx x' hx' he
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hx1' : ‖x'‖ < 1 := by simpa using hx'
  have hcor := hp.cornerChart_scaledExpChart_depths hc x hx1
  have hcor' := hp.cornerChart_scaledExpChart_depths hc x' hx1'
  have hdom : ∀ p ∈ c.deepLocus D, p ∈ tubeDomain c.parameters D := fun p hp =>
    ((hc.admissibleConstants.tube_spec D).2.1 p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])).1
  have e1 : cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x')) = cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x)) := by
    have := congrArg realFourSpaceToComplexPair he
    simp only [realMapOfComplexPairMap, Function.comp, realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
    exact this.symm
  have e2 : cornerCoordinates D j (scaledExpChart c D j z (realFourSpaceToComplexPair x')) = cornerCoordinates D j (scaledExpChart c D j z (realFourSpaceToComplexPair x)) :=
    (hc.admissibleConstants.tubeAtlas.tubesAreOpenCharts D).2.2.1 (hdom _ hcor'.1) (hdom _ hcor.1) e1
  have hs := hcor.2.2.2.2.2.2.2.2.2.2 _ e2
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ scaledExpChart c D j z (realFourSpaceToComplexPair x') = (s * (scaledExpChart c D j z (realFourSpaceToComplexPair x)).1,
      s * (scaledExpChart c D j z (realFourSpaceToComplexPair x)).2) := by
    rcases hs with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ext <;> simp⟩
  have f1 := congrArg Prod.fst hs2
  have f2 := congrArg Prod.snd hs2
  simp only [scaledExpChart, diagonalExpChart] at f1 f2
  obtain ⟨m, hm⟩ := exists_int_sub_eq_mul_pi_I_of_mul_exp_eq_sign_mul _ _ _ _ hp.fst_ne_zero hs1 f1
  obtain ⟨n, hn⟩ := exists_int_sub_eq_mul_pi_I_of_mul_exp_eq_sign_mul _ _ _ _ hp.snd_ne_zero hs1 f2
  refine ⟨(), m, n, ?_, ?_, ?_⟩
  · apply abs_int_le_of_mul_eq_int_mul_pi m _ _ (x' 1 - x 1) hα hα2
    · have := (abs_apply_le_norm x 1).trans_lt hx1; have := (abs_apply_le_norm x' 1).trans_lt hx1'
      rw [abs_lt] at *; constructor <;> linarith
    · have := congrArg Complex.im hm
      simp at this
      rw [show (realFourSpaceToComplexPair x').1.im = x' 1 from rfl, show (realFourSpaceToComplexPair x).1.im = x 1 from rfl] at this
      linear_combination this
  · apply abs_int_le_of_mul_eq_int_mul_pi n _ _ (x' 3 - x 3) hβ hβ2
    · have := (abs_apply_le_norm x 3).trans_lt hx1; have := (abs_apply_le_norm x' 3).trans_lt hx1'
      rw [abs_lt] at *; constructor <;> linarith
    · have := congrArg Complex.im hn
      simp at this
      rw [show (realFourSpaceToComplexPair x').2.im = x' 3 from rfl, show (realFourSpaceToComplexPair x).2.im = x 3 from rfl] at this
      linear_combination this
  · have hα' : ((c.radius * firstExpScale c D z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have hβ' : ((c.radius * secondExpScale c D j z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair x']
    congr 1
    ext1
    · simp only [Prod.fst_add]
      field_simp
      push_cast at hm ⊢
      linear_combination hm
    · simp only [Prod.snd_add]
      field_simp
      push_cast at hn ⊢
      linear_combination hn

end

end MonopoleEquations.CornerChartEstimates
