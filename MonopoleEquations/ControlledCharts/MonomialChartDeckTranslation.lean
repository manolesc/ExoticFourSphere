import MonopoleEquations.ControlledCharts.MonomialChart
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations
namespace CellToricPotential
open BubbleGluing

theorem abs_apply_lt_one_of_mem_ball (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 1) (i : Fin 4) : |x i| < 1 := by
  have h := PiLp.norm_apply_le x i
  rw [mem_ball_zero_iff] at hx
  rw [← Real.norm_eq_abs]; exact h.trans_lt hx

def deckTranslation (a b : ℝ) (m n : ℤ) : ComplexTwoSpace := ((m : ℂ) * (2 * π * I) / (a : ℂ), ((2 * n - m : ℤ) : ℂ) * (2 * π * I) / (b : ℂ))

theorem exists_deckTranslation_of_monomialChart_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (κ : ComplexTwoSpace) (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0) (ζ ζ' : ComplexTwoSpace)
    (h : monomialChart a b κ ζ = monomialChart a b κ ζ') : ∃ m n : ℤ, ζ' = ζ - deckTranslation a b m n ∧
      (a : ℝ) * (ζ.1.im - ζ'.1.im) = m * (2 * π) ∧
      a / 2 * (ζ.1.im - ζ'.1.im) + b / 2 * (ζ.2.im - ζ'.2.im) = n * (2 * π) := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [monomialChart] at e1 e2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h1 e1)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h2 e2)
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast at hn hm
  refine ⟨m, n, ?_, ?_, ?_⟩
  · apply Prod.ext
    · apply mul_left_cancel₀ ha'
      simp only [deckTranslation, Prod.fst_sub]
      rw [mul_sub, mul_div_cancel₀ _ ha']
      linear_combination -hm
    · apply mul_left_cancel₀ hb'
      simp only [deckTranslation, Prod.snd_sub]
      rw [mul_sub, mul_div_cancel₀ _ hb']
      push_cast
      linear_combination (-2 : ℂ) * hn + hm
  · have := congrArg Complex.im hm
    simp at this
    linarith
  · have := congrArg Complex.im hn
    simp at this
    linarith

theorem exists_multiplicityLe_monomialChart [hM : Fact MultiplicityCalculus] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (κ : ComplexTwoSpace) (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0) :
    ∃ N : ℕ, MultiplicityLe (realMapOfComplexPairMap (monomialChart a b κ)) (ball 0 1) N ∧
      (N : ℝ) ≤ (2 * (a / π) + 1) * (2 * ((a + b) / (2 * π)) + 1) := by
  obtain ⟨N, hN, hNb⟩ := hM.out.multiplicityLe_of_integer_translates (κ := Unit) (realMapOfComplexPairMap (monomialChart a b κ)) (ball 0 1) (a / π) ((a + b) / (2 * π))
    (fun _ m n x => complexPairToRealFourSpace (realFourSpaceToComplexPair x - deckTranslation a b m n)) (by positivity) (by positivity) (by
      intro x hx x' hx' hxx'
      have hP : monomialChart a b κ (realFourSpaceToComplexPair x) = monomialChart a b κ (realFourSpaceToComplexPair x') := by
        have := congrArg realFourSpaceToComplexPair hxx'
        simpa only [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace] using this
      obtain ⟨m, n, hζ, hm, hn⟩ := exists_deckTranslation_of_monomialChart_eq a b ha hb κ h1 h2 _ _ hP
      have d1 : |(realFourSpaceToComplexPair x).1.im - (realFourSpaceToComplexPair x').1.im| ≤ 2 := by
        have u := abs_apply_lt_one_of_mem_ball x hx 1
        have v := abs_apply_lt_one_of_mem_ball x' hx' 1
        simp only [realFourSpaceToComplexPair]
        linarith [abs_sub (x 1) (x' 1)]
      have d2 : |(realFourSpaceToComplexPair x).2.im - (realFourSpaceToComplexPair x').2.im| ≤ 2 := by
        have u := abs_apply_lt_one_of_mem_ball x hx 3
        have v := abs_apply_lt_one_of_mem_ball x' hx' 3
        simp only [realFourSpaceToComplexPair]
        linarith [abs_sub (x 3) (x' 3)]
      refine ⟨(), m, n, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ Real.pi_pos]
        have e : |(m : ℝ) * (2 * π)| = |a * ((realFourSpaceToComplexPair x).1.im - (realFourSpaceToComplexPair x').1.im)| := by rw [hm]
        rw [abs_mul (m : ℝ) (2 * π), abs_mul a, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos ha] at e
        nlinarith
      · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
        have e : |(n : ℝ) * (2 * π)| = |a / 2 * ((realFourSpaceToComplexPair x).1.im - (realFourSpaceToComplexPair x').1.im) +
            b / 2 * ((realFourSpaceToComplexPair x).2.im - (realFourSpaceToComplexPair x').2.im)| := by rw [hn]
        rw [abs_mul (n : ℝ) (2 * π), abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at e
        have t1 := abs_add_le (a / 2 * ((realFourSpaceToComplexPair x).1.im - (realFourSpaceToComplexPair x').1.im)) (b / 2 * ((realFourSpaceToComplexPair x).2.im - (realFourSpaceToComplexPair x').2.im))
        rw [abs_mul (a / 2), abs_mul (b / 2), abs_of_pos (by positivity : (0 : ℝ) < a / 2),
          abs_of_pos (by positivity : (0 : ℝ) < b / 2)] at t1
        nlinarith
      · show x' = complexPairToRealFourSpace (realFourSpaceToComplexPair x - deckTranslation a b m n)
        rw [← hζ, complexPairToRealFourSpace_realFourSpaceToComplexPair])
  refine ⟨N, hN, ?_⟩
  simpa using hNb

end CellToricPotential
end MonopoleEquations
