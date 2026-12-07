import MonopoleEquations.QuasiCharts.QuasiChartLocalIsometry
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace QuasiChartConstruction
open TubeModelGeometry

theorem hasBoundedDerivs_comp_quasiChartPlaneCoord (K : ℝ) {g : ℂ → ℝ} (hg : HasBoundedDerivs K g) (z₀ : ℂ) :
    ContDiff ℝ ∞ (fun ξ => g (quasiChartPlaneCoord K z₀ ξ)) ∧
    IteratedFDerivBoundedOn (fun ξ => g (quasiChartPlaneCoord K z₀ ξ) - g z₀) (ball 0 1) 12 (|K| + 1) ∧
    ∀ ξ, ‖fderiv ℝ (fun ξ => g (quasiChartPlaneCoord K z₀ ξ)) ξ‖ ≤ 1 / 1000 := by
  set L : RealFourSpace →L[ℝ] ℂ := quasiChartRadius K • evenCoordsToComplexCLM with hLdef
  have hr0 := quasiChartRadius_pos K
  have hL : ‖L‖ ≤ quasiChartRadius K := by
    rw [hLdef, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [norm_evenCoordsToComplexCLM_le_one, norm_nonneg evenCoordsToComplexCLM]
  have hL1 : ‖L‖ ≤ 1 := hL.trans (quasiChartRadius_le_one K)
  have hzq : ContDiff ℝ ∞ (quasiChartPlaneCoord K z₀) := contDiff_const.add L.contDiff
  have hG : ContDiff ℝ ∞ (fun ξ => g (quasiChartPlaneCoord K z₀ ξ)) := hg.1.comp hzq
  have hfd : ∀ w, ‖fderiv ℝ g w‖ ≤ |K| := fun w => by
    have := hg.2 w 1 le_rfl (by norm_num)
    rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_abs_self K)
  have hgd : Differentiable ℝ g := hg.1.differentiable (by simp)
  refine ⟨hG, ?_, ?_⟩
  · intro ξ hξ j hj
    have hξ' := mem_ball_zero_iff.1 hξ
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (s := univ) (C := |K|)
        (fun w _ => hgd w) (fun w _ => hfd w) convex_univ (mem_univ z₀) (mem_univ (quasiChartPlaneCoord K z₀ ξ))
      have h2 := norm_quasiChartPlaneCoord_sub_le K z₀ ξ
      have h3 := abs_mul_quasiChartRadius_lt K
      have h4 : |K| * ‖quasiChartPlaneCoord K z₀ ξ - z₀‖ ≤ |K| * quasiChartRadius K := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
        nlinarith [norm_nonneg ξ]
      linarith [abs_nonneg K]
    · have h1 : iteratedFDeriv ℝ j (fun ξ => g (quasiChartPlaneCoord K z₀ ξ) - g z₀) ξ =
          iteratedFDeriv ℝ j (fun ξ => g (quasiChartPlaneCoord K z₀ ξ)) ξ := by
        show iteratedFDeriv ℝ j ((fun ξ => g (quasiChartPlaneCoord K z₀ ξ)) - fun _ => g z₀) ξ = _
        rw [iteratedFDeriv_sub_apply (hG.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const,
          iteratedFDeriv_const_of_ne hj0.ne']
        simp
      have h2 : (fun ξ => g (quasiChartPlaneCoord K z₀ ξ)) = (fun u => g (z₀ + u)) ∘ L := rfl
      have hgs : ContDiff ℝ ∞ (fun u => g (z₀ + u)) := hg.1.comp (contDiff_const.add contDiff_id)
      rw [h1, h2, L.iteratedFDeriv_comp_right hgs ξ (i := j) (by exact_mod_cast le_top),
        iteratedFDeriv_comp_add_left]
      have h3 := hg.2 (z₀ + L ξ) j hj0 hj
      have h4 : ∏ _i : Fin j, ‖L‖ ≤ 1 := by
        rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL1
      calc _ ≤ ‖iteratedFDeriv ℝ j g (z₀ + L ξ)‖ * ∏ _i : Fin j, ‖L‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ |K| * 1 := mul_le_mul (h3.trans (le_abs_self K)) h4
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (abs_nonneg K)
        _ ≤ |K| + 1 := by linarith
  · intro ξ
    have h1 : HasFDerivAt (fun ξ => g (quasiChartPlaneCoord K z₀ ξ)) (fderiv ℝ g (quasiChartPlaneCoord K z₀ ξ) ∘L L) ξ :=
      (hgd _).hasFDerivAt.comp ξ (hasFDerivAt_quasiChartPlaneCoord K z₀ ξ)
    rw [h1.fderiv]
    calc _ ≤ ‖fderiv ℝ g (quasiChartPlaneCoord K z₀ ξ)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ |K| * quasiChartRadius K := mul_le_mul (hfd _) hL (norm_nonneg _) (abs_nonneg K)
      _ ≤ 1 / 1000 := (abs_mul_quasiChartRadius_lt K).le

theorem evenCoordsToComplex_angleShift (a b : ℝ) (y : RealFourSpace) : evenCoordsToComplex (angleShift a b y) = evenCoordsToComplex y := by apply Complex.ext <;> simp [angleShift, evenCoordsToComplex]
theorem evenCoordsToComplex_negPlaneInvolution (y : RealFourSpace) : evenCoordsToComplex (negPlaneInvolution y) = -evenCoordsToComplex y := by apply Complex.ext <;> simp [negPlaneInvolution, evenCoordsToComplex]

def chartLatticeTranslation (K l ε : ℝ) (x : RealFourSpace) (m n : ℤ) (ξ : RealFourSpace) : RealFourSpace :=
  ξ + WithLp.toLp 2 ![0, m * (2 * π) * (l * Real.cosh (x 0)) / quasiChartRadius K, 0,
    n * (2 * π) * (ε * Real.cosh (x 2)) / quasiChartRadius K]

theorem eq_of_mul_eq_add_int_mul_two_pi (r A s s' : ℝ) (m : ℤ) (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 < A) (hs : |s| < 1)
    (hs' : |s'| < 1) (h : r / A * s' = r / A * s + m * (2 * π)) :
    |(m : ℝ)| ≤ A⁻¹ / 2 ∧ s' = s + m * (2 * π) * A / r := by
  constructor
  · have h1 : (m : ℝ) * (2 * π) = r / A * (s' - s) := by linarith
    have h2 : |(m : ℝ)| * (2 * π) = r / A * |s' - s| := by
      rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul, h1, abs_mul, abs_of_pos (by positivity : 0 < r / A)]
    have h3 : |s' - s| ≤ 2 := by
      have := abs_sub s' s; linarith
    have h4 : r / A ≤ A⁻¹ := by
      rw [div_eq_mul_inv]; nlinarith [inv_pos.2 hA]
    have h5 : r / A * |s' - s| ≤ A⁻¹ * 2 :=
      mul_le_mul h4 h3 (abs_nonneg _) (inv_pos.2 hA).le
    have h6 := Real.pi_gt_three
    nlinarith [abs_nonneg (m : ℝ)]
  · field_simp at h ⊢; linarith

theorem exists_multiplicityLe_branchedCoverMap_comp_quasiChart (hCh : TubeAndFillingCharts) (hMu : MultiplicityCalculus) (K : ℝ) (k : ℤ) (l ε : ℝ) {x : RealFourSpace} (hl : 0 < l)
    (hε : 0 < ε) (hx : invTubeRadius / 4 ≤ ‖evenCoordsToComplex x‖) :
    ∃ n : ℕ, MultiplicityLe (branchedCoverMap ∘ quasiChart K k l ε x) (ball 0 1) n ∧
      (n : ℝ) ≤ (1 + (l * Real.cosh (x 0))⁻¹) * (1 + (ε * Real.cosh (x 2))⁻¹) := by
  obtain ⟨-, -, -, c4, c5, -⟩ := hCh
  have hA : 0 < l * Real.cosh (x 0) := mul_pos hl (Real.cosh_pos _)
  have hB : 0 < ε * Real.cosh (x 2) := mul_pos hε (Real.cosh_pos _)
  have hr0 := quasiChartRadius_pos K
  have hr1 := quasiChartRadius_le_one K
  have H : ∀ ξ ∈ ball (0 : RealFourSpace) 1, ∀ ξ' ∈ ball (0 : RealFourSpace) 1,
      (branchedCoverMap ∘ quasiChart K k l ε x) ξ = (branchedCoverMap ∘ quasiChart K k l ε x) ξ' → ∃ _u : Unit, ∃ m n : ℤ,
      |(m : ℝ)| ≤ (l * Real.cosh (x 0))⁻¹ / 2 ∧ |(n : ℝ)| ≤ (ε * Real.cosh (x 2))⁻¹ / 2 ∧
      ξ' = chartLatticeTranslation K l ε x m n ξ := by
    intro ξ hξ ξ' hξ' h
    have hξn := mem_ball_zero_iff.1 hξ
    have hξn' := mem_ball_zero_iff.1 hξ'
    rcases (c5 _ _).1 h with h1 | h1
    · obtain ⟨a, b, hab⟩ := (c4 _ _).1 h1.symm
      have hp : quasiChartPlaneCoord K (evenCoordsToComplex x) ξ' = quasiChartPlaneCoord K (evenCoordsToComplex x) ξ := by
        have := congrArg evenCoordsToComplex hab; rwa [evenCoordsToComplex_angleShift, evenCoordsToComplex_quasiChart, evenCoordsToComplex_quasiChart] at this
      have e0 : ξ' 0 = ξ 0 := by
        have := congrArg (fun y : RealFourSpace => y 0) hab
        simp only [quasiChart_apply_zero, angleShift] at this
        simp at this
        rcases this with h | h
        · exact h
        · exact absurd h hr0.ne'
      have e2 : ξ' 2 = ξ 2 := by
        have := congrArg (fun y : RealFourSpace => y 2) hab
        simp only [quasiChart_apply_two, angleShift] at this
        simp at this
        rcases this with h | h
        · exact h
        · exact absurd h hr0.ne'
      have hAf : relativeArgSubCutoff (evenCoordsToComplex x) (x + quasiChartLinearPart K l ε x ξ') = relativeArgSubCutoff (evenCoordsToComplex x) (x + quasiChartLinearPart K l ε x ξ) := by
        unfold relativeArgSubCutoff; rw [evenCoordsToComplex_add_quasiChartLinearPart, evenCoordsToComplex_add_quasiChartLinearPart, hp]
      have e1 : quasiChartRadius K / (l * Real.cosh (x 0)) * ξ' 1 = quasiChartRadius K / (l * Real.cosh (x 0)) * ξ 1 + a * (2 * π) := by
        have := congrArg (fun y : RealFourSpace => y 1) hab
        simp only [angleShift] at this
        simp [quasiChart_apply_one, hAf] at this
        linarith
      have e3 : quasiChartRadius K / (ε * Real.cosh (x 2)) * ξ' 3 = quasiChartRadius K / (ε * Real.cosh (x 2)) * ξ 3 + b * (2 * π) := by
        have := congrArg (fun y : RealFourSpace => y 3) hab
        simp only [angleShift] at this
        simp [quasiChart_apply_three] at this
        linarith
      obtain ⟨s1, s2⟩ := eq_of_mul_eq_add_int_mul_two_pi _ _ _ _ a hr0 hr1 hA ((abs_apply_le_norm ξ 1).trans_lt hξn)
        ((abs_apply_le_norm ξ' 1).trans_lt hξn') e1
      obtain ⟨s3, s4⟩ := eq_of_mul_eq_add_int_mul_two_pi _ _ _ _ b hr0 hr1 hB ((abs_apply_le_norm ξ 3).trans_lt hξn)
        ((abs_apply_le_norm ξ' 3).trans_lt hξn') e3
      refine ⟨(), a, b, s1, s3, ?_⟩
      ext i; fin_cases i
      · simpa [chartLatticeTranslation] using e0
      · simpa [chartLatticeTranslation] using s2
      · simpa [chartLatticeTranslation] using e2
      · simpa [chartLatticeTranslation] using s4
    · exfalso
      obtain ⟨a, b, hab⟩ := (c4 _ _).1 h1.symm
      have hp : quasiChartPlaneCoord K (evenCoordsToComplex x) ξ' = -quasiChartPlaneCoord K (evenCoordsToComplex x) ξ := by
        have := congrArg evenCoordsToComplex hab; rwa [evenCoordsToComplex_angleShift, evenCoordsToComplex_negPlaneInvolution, evenCoordsToComplex_quasiChart, evenCoordsToComplex_quasiChart] at this
      have g1 := norm_quasiChartPlaneCoord_sub_le K (evenCoordsToComplex x) ξ
      have g2 := norm_quasiChartPlaneCoord_sub_le K (evenCoordsToComplex x) ξ'
      have g3 : (2 : ℂ) * evenCoordsToComplex x = -((quasiChartPlaneCoord K (evenCoordsToComplex x) ξ - evenCoordsToComplex x) + (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ' - evenCoordsToComplex x)) := by rw [hp]; ring
      have htri : 2 * ‖evenCoordsToComplex x‖ ≤ ‖quasiChartPlaneCoord K (evenCoordsToComplex x) ξ - evenCoordsToComplex x‖ + ‖quasiChartPlaneCoord K (evenCoordsToComplex x) ξ' - evenCoordsToComplex x‖ := by
        have := congrArg norm g3
        rw [norm_mul, norm_neg] at this
        simp only [Complex.norm_ofNat] at this
        rw [this]; exact norm_add_le _ _
      have hr := quasiChartRadius_le_invTubeRadius_div K
      have : quasiChartRadius K * ‖ξ‖ ≤ quasiChartRadius K := by nlinarith [norm_nonneg ξ]
      have : quasiChartRadius K * ‖ξ'‖ ≤ quasiChartRadius K := by nlinarith [norm_nonneg ξ']
      unfold invTubeRadius at *; linarith
  obtain ⟨N, hN, hNle⟩ := hMu.multiplicityLe_of_integer_translates (κ := Unit) (branchedCoverMap ∘ quasiChart K k l ε x) (ball 0 1) ((l * Real.cosh (x 0))⁻¹ / 2)
    ((ε * Real.cosh (x 2))⁻¹ / 2) (fun _ m n => chartLatticeTranslation K l ε x m n) (by positivity) (by positivity) H
  refine ⟨N, hN, hNle.trans_eq ?_⟩
  simp; ring

end QuasiChartConstruction
end MonopoleEquations
