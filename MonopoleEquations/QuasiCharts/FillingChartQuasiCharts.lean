import MonopoleEquations.QuasiCharts.AffineChartConstantFrame
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace DiagonalAffineChart

theorem fillingDeckTransformation_apply_one (k a b : ℤ) (z : RealFourSpace) : fillingDeckTransformation k a b z 1 = z 1 - a * (2 * π * k / 3) := by simp [fillingDeckTransformation]
theorem fillingDeckTransformation_apply_three (k a b : ℤ) (z : RealFourSpace) : fillingDeckTransformation k a b z 3 = z 3 + b * (2 * π) := by simp [fillingDeckTransformation]
theorem affineChartScales_one (r l ε : ℝ) : affineChartScales r l ε 1 = r / l := rfl
theorem affineChartScales_three (r l ε : ℝ) : affineChartScales r l ε 3 = r / ε := rfl

theorem neg_one_lt_and_lt_one_of_mem_ball {ξ : RealFourSpace} (h : ξ ∈ ball (0 : RealFourSpace) 1) (i : Fin 4) : -1 < ξ i ∧ ξ i < 1 := by
  have := PiLp.norm_apply_le ξ i
  rw [Real.norm_eq_abs] at this
  exact abs_lt.1 (this.trans_lt (mem_ball_zero_iff.1 h))

theorem exists_multiplicityLe_fillingChartMap_comp_affineChart (hC : TubeAndFillingCharts) (hM : MultiplicityCalculus) {k : ℤ} (hk : k = 1 ∨ k = -1) {r l ε : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1 / 1000) (hl : 0 < l) (hε : 0 < ε) (y : RealFourSpace) :
    ∃ n : ℕ, MultiplicityLe (fillingChartMap k ∘ affineChart y r l ε) (ball 0 1) n ∧ (n : ℝ) ≤ (1 + l⁻¹) * (1 + ε⁻¹) := by
  have key := hM.multiplicityLe_of_integer_translates (κ := Unit) (fillingChartMap k ∘ affineChart y r l ε) (ball 0 1)
    (3 * r / (π * l)) (r / (π * ε)) (fun _ m n ξ => affineChartInv y r l ε (fillingDeckTransformation k m n (affineChart y r l ε ξ)))
    (by positivity) (by positivity)
  refine Exists.elim (key ?_) (fun N hNN => ?_)
  swap
  · obtain ⟨hN, hNb⟩ := hNN
    refine ⟨N, hN, hNb.trans ?_⟩
    have ha : 2 * (3 * r / (π * l)) ≤ l⁻¹ := by
      rw [show 2 * (3 * r / (π * l)) = (6 * r / π) * l⁻¹ by field_simp; ring]
      refine mul_le_of_le_one_left (inv_nonneg.2 hl.le) ?_
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hb : 2 * (r / (π * ε)) ≤ ε⁻¹ := by
      rw [show 2 * (r / (π * ε)) = (2 * r / π) * ε⁻¹ by field_simp]
      refine mul_le_of_le_one_left (inv_nonneg.2 hε.le) ?_
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    simp only [Fintype.card_unit, Nat.cast_one, one_mul]
    rw [show (1 + l⁻¹) * (1 + ε⁻¹) = (l⁻¹ + 1) * (ε⁻¹ + 1) by ring]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · intro x hx x' hx' he
    obtain ⟨m, n, hmn⟩ := ((hC.2.2.2.2.2 k hk).2.2.2.2.1 _ _).1 he
    refine ⟨(), m, n, ?_, ?_, ?_⟩
    · have h1 : affineChart y r l ε x' 1 = fillingDeckTransformation k m n (affineChart y r l ε x) 1 := by rw [hmn]
      rw [affineChart_apply, fillingDeckTransformation_apply_one, affineChart_apply, affineChartScales_one] at h1
      have hq : |(m : ℝ) * (2 * π / 3)| = |r / l * (x 1 - x' 1)| := by
        rcases hk with rfl | rfl
        · push_cast at h1
          rw [show (m : ℝ) * (2 * π / 3) = r / l * (x 1 - x' 1) by linear_combination h1]
        · push_cast at h1
          rw [show (m : ℝ) * (2 * π / 3) = -(r / l * (x 1 - x' 1)) by linear_combination -h1, abs_neg]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 3),
        abs_of_pos (by positivity : 0 < r / l)] at hq
      have hd : |x 1 - x' 1| ≤ 2 := by
        have := neg_one_lt_and_lt_one_of_mem_ball hx 1; have := neg_one_lt_and_lt_one_of_mem_ball hx' 1
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [le_div_iff₀ (by positivity)]
      calc |(m : ℝ)| * (π * l) = (|(m : ℝ)| * (2 * π / 3)) * (3 * l / 2) := by ring
        _ = (r / l * |x 1 - x' 1|) * (3 * l / 2) := by rw [hq]
        _ ≤ (r / l * 2) * (3 * l / 2) := by gcongr
        _ = 3 * r := by field_simp
    · have h3 : affineChart y r l ε x' 3 = fillingDeckTransformation k m n (affineChart y r l ε x) 3 := by rw [hmn]
      rw [affineChart_apply, fillingDeckTransformation_apply_three, affineChart_apply, affineChartScales_three] at h3
      have hq : |(n : ℝ) * (2 * π)| = |r / ε * (x' 3 - x 3)| := by
        rw [show (n : ℝ) * (2 * π) = r / ε * (x' 3 - x 3) by linear_combination -h3]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_mul,
        abs_of_pos (by positivity : 0 < r / ε)] at hq
      have hd : |x' 3 - x 3| ≤ 2 := by
        have := neg_one_lt_and_lt_one_of_mem_ball hx 3; have := neg_one_lt_and_lt_one_of_mem_ball hx' 3
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [le_div_iff₀ (by positivity)]
      calc |(n : ℝ)| * (π * ε) = (|(n : ℝ)| * (2 * π)) * (ε / 2) := by ring
        _ = (r / ε * |x' 3 - x 3|) * (ε / 2) := by rw [hq]
        _ ≤ (r / ε * 2) * (ε / 2) := by gcongr
        _ = r := by field_simp
    · show x' = affineChartInv y r l ε (fillingDeckTransformation k m n (affineChart y r l ε x))
      rw [← hmn, affineChartInv_affineChart hr hl hε]

end DiagonalAffineChart

open DiagonalAffineChart in
theorem fillingChartQuasiCharts [Fact TubeAndFillingCharts] [Fact IsModelMetric] [Fact MultiplicityCalculus] [Fact OrthogonalComplexStructureFacts] [Fact DiagonalFrameIdentities] :
    FillingChartQuasiCharts := by
  intro K
  have hr := chartRadius_pos K
  have hr1 := chartRadius_le_inv_thousand K
  have hr2 := chartRadius_le_invTubeRadius_sq_div K
  have hr3 := chartRadius_le_inv_mul_abs_add_one K
  set r := chartRadius K
  have hir : 0 < 1 / r := by positivity
  refine ⟨1 / r + |K| + 1, by linarith [abs_nonneg K], ?_⟩
  intro k l ε hk hl hε κ g hg y
  obtain ⟨L, hLpz, hLn, -⟩ := (Fact.out : IsModelMetric).exists_clm_eq_projection
  set L' : RealFourSpace →L[ℝ] ℂ := r • L with hL'def
  have hL' : ‖L'‖ ≤ r := (norm_smul_le r L).trans
    (by rw [Real.norm_eq_abs, abs_of_pos hr]; nlinarith [norm_nonneg L])
  have hpz : ∀ ξ, evenCoordsToComplex (affineChart y r l ε ξ) = evenCoordsToComplex y + L' ξ := by
    intro ξ
    show evenCoordsToComplex (affineChart y r l ε ξ) = evenCoordsToComplex y + r • L ξ
    rw [hLpz]
    apply Complex.ext <;> simp [evenCoordsToComplex, affineChart_apply, affineChartScales]
  refine ⟨affineChart y r l ε, constantFrame r, affineChart_zero y r l ε, (contDiff_affineChart y r l ε).contDiffOn, ?_,
    constantFrame_isSmoothOn hr _ isOpen_ball, ?_, constantFrame_frameBoundedOn hr hr1 (by linarith [abs_nonneg K]) (by linarith [abs_nonneg K]) _,
    ?_, constantFrame_isApproxParallelComplexStructureAt hr _, exists_multiplicityLe_fillingChartMap_comp_affineChart (Fact.out) (Fact.out) hk hr hr1 hl hε y, ?_⟩
  · intro ξ hξ
    show ‖evenCoordsToComplex (affineChart y r l ε ξ) - evenCoordsToComplex y‖ < invTubeRadius ^ 2 / 10
    rw [hpz, add_sub_cancel_left]
    have h0 : (0 : ℝ) < invTubeRadius ^ 2 := by unfold invTubeRadius; norm_num
    calc ‖L' ξ‖ ≤ ‖L'‖ * ‖ξ‖ := L'.le_opNorm ξ
      _ ≤ r * 1 := mul_le_mul hL' (mem_ball_zero_iff.1 hξ).le (norm_nonneg _) hr.le
      _ < invTubeRadius ^ 2 / 10 := by linarith
  · intro x _
    rw [frameChange_affineChart_eq_one hr hl hε]
    exact (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_one False
  · intro x _ j _
    show ‖iteratedFDeriv ℝ j (fun _ => (0 : ℝ)) x‖ ≤ _
    rw [norm_iteratedFDeriv_zero_fun]; positivity
  · intro a
    obtain ⟨h1, h2, h3⟩ := bounds_comp_affine_of_hasBoundedDerivs (hg a) (evenCoordsToComplex y) L' hL' (by linarith)
    have e1 : (fun ξ => g a (evenCoordsToComplex (affineChart y r l ε ξ))) = fun ξ => g a (evenCoordsToComplex y + L' ξ) :=
      funext fun ξ => by rw [hpz]
    have e2 : (fun ξ => g a (evenCoordsToComplex (affineChart y r l ε ξ)) - g a (evenCoordsToComplex y)) = fun ξ => g a (evenCoordsToComplex y + L' ξ) - g a (evenCoordsToComplex y) :=
      funext fun ξ => by rw [hpz]
    refine ⟨?_, ?_, ?_⟩
    · show ContDiffOn ℝ ∞ (fun ξ => g a (evenCoordsToComplex (affineChart y r l ε ξ))) (ball 0 1)
      rw [e1]; exact h1.contDiffOn
    · show IteratedFDerivBoundedOn (fun ξ => g a (evenCoordsToComplex (affineChart y r l ε ξ)) - g a (evenCoordsToComplex y)) (ball 0 1) 12 (1 / r + |K| + 1)
      rw [e2]
      intro ξ hξ j hj
      exact (h2 ξ hξ j hj).trans (by linarith)
    · intro ξ _
      show ‖fderiv ℝ (fun ξ => g a (evenCoordsToComplex (affineChart y r l ε ξ))) ξ‖ ≤ 1 / 1000
      rw [e1]
      refine (h3 ξ).trans ?_
      calc |K| * r ≤ |K| * (1 / (1000 * (|K| + 1))) := mul_le_mul_of_nonneg_left hr3 (abs_nonneg K)
        _ ≤ 1 / 1000 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg K]

instance instFactFillingChartQuasiCharts
    [Fact TubeAndFillingCharts] [Fact IsModelMetric] [Fact MultiplicityCalculus] [Fact OrthogonalComplexStructureFacts] [Fact DiagonalFrameIdentities] : Fact FillingChartQuasiCharts :=
  ⟨fillingChartQuasiCharts⟩

end TubeModelGeometry
end MonopoleEquations
