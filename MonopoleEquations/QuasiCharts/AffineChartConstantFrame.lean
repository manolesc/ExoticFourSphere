import MonopoleEquations.QuasiCharts.DiagonalAffineChart
open scoped ContDiff Topology Real RealInnerProductSpace Quaternion
open Set Metric Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace DiagonalAffineChart

theorem covariantDeriv_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (x : RealFourSpace) : covariantDeriv e Γ (fun _ => (0 : W)) x = 0 := by
  ext i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem norm_unitSelfDualI : ‖unitSelfDualI‖ = 1 := by
  simp [unitSelfDualI, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem constantFrame_isApproxParallelComplexStructureAt [Fact DiagonalFrameIdentities] {r : ℝ} (hr : 0 < r) (φ : RealFourSpace → RealFourSpace) :
    (constantFrame r).IsApproxParallelComplexStructureAt ((0 : RealFourSpace → ℝ) ∘ φ) 1 0 := by
  have hflat := (Fact.out : DiagonalFrameIdentities).coeff_curvature_eq_zero_of_separated (f := fun i _ => constantFrameScales r i) (U := univ) isOpen_univ
    (fun i x _ => ⟨differentiableAt_const _, constantFrameScales_ne_zero hr i⟩)
  have hsp : ∀ x i, (constantFrame r).selfDualConnectionForm x i = 0 := fun x i => ((hflat x (mem_univ x)).2.1 i).1
  have hsig : ∀ x, (constantFrame r).connectionFormICoeff x = 0 := by
    intro x; ext i; simp only [Frame.connectionFormICoeff, hsp]; rfl
  have hkap : ∀ x, (constantFrame r).connectionFormJKPart x = 0 := by
    intro x; unfold Frame.connectionFormJKPart
    rw [show (fun i => (constantFrame r).selfDualConnectionForm x i - (constantFrame r).connectionFormICoeff x i • imaginaryUnits 0) = fun _ => (0 : ℍ) from
      funext fun i => by simp [hsp, hsig]]
    rfl
  have h0 : ((0 : RealFourSpace → ℝ) ∘ φ) = fun _ => (0 : ℝ) := rfl
  have hth : ∀ x, (constantFrame r).scaledComplexGradient (1 / 4) ((0 : RealFourSpace → ℝ) ∘ φ) x = 0 := by
    intro x; rw [h0]; simp [Frame.scaledComplexGradient, covariantDeriv_zero, complexStructure]
  have hf : (fun y => (constantFrame r).connectionFormICoeff y + (constantFrame r).scaledComplexGradient (1 / 4) ((0 : RealFourSpace → ℝ) ∘ φ) y) = fun _ => (0 : RealFourSpace) := by
    funext y; rw [hsig, hth, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hkap]; simp
  · simp only [Frame.twistSelfDualCurvature]; rw [hf, covariantDeriv_zero]; simp [norm_unitSelfDualI]
  · simp only [Frame.twistAntiSelfDualCurvature]; rw [hf, covariantDeriv_zero]; simp

theorem bounds_comp_affine_of_hasBoundedDerivs {g : ℂ → ℝ} {K r : ℝ} (hg : HasBoundedDerivs K g) (p : ℂ) (L : RealFourSpace →L[ℝ] ℂ) (hL : ‖L‖ ≤ r)
    (hr1 : r ≤ 1) :
    ContDiff ℝ ∞ (fun ξ => g (p + L ξ)) ∧
    (∀ ξ ∈ ball (0 : RealFourSpace) 1, ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun ξ => g (p + L ξ) - g p) ξ‖ ≤ |K|) ∧
    ∀ ξ, ‖fderiv ℝ (fun ξ => g (p + L ξ)) ξ‖ ≤ |K| * r := by
  set H : ℂ → ℝ := fun w => g (p + w) with hHdef
  have hH : ContDiff ℝ ∞ H := hg.1.comp (contDiff_const.add contDiff_id)
  have hHd : ∀ j, 1 ≤ j → j ≤ 12 → ∀ w, ‖iteratedFDeriv ℝ j H w‖ ≤ |K| := by
    intro j h1 h2 w
    rw [hHdef, iteratedFDeriv_comp_add_left]
    exact (hg.2 _ j h1 h2).trans (le_abs_self K)
  have hr0 : 0 ≤ r := (norm_nonneg L).trans hL
  refine ⟨hH.comp L.contDiff, ?_, ?_⟩
  · intro ξ hξ j hj
    have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.1 hξ
    have hLξ : ‖L ξ‖ ≤ 1 := (L.le_opNorm ξ).trans (by nlinarith [norm_nonneg ξ, norm_nonneg L])
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [norm_iteratedFDeriv_zero]
      have hdiff : ∀ z ∈ (univ : Set ℂ), DifferentiableAt ℝ g z :=
        fun z _ => (hg.1.differentiable (by simp)).differentiableAt
      have hbd : ∀ z ∈ (univ : Set ℂ), ‖fderiv ℝ g z‖ ≤ |K| := by
        intro z _
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact (hg.2 z 1 le_rfl (by norm_num)).trans (le_abs_self K)
      have := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (mem_univ p) (mem_univ (p + L ξ))
      simp only [add_sub_cancel_left] at this
      exact this.trans (by nlinarith [abs_nonneg K])
    · set H0 : ℂ → ℝ := fun w => H w - g p with hH0def
      have hH0 : ContDiff ℝ ∞ H0 := hH.sub contDiff_const
      have hfun : (fun ξ => g (p + L ξ) - g p) = H0 ∘ L := rfl
      rw [hfun, L.iteratedFDeriv_comp_right hH0 ξ (by exact_mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hd : iteratedFDeriv ℝ j H0 (L ξ) = iteratedFDeriv ℝ j H (L ξ) := by
        have : H0 = H - fun _ => g p := rfl
        rw [this, iteratedFDeriv_sub_apply (hH.contDiffAt.of_le (by exact_mod_cast le_top))
          contDiffAt_const, iteratedFDeriv_const_of_ne (by omega)]
        simp
      rw [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hp : ‖L‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg L) (hL.trans hr1)
      calc ‖iteratedFDeriv ℝ j H (L ξ)‖ * ‖L‖ ^ j ≤ |K| * 1 :=
            mul_le_mul (hHd j hjpos hj _) hp (by positivity) (abs_nonneg K)
        _ = |K| := mul_one _
  · intro ξ
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have hfun : (fun ξ => g (p + L ξ)) = H ∘ L := rfl
    rw [hfun, L.iteratedFDeriv_comp_right hH ξ (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    exact mul_le_mul (hHd 1 le_rfl (by norm_num) _) hL (norm_nonneg _) (abs_nonneg K)

end DiagonalAffineChart
end TubeModelGeometry
end MonopoleEquations
