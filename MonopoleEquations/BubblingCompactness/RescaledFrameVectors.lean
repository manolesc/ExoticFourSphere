import MonopoleEquations.BubblingCompactness.RadialBumpSecondDerivativeIntegral
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

def rescaledFrameVec (e : Frame) (x : RealFourSpace) (Ti L : RealFourSpace →L[ℝ] RealFourSpace) (i : Fin 4) (z : RealFourSpace) : RealFourSpace := Ti (e (x + L z) (stdBasisVec i))

section
variable {e : Frame} {u : RealFourSpace → ℝ} {x : RealFourSpace} {ρ t K : ℝ} {Tq : RealFourSpace ≃L[ℝ] RealFourSpace} {L : RealFourSpace →L[ℝ] RealFourSpace}

theorem hasFDerivAt_const_add_linear (z : RealFourSpace) : HasFDerivAt (fun y => x + L y) L z :=
  L.hasFDerivAt.const_add x

theorem sum_secondDeriv_rescaled_eq_sq_mul_frameSumSecondDeriv (he : e.IsSmoothOn (ball x ρ)) (hu : ContDiffOn ℝ ∞ u (ball x ρ))
    (hL : L = t • (Tq : RealFourSpace →L[ℝ] RealFourSpace))
    (hmap : ∀ z ∈ ball (0 : RealFourSpace) 2, x + L z ∈ ball x ρ) {z : RealFourSpace} (hz : z ∈ ball (0 : RealFourSpace) 2) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun y' => u (x + L y')) y (rescaledFrameVec e x Tq.symm L i y)) z
      (rescaledFrameVec e x Tq.symm L i z) = t ^ 2 * frameSumSecondDeriv e u (x + L z) := by
  have hud : ∀ y ∈ ball x ρ, DifferentiableAt ℝ u y := fun y hy =>
    (hu.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy)
  have hdi : ∀ i, ContDiffOn ℝ ∞ (e.directionalDeriv i u) (ball x ρ) := fun i =>
    (hu.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply
      (he.contDiffOn.clm_apply contDiffOn_const)
  have hTT : ∀ v, (Tq : RealFourSpace →L[ℝ] RealFourSpace) ((Tq.symm : RealFourSpace →L[ℝ] RealFourSpace) v) = v := fun v => by simp
  have hwd : ∀ y ∈ ball (0 : RealFourSpace) 2, fderiv ℝ (fun y' => u (x + L y')) y =
      (fderiv ℝ u (x + L y)).comp L := fun y hy =>
    ((hud _ (hmap y hy)).hasFDerivAt.comp y (hasFDerivAt_const_add_linear (x := x) (L := L) y)).fderiv
  have hfirst : ∀ i, ∀ y ∈ ball (0 : RealFourSpace) 2,
      fderiv ℝ (fun y' => u (x + L y')) y (rescaledFrameVec e x Tq.symm L i y) = t * e.directionalDeriv i u (x + L y) := by
    intro i y hy
    rw [hwd y hy, ContinuousLinearMap.comp_apply, hL]
    simp only [rescaledFrameVec, FunLike.coe_smul, Pi.smul_apply, hTT, map_smul, smul_eq_mul]
    rfl
  unfold frameSumSecondDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : (fun y => fderiv ℝ (fun y' => u (x + L y')) y (rescaledFrameVec e x Tq.symm L i y)) =ᶠ[𝓝 z]
      fun y => t * e.directionalDeriv i u (x + L y) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hfirst i y hy
  have hd : DifferentiableAt ℝ (e.directionalDeriv i u) (x + L z) :=
    ((hdi i).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds (hmap z hz))
  have hF : HasFDerivAt (fun y => t * e.directionalDeriv i u (x + L y))
      (t • (fderiv ℝ (e.directionalDeriv i u) (x + L z)).comp L) z :=
    (hd.hasFDerivAt.comp z (hasFDerivAt_const_add_linear (x := x) (L := L) z)).const_mul t
  rw [hev.fderiv_eq, hF.fderiv, hL]
  simp only [rescaledFrameVec, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, hTT, map_smul,
    smul_eq_mul]
  simp only [Frame.directionalDeriv, Frame.basisVector]
  ring

theorem norm_rescaledFrameVec_sub_stdBasisVec_le (he : e.IsSmoothOn (ball x ρ)) (hK : FrameBoundedOn e (ball x ρ) 2 K) {K₁ : ℝ}
    (hρ : 0 < ρ) (hT : e x = Tq) (hTi : ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁) (hLn : ‖L‖ ≤ t * K₁)
    (hmap : ∀ z ∈ ball (0 : RealFourSpace) 2, x + L z ∈ ball x ρ) (i : Fin 4) {z : RealFourSpace} (hz : z ∈ ball (0 : RealFourSpace) 2) :
    ‖rescaledFrameVec e x Tq.symm L i z - stdBasisVec i‖ ≤ K₁ * (K * (t * K₁ * 2)) := by
  have hx : x ∈ ball x ρ := mem_ball_self hρ
  have hε : (Tq.symm : RealFourSpace →L[ℝ] RealFourSpace) (e x (stdBasisVec i)) = stdBasisVec i := by rw [hT]; simp
  have hdiff : ∀ y ∈ ball x ρ, DifferentiableAt ℝ e y := fun y hy =>
    (he.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy)
  have hmv : ‖e (x + L z) - e x‖ ≤ K * ‖(x + L z) - x‖ :=
    (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun y hy => by rw [← norm_iteratedFDeriv_one]; exact ((hK y hy).2 1 (by norm_num)))
      hx (hmap z hz)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx).1
  have hLz : ‖L z‖ ≤ t * K₁ * 2 := by
    refine (L.le_opNorm z).trans ?_
    have : ‖z‖ ≤ 2 := by simpa using (mem_ball_zero_iff.mp hz).le
    exact mul_le_mul hLn this (norm_nonneg _) ((norm_nonneg _).trans hLn)
  have key : rescaledFrameVec e x Tq.symm L i z - stdBasisVec i = (Tq.symm : RealFourSpace →L[ℝ] RealFourSpace) ((e (x + L z) - e x) (stdBasisVec i)) := by
    simp only [rescaledFrameVec, FunLike.coe_sub, Pi.sub_apply, map_sub, hε]
  rw [key]
  calc ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace) ((e (x + L z) - e x) (stdBasisVec i))‖
      ≤ ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * (‖e (x + L z) - e x‖ * ‖stdBasisVec i‖) :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
    _ ≤ K₁ * (K * (t * K₁ * 2)) := by
        rw [norm_stdBasisVec, mul_one]
        refine mul_le_mul hTi (hmv.trans ?_) (norm_nonneg _) ((norm_nonneg _).trans hTi)
        simp only [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left hLz hK0

theorem norm_iteratedFDeriv_rescaledFrameVec_le (he : e.IsSmoothOn (ball x ρ)) (hK : FrameBoundedOn e (ball x ρ) 2 K) {K₁ : ℝ}
    (hTi : ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁)
    (hmap : ∀ z ∈ ball (0 : RealFourSpace) 2, x + L z ∈ ball x ρ) (i : Fin 4) {z : RealFourSpace} (hz : z ∈ ball (0 : RealFourSpace) 2)
    {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (rescaledFrameVec e x Tq.symm L i) z‖ ≤ K₁ * (K * ‖L‖ ^ j) := by
  obtain ⟨Lin, hLin⟩ : ∃ Lin : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] RealFourSpace,
    Lin = (Tq.symm : RealFourSpace →L[ℝ] RealFourSpace).comp (ContinuousLinearMap.apply ℝ RealFourSpace (stdBasisVec i)) := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace), e' = fun y => e (x + y) := ⟨_, rfl⟩
  have hVs : rescaledFrameVec e x Tq.symm L i = Lin ∘ (e' ∘ L) := by funext y; subst hLin he'; rfl
  have hs' : ContDiffOn ℝ ∞ e' (ball 0 ρ) :=
    he' ▸ he.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => by
      simpa [mem_ball, dist_eq_norm] using hy
  have hO : IsOpen (L ⁻¹' ball (0 : RealFourSpace) ρ) := isOpen_ball.preimage L.continuous
  have hzO : z ∈ L ⁻¹' ball (0 : RealFourSpace) ρ := by
    have := hmap z hz; simpa [mem_ball, dist_eq_norm] using this
  have hcomp : ContDiffOn ℝ ∞ (e' ∘ L) (L ⁻¹' ball (0 : RealFourSpace) ρ) :=
    hs'.comp L.contDiff.contDiffOn fun y hy => hy
  have hLn1 : ‖Lin‖ ≤ K₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hTi) fun A => ?_
    calc ‖Lin A‖ = ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace) (A (stdBasisVec i))‖ := by rw [hLin]; rfl
      _ ≤ ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * (‖A‖ * ‖stdBasisVec i‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ K₁ * ‖A‖ := by rw [norm_stdBasisVec, mul_one]; exact mul_le_mul_of_nonneg_right hTi (norm_nonneg _)
  have h1 : iteratedFDeriv ℝ j (Lin ∘ (e' ∘ L)) z =
      Lin.compContinuousMultilinearMap (iteratedFDeriv ℝ j (e' ∘ L) z) :=
    Lin.iteratedFDeriv_comp_left (hcomp.contDiffAt (hO.mem_nhds hzO)) (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ j (e' ∘ L) z =
      (iteratedFDeriv ℝ j e (x + L z)).compContinuousLinearMap fun _ => L := by
    rw [← iteratedFDerivWithin_of_isOpen j hO hzO,
      L.iteratedFDerivWithin_comp_right hs' isOpen_ball.uniqueDiffOn hO.uniqueDiffOn hzO
        (by exact_mod_cast le_top),
      iteratedFDerivWithin_of_isOpen j isOpen_ball (show L z ∈ ball (0 : RealFourSpace) ρ from hzO), he',
      iteratedFDeriv_comp_add_left']
  have hx' : x + L z ∈ ball x ρ := hmap z hz
  rw [hVs, h1, h2]
  calc _ ≤ ‖Lin‖ * ‖(iteratedFDeriv ℝ j e (x + L z)).compContinuousLinearMap fun _ => L‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ K₁ * (K * ‖L‖ ^ j) := by
        refine mul_le_mul hLn1 ?_ (norm_nonneg _) ((norm_nonneg _).trans hTi)
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right ((hK _ hx').2 j hj) (by positivity)

end
end MonopoleEquations.EllipsoidMeanDerivative
