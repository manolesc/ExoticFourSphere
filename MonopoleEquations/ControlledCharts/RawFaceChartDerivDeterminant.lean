import MonopoleEquations.ControlledCharts.LogSumSqExtensionSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DivisorExtensionMap
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma det_eq_one_of_shear (L : ComplexTwoSpace →L[ℝ] ComplexTwoSpace) (h1 : ∀ v, (L v).1 = v.1) (h2 : ∀ y : ℂ, L (0, y) = (0, y)) :
    L.det = 1 := by
  classical
  let B := Complex.basisOneI
  let b := B.prod B
  have hinr : ∀ j, b (Sum.inr j) = (0, B j) := fun j =>
    Prod.ext (Module.Basis.prod_apply_inr_fst B B j) (Module.Basis.prod_apply_inr_snd B B j)
  have hinl1 : ∀ j, (b (Sum.inl j)).1 = B j := fun j => Module.Basis.prod_apply_inl_fst B B j
  show LinearMap.det (L : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace) = 1
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (L : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace) = Matrix.fromBlocks 1 0
      (Matrix.of fun i j => LinearMap.toMatrix b b (L : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace) (Sum.inr i) (Sum.inl j)) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, Module.Basis.prod_repr_inl]
      simp only [ContinuousLinearMap.coe_coe, h1, hinl1, Module.Basis.repr_self, Matrix.one_apply,
        Finsupp.single_apply]
      split_ifs <;> simp_all
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Module.Basis.prod_repr_inl]
      simp [hinr, h2]
    · rw [Matrix.fromBlocks_apply₂₁]; rfl
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, Module.Basis.prod_repr_inr]
      simp only [ContinuousLinearMap.coe_coe, hinr, h2, Module.Basis.repr_self, Matrix.one_apply,
        Finsupp.single_apply]
      split_ifs <;> simp_all
  rw [hM, Matrix.det_fromBlocks_zero₁₂]; simp

lemma logAbsDetFDeriv_shear_eq_zero {M W : ComplexTwoSpace → ℂ} {w : ℂ} (hM : DifferentiableAt ℝ M ((0 : ℂ), w))
    (hW : DifferentiableAt ℝ W ((0 : ℂ), w)) (hM1 : M ((0 : ℂ), w) = 1)
    (hWl : ∀ᶠ b in 𝓝 w, W ((0 : ℂ), b) = b) : logAbsDetFDeriv (fun p => (p.1 * M p, W p)) ((0 : ℂ), w) = 0 := by
  have hF : HasFDerivAt (fun p : ComplexTwoSpace => (p.1 * M p, W p))
      (((((0 : ℂ), w) : ComplexTwoSpace).1 • fderiv ℝ M ((0 : ℂ), w) + M ((0 : ℂ), w) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (fderiv ℝ W ((0 : ℂ), w))) ((0 : ℂ), w) :=
    (hasFDerivAt_fst.mul hM.hasFDerivAt).prodMk hW.hasFDerivAt
  have hl : HasFDerivAt (fun b : ℂ => ((0 : ℂ), b)) (ContinuousLinearMap.inr ℝ ℂ ℂ) w :=
    hasFDerivAt_prodMk_right (0 : ℂ) w
  have hl2 : HasFDerivAt (fun b : ℂ => W ((0 : ℂ), b)) ((fderiv ℝ W ((0 : ℂ), w)).comp
      (ContinuousLinearMap.inr ℝ ℂ ℂ)) w := hW.hasFDerivAt.comp w hl
  have hl3 : HasFDerivAt (fun b : ℂ => W ((0 : ℂ), b)) (ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).congr_of_eventuallyEq hWl
  have hu := hl2.unique hl3
  have hy : ∀ y : ℂ, fderiv ℝ W ((0 : ℂ), w) ((0 : ℂ), y) = y := fun y => by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L y) hu; simpa using this
  unfold logAbsDetFDeriv
  rw [hF.fderiv, det_eq_one_of_shear]
  · simp
  · intro v; simp [hM1]
  · intro y; simp [hM1, hy]

lemma isSmoothNear_logNorm {z : ℂ} (hz : z ≠ 0) : IsSmoothNear logNorm z := by
  filter_upwards [eventually_ne_nhds hz] with y hy
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hy)).comp y (contDiffAt_norm ℝ hy)

lemma complexDerivDet_rawFaceChart (D : TubeFace) {q : ComplexTwoSpace} (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) : complexDerivDet (rawFaceChart D) q = tubeChartDerivDet D q := by
  obtain ⟨h0, -, -, hH⟩ := hg
  rcases isVertical_eq_true_or_eq_false D with hD | hD
  · have e : rawFaceChart D = fun q : ComplexTwoSpace => (q.1, (q.2 - 1) / (q.1 * q.2)) := funext (rawFaceChart_of_isVertical D hD)
    have d2 : DifferentiableAt ℂ (fun q : ComplexTwoSpace => (q.2 - 1) / (q.1 * q.2)) q :=
      by
        have hne : q.1 * q.2 ≠ 0 := mul_ne_zero ha h0
        fun_prop (disch := exact hne)
    have hΦ : fderiv ℂ (rawFaceChart D) q = (fderiv ℂ (fun q : ComplexTwoSpace => q.1) q).prod (fderiv ℂ (fun q : ComplexTwoSpace => (q.2 - 1) / (q.1 * q.2)) q) := by
      rw [e]; exact (differentiableAt_fst.hasFDerivAt.prodMk d2.hasFDerivAt).fderiv
    have hb : HasDerivAt (fun b => (b - 1) / (q.1 * b)) ((1 * (q.1 * q.2) - (q.2 - 1) * (q.1 * 1)) / (q.1 * q.2) ^ 2) q.2 :=
      ((hasDerivAt_id _).sub_const 1).div ((hasDerivAt_id _).const_mul q.1) (mul_ne_zero ha h0)
    have l2 := fderiv_apply_zero_pair_eq_mul_of_hasDerivAt_snd d2 hb 1
    unfold complexDerivDet; rw [hΦ]
    simp only [ContinuousLinearMap.prod_apply, fderiv_fst]
    rw [l2]; simp [tubeChartDerivDet, hD]; field_simp; ring
  · have e : rawFaceChart D = fun q : ComplexTwoSpace => (q.2, (1 - q.1 * q.2)⁻¹) := funext (rawFaceChart_of_not_isVertical D hD)
    have hw := hH hD
    have d2 : DifferentiableAt ℂ (fun q : ComplexTwoSpace => (1 - q.1 * q.2)⁻¹) q :=
      ((differentiableAt_fst.mul differentiableAt_snd).const_sub 1).inv hw
    have hΦ : fderiv ℂ (rawFaceChart D) q = (fderiv ℂ (fun q : ComplexTwoSpace => q.2) q).prod (fderiv ℂ (fun q : ComplexTwoSpace => (1 - q.1 * q.2)⁻¹) q) := by
      rw [e]; exact (differentiableAt_snd.hasFDerivAt.prodMk d2.hasFDerivAt).fderiv
    have ha' : HasDerivAt (fun a => (1 - a * q.2)⁻¹) (-(-(1 * q.2)) / (1 - q.1 * q.2) ^ 2) q.1 :=
      (((hasDerivAt_id _).mul_const q.2).const_sub 1).inv hw
    have l1 := fderiv_apply_pair_zero_eq_mul_of_hasDerivAt_fst d2 ha' 1
    unfold complexDerivDet; rw [hΦ]
    simp only [ContinuousLinearMap.prod_apply, fderiv_snd]
    rw [l1]; simp [tubeChartDerivDet, hD, div_eq_mul_inv]

end MonopoleEquations.DivisorExtensionMap
