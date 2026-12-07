import MonopoleEquations.NeckMetricEstimates.BubblingData
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations

@[simp] theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

@[simp] theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext m; fin_cases m <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_fst (x : RealFourSpace) : (realFourSpaceToComplexPair x).1 = ⟨x 0, x 1⟩ := rfl
theorem realFourSpaceToComplexPair_snd (x : RealFourSpace) : (realFourSpaceToComplexPair x).2 = ⟨x 2, x 3⟩ := rfl

@[simp] theorem complexPairToRealFourSpace_apply_zero (z : ℂ × ℂ) : complexPairToRealFourSpace z 0 = z.1.re := rfl
@[simp] theorem complexPairToRealFourSpace_apply_one (z : ℂ × ℂ) : complexPairToRealFourSpace z 1 = z.1.im := rfl
@[simp] theorem complexPairToRealFourSpace_apply_two (z : ℂ × ℂ) : complexPairToRealFourSpace z 2 = z.2.re := rfl
@[simp] theorem complexPairToRealFourSpace_apply_three (z : ℂ × ℂ) : complexPairToRealFourSpace z 3 = z.2.im := rfl

theorem firstComplexCoord_apply (v : RealFourSpace) : firstComplexCoord v = (realFourSpaceToComplexPair v).1 := by
  apply Complex.ext <;> simp [firstComplexCoord, realFourSpaceToComplexPair]

theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by
  apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair]

theorem ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : ofComplexCoords l m v = complexPairToRealFourSpace (l v, m v) := by
  ext i; fin_cases i <;> simp [ofComplexCoords, complexPairToRealFourSpace]

@[simp] theorem realFourSpaceToComplexPair_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : realFourSpaceToComplexPair (ofComplexCoords l m v) = (l v, m v) := by
  rw [ofComplexCoords_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

def complexPairToRealFourSpaceCLM : (ℂ × ℂ) →L[ℝ] RealFourSpace :=
  piLpCLM ![Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ, Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ,
    Complex.reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ, Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ]

theorem complexPairToRealFourSpaceCLM_apply (z : ℂ × ℂ) : complexPairToRealFourSpaceCLM z = complexPairToRealFourSpace z := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpaceCLM, complexPairToRealFourSpace]

theorem ofComplexCoords_eq_comp_prod (l m : RealFourSpace →L[ℝ] ℂ) : ofComplexCoords l m = complexPairToRealFourSpaceCLM ∘L (l.prod m) := by
  ext1 v; simp [ofComplexCoords_apply, complexPairToRealFourSpaceCLM_apply]

theorem ofComplexCoords_add_ofComplexCoords_zero (a b c : ℂ →L[ℝ] ℂ) :
    ofComplexCoords (firstComplexCoord + a ∘L secondComplexCoord) (b ∘L secondComplexCoord) + ofComplexCoords (c ∘L secondComplexCoord) 0 = ofComplexCoords (firstComplexCoord + (a + c) ∘L secondComplexCoord) (b ∘L secondComplexCoord) := by
  ext1 v; ext i; fin_cases i <;> simp [ofComplexCoords_apply] <;> ring

theorem comp_realFourSpaceToComplexPair_snd_eq {A : Type} (g : ℂ → A) : (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) = g ∘ secondComplexCoord := by
  funext y; simp [secondComplexCoord_apply]

def secondComplexCoordRightInv : ℂ →L[ℝ] RealFourSpace := complexPairToRealFourSpaceCLM ∘L ContinuousLinearMap.inr ℝ ℂ ℂ

theorem secondComplexCoord_secondComplexCoordRightInv (w : ℂ) : secondComplexCoord (secondComplexCoordRightInv w) = w := by
  simp [secondComplexCoordRightInv, secondComplexCoord_apply, complexPairToRealFourSpaceCLM_apply]

theorem fderiv_comp_realFourSpaceToComplexPair_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (g : ℂ → A) (x : RealFourSpace) :
    fderiv ℝ (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) x = fderiv ℝ g (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord := by
  rw [comp_realFourSpaceToComplexPair_snd_eq]
  by_cases hg : DifferentiableAt ℝ g (realFourSpaceToComplexPair x).2
  · rw [fderiv_comp x (by rw [← secondComplexCoord_apply] at hg; exact hg) secondComplexCoord.differentiableAt, secondComplexCoord.fderiv, secondComplexCoord_apply]
  · have h2 : ¬ DifferentiableAt ℝ (g ∘ secondComplexCoord) x := by
      intro h
      apply hg
      have e : g = (g ∘ secondComplexCoord) ∘ (fun w => secondComplexCoordRightInv w + (x - secondComplexCoordRightInv (secondComplexCoord x))) := by
        funext w; simp [secondComplexCoord_secondComplexCoordRightInv]
      rw [e]
      refine DifferentiableAt.comp _ ?_ ((secondComplexCoordRightInv.differentiableAt).add_const _)
      simpa [secondComplexCoord_secondComplexCoordRightInv, secondComplexCoord_apply] using h
    rw [fderiv_zero_of_not_differentiableAt h2, fderiv_zero_of_not_differentiableAt hg]
    rfl

theorem continuous_realFourSpaceToComplexPair_snd : Continuous fun y : RealFourSpace => (realFourSpaceToComplexPair y).2 := by
  have e : (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) = secondComplexCoord := funext fun y => (secondComplexCoord_apply y).symm
  rw [e]; exact secondComplexCoord.continuous

theorem eventually_nhds_realFourSpaceToComplexPair_snd {P : ℂ → Prop} {x : RealFourSpace} (h : ∀ᶠ w in 𝓝 (realFourSpaceToComplexPair x).2, P w) :
    ∀ᶠ y in 𝓝 x, P (realFourSpaceToComplexPair y).2 :=
  continuous_realFourSpaceToComplexPair_snd.continuousAt.eventually h

theorem isSmoothNear_comp_realFourSpaceToComplexPair_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ℂ → A} {x : RealFourSpace}
    (h : IsSmoothNear g (realFourSpaceToComplexPair x).2) : IsSmoothNear (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) x := by
  rw [comp_realFourSpaceToComplexPair_snd_eq]
  filter_upwards [eventually_nhds_realFourSpaceToComplexPair_snd h] with y hy
  rw [← secondComplexCoord_apply] at hy
  exact hy.comp y secondComplexCoord.contDiff.contDiffAt

theorem isSmoothNear_ofComplexCoords {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m : E → (RealFourSpace →L[ℝ] ℂ)} {x : E}
    (hl : IsSmoothNear l x) (hm : IsSmoothNear m x) : IsSmoothNear (fun y => ofComplexCoords (l y) (m y)) x := by
  have e : ∀ y, ofComplexCoords (l y) (m y) = (complexPairToRealFourSpaceCLM ∘L ContinuousLinearMap.inl ℝ ℂ ℂ) ∘L l y +
      (complexPairToRealFourSpaceCLM ∘L ContinuousLinearMap.inr ℝ ℂ ℂ) ∘L m y := by
    intro y; ext1 v; ext i; fin_cases i <;> simp [ofComplexCoords_apply, complexPairToRealFourSpaceCLM_apply]
  simp_rw [e]
  filter_upwards [hl, hm] with y h1 h2
  exact (contDiffAt_const.clm_comp h1).add (contDiffAt_const.clm_comp h2)

theorem hasFDerivAt_triangularComplexMap {ph Z : ℂ → ℂ} {y : RealFourSpace} (hph : DifferentiableAt ℝ ph (realFourSpaceToComplexPair y).2)
    (hZ : DifferentiableAt ℝ Z (realFourSpaceToComplexPair y).2) :
    HasFDerivAt (fun y : RealFourSpace => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, Z (realFourSpaceToComplexPair y).2))
      (ofComplexCoords (firstComplexCoord + fderiv ℝ ph (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord) (fderiv ℝ Z (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord)) y := by
  have e : (fun y : RealFourSpace => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, Z (realFourSpaceToComplexPair y).2)) =
      fun y => complexPairToRealFourSpaceCLM (firstComplexCoord y + ph (secondComplexCoord y), Z (secondComplexCoord y)) := by
    funext y; simp [complexPairToRealFourSpaceCLM_apply, firstComplexCoord_apply, secondComplexCoord_apply]
  rw [e, ofComplexCoords_eq_comp_prod]
  rw [← secondComplexCoord_apply] at hph hZ
  have h1 : HasFDerivAt (fun y : RealFourSpace => firstComplexCoord y + ph (secondComplexCoord y)) (firstComplexCoord + fderiv ℝ ph (secondComplexCoord y) ∘L secondComplexCoord) y :=
    firstComplexCoord.hasFDerivAt.add (hph.hasFDerivAt.comp y secondComplexCoord.hasFDerivAt)
  have h2 : HasFDerivAt (fun y : RealFourSpace => Z (secondComplexCoord y)) (fderiv ℝ Z (secondComplexCoord y) ∘L secondComplexCoord) y :=
    hZ.hasFDerivAt.comp y secondComplexCoord.hasFDerivAt
  have := complexPairToRealFourSpaceCLM.hasFDerivAt.comp y (h1.prodMk h2)
  rw [secondComplexCoord_apply] at this
  exact this

theorem isSmoothNear_triangularComplexMap {ph Z : ℂ → ℂ} {x : RealFourSpace} (hph : IsSmoothNear ph (realFourSpaceToComplexPair x).2) (hZ : IsSmoothNear Z (realFourSpaceToComplexPair x).2) :
    IsSmoothNear (fun y : RealFourSpace => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, Z (realFourSpaceToComplexPair y).2)) x := by
  have e : (fun y : RealFourSpace => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, Z (realFourSpaceToComplexPair y).2)) =
      fun y => complexPairToRealFourSpaceCLM (firstComplexCoord y + (fun y => ph (realFourSpaceToComplexPair y).2) y, (fun y => Z (realFourSpaceToComplexPair y).2) y) := by
    funext y; simp [complexPairToRealFourSpaceCLM_apply, firstComplexCoord_apply]
  rw [e]
  filter_upwards [isSmoothNear_comp_realFourSpaceToComplexPair_snd hph, isSmoothNear_comp_realFourSpaceToComplexPair_snd hZ] with y h1 h2
  exact complexPairToRealFourSpaceCLM.contDiff.contDiffAt.comp y ((firstComplexCoord.contDiff.contDiffAt.add h1).prodMk h2)

theorem det_complex_eq_re_mul_im_sub_re_mul_im (b : ℂ →L[ℝ] ℂ) : b.det = (b 1).re * (b Complex.I).im - (b Complex.I).re * (b 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem det_ofComplexCoords_triangular (a b : ℂ →L[ℝ] ℂ) : (ofComplexCoords (firstComplexCoord + a ∘L secondComplexCoord) (b ∘L secondComplexCoord)).det = b.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, det_complex_eq_re_mul_im_sub_re_mul_im]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (ofComplexCoords (firstComplexCoord + a ∘L secondComplexCoord) (b ∘L secondComplexCoord) : RealFourSpace →ₗ[ℝ] RealFourSpace) =
      !![1, 0, (a 1).re, (a Complex.I).re; 0, 1, (a 1).im, (a Complex.I).im;
        0, 0, (b 1).re, (b Complex.I).re; 0, 0, (b 1).im, (b Complex.I).im] := by
    ext m n
    have c1 : ∀ n : Fin 4, firstComplexCoord (EuclideanSpace.single n 1) = ![1, Complex.I, 0, 0] n := by
      intro n; fin_cases n <;> apply Complex.ext <;> simp [firstComplexCoord]
    have c2 : ∀ n : Fin 4, secondComplexCoord (EuclideanSpace.single n 1) = ![0, 0, 1, Complex.I] n := by
      intro n; fin_cases n <;> apply Complex.ext <;> simp [secondComplexCoord]
    fin_cases m <;> fin_cases n <;> simp [LinearMap.toMatrix_apply, ofComplexCoords_apply, c1, c2]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  ring

theorem isInvertible_ofComplexCoords_triangular {a b : ℂ →L[ℝ] ℂ} (hb : b.det ≠ 0) : (ofComplexCoords (firstComplexCoord + a ∘L secondComplexCoord) (b ∘L secondComplexCoord)).IsInvertible :=
  InvertibleOperatorSmoothness.isInvertible_of_det_ne_zero (by rw [det_ofComplexCoords_triangular]; exact hb)

theorem det_ne_zero_of_isInvertible {b : ℂ →L[ℝ] ℂ} (hb : b.IsInvertible) : b.det ≠ 0 := by
  obtain ⟨M, hM⟩ := hb
  rw [← hM]
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

end MonopoleEquations
