import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
import MonopoleEquations.NeckMetricEstimates.ComplexCoordinatesTriangularMaps
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace VolumeChangeDeterminant
open BubbleGluing

theorem det_eq_one_of_isOrientedOrthogonalNormalizingIf {O : RealFourSpace →L[ℝ] RealFourSpace} {p : Prop} (h : IsOrientedOrthogonalNormalizingIf O p) : O.det = 1 := by
  let f : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := { toLinearMap := (O : RealFourSpace →ₗ[ℝ] RealFourSpace), norm_map' := h.1 }
  have h1 := f.normDet_eq_one
  rw [LinearMap.normDet_eq_abs_det] at h1
  have h2 : |O.det| = 1 := h1
  rwa [abs_of_pos h.2.1] at h2

theorem abs_det_le_mul_norm_pow_four (A : RealFourSpace →L[ℝ] RealFourSpace) : |A.det| ≤ 24 * ‖A‖ ^ 4 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (x := ‖A‖)
    (A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (A : RealFourSpace →ₗ[ℝ] RealFourSpace)) (fun i j => by
      rw [LinearMap.toMatrix_apply, AbsoluteValue.abs_apply]
      calc |((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr ((A : RealFourSpace →ₗ[ℝ] RealFourSpace)
              ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j))) i|
          ≤ ‖A (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := by
            simpa using PiLp.norm_apply_le (A (EuclideanSpace.basisFun (Fin 4) ℝ j)) i
        _ ≤ ‖A‖ * ‖EuclideanSpace.basisFun (Fin 4) ℝ j‖ := A.le_opNorm _
        _ = ‖A‖ := by simp)
  simpa [Nat.factorial] using h

theorem det_inverse_mul_det {A : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) : A.inverse.det * A.det = 1 := by
  obtain ⟨M, rfl⟩ := hA
  rw [ContinuousLinearMap.inverse_equiv]
  simp only [ContinuousLinearMap.det]
  rw [← LinearMap.det_comp]
  have e : ((M.symm : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ ((M : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = LinearMap.id := by
    ext v; simp
  rw [e, LinearMap.det_id]

theorem det_comp (A B : RealFourSpace →L[ℝ] RealFourSpace) : (A ∘L B).det = A.det * B.det :=
  LinearMap.det_comp (A : RealFourSpace →ₗ[ℝ] RealFourSpace) (B : RealFourSpace →ₗ[ℝ] RealFourSpace)

theorem det_comp_complex (A B : ℂ →L[ℝ] ℂ) : (A ∘L B).det = A.det * B.det :=
  LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)

theorem inv_abs_mul_abs_eq_inv_abs_of_mul_eq_one {a b c d : ℝ} (h1 : a * (b * c) = 1) (h2 : a * d = 1) : |d|⁻¹ * |b| = |c|⁻¹ := by
  have ha : a ≠ 0 := by rintro rfl; simp at h2
  have hd : d = b * c := mul_left_cancel₀ ha (h2.trans h1.symm)
  have hb : b ≠ 0 := by rintro rfl; simp at h1
  rw [hd, abs_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hb), one_mul]

theorem volumeDensity_mul_abs_det_fderiv {e e' : Frame} {Φ : RealFourSpace → RealFourSpace} {u : RealFourSpace} {nj : Prop} (h : IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e e' Φ u) nj)
    (he' : (e' (Φ u)).IsInvertible) : e'.volumeDensity (Φ u) * |(fderiv ℝ Φ u).det| = e.volumeDensity u := by
  have h1 := det_eq_one_of_isOrientedOrthogonalNormalizingIf h
  have h2 := det_inverse_mul_det he'
  simp only [frameChangeDerivative, Frame.coframe, det_comp] at h1
  simp only [Frame.volumeDensity]
  exact inv_abs_mul_abs_eq_inv_abs_of_mul_eq_one h1 h2

theorem realFourSpaceToComplexPair_zero : realFourSpaceToComplexPair (0 : RealFourSpace) = (0, 0) :=
  Prod.ext (Complex.ext (by simp [realFourSpaceToComplexPair]) (by simp [realFourSpaceToComplexPair])) (Complex.ext (by simp [realFourSpaceToComplexPair]) (by simp [realFourSpaceToComplexPair]))

theorem complexPairToRealFourSpace_zero : complexPairToRealFourSpace ((0 : ℂ), (0 : ℂ)) = 0 := by
  rw [← realFourSpaceToComplexPair_zero, complexPairToRealFourSpace_realFourSpaceToComplexPair]

theorem baseMapLift_eq (ψ : ℂ → ℂ) :
    BubblingData.baseMapLift ψ = fun y : RealFourSpace => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + (fun _ : ℂ => (0 : ℂ)) (realFourSpaceToComplexPair y).2, ψ (realFourSpaceToComplexPair y).2) := by
  funext y; simp [BubblingData.baseMapLift]

theorem det_fderiv_baseMapLift {ψ : ℂ → ℂ} {u : RealFourSpace} (hψ : DifferentiableAt ℝ ψ (realFourSpaceToComplexPair u).2) :
    (fderiv ℝ (BubblingData.baseMapLift ψ) u).det = (fderiv ℝ ψ (realFourSpaceToComplexPair u).2).det := by
  rw [baseMapLift_eq, (hasFDerivAt_triangularComplexMap (differentiableAt_const _) hψ).fderiv, det_ofComplexCoords_triangular]

theorem det_fderiv_eq_norm_sq_of_hasDerivAt {G : ℂ → ℂ} {w z : ℂ} (h : HasDerivAt G w z) : (fderiv ℝ G z).det = ‖w‖ ^ 2 := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv, det_complex_eq_re_mul_im_sub_re_mul_im]
  simp [Complex.sq_norm, Complex.normSq_apply]

theorem det_fderiv_of_eventually_comp_eq_analytic {Zh Z ψ G : ℂ → ℂ} (hid : ∀ᶠ y in 𝓝 (0 : ℂ), Zh y = y) (hG : AnalyticAt ℂ G (Zh 0))
    (hψ : DifferentiableAt ℝ ψ 0) (hZ : DifferentiableAt ℝ Z (ψ 0))
    (hev : ∀ᶠ y in 𝓝 (0 : ℂ), Z (ψ y) = G (Zh y)) :
    |(fderiv ℝ Z (ψ 0)).det| * |(fderiv ℝ ψ 0).det| = ‖deriv G (Zh 0)‖ ^ 2 := by
  have h0 : Zh 0 = 0 := hid.self_of_nhds
  have hE : (Z ∘ ψ) =ᶠ[𝓝 0] G := by
    filter_upwards [hid, hev] with y h1 h2
    simp only [Function.comp, h2, h1]
  have hd := fderiv_comp (0 : ℂ) hZ hψ
  have hG0 := hG.differentiableAt.hasDerivAt
  rw [h0] at hG0 ⊢
  have : (fderiv ℝ Z (ψ 0)).det * (fderiv ℝ ψ 0).det = ‖deriv G 0‖ ^ 2 := by
    rw [← det_comp_complex, ← hd, hE.fderiv_eq]
    exact det_fderiv_eq_norm_sq_of_hasDerivAt hG0
  rw [← abs_mul, this, abs_of_nonneg (by positivity)]

theorem exp_mul_norm_sq_eq_exp_of_add_logNorm {U Uh : ℝ} {w : ℂ} (hw : w ≠ 0) (h : U + 2 * logNorm w = Uh) :
    Real.exp U * ‖w‖ ^ 2 = Real.exp Uh := by
  rw [← h, logNorm, Real.exp_add, show 2 * Real.log ‖w‖ = Real.log ‖w‖ + Real.log ‖w‖ by ring, Real.exp_add,
    Real.exp_log (norm_pos_iff.mpr hw)]
  ring

theorem le_max_one_mul_div_of_bounds {V P vl Zd g2 eU eUh eCB sM r4 a2 : ℝ} (hV : V * P = vl) (hZ : Zd * P = g2)
    (hg : 0 < g2) (hP : 0 ≤ P) (hZd : 0 ≤ Zd) (hU : eU * g2 = eUh) (heU : 0 < eU) (hUh : 1 ≤ eUh * eCB)
    (hvl : vl ≤ sM / (r4 * a2)) (_hvl0 : 0 ≤ vl) (hr4 : 0 < r4) (ha2 : 0 < a2) (hsM : 0 ≤ sM) (heCB : 0 < eCB) :
    V ≤ max 1 (sM / r4 * eCB) * (eU * Zd) / a2 := by
  have hP0 : 0 < P := lt_of_le_of_ne hP (by rintro rfl; rw [mul_zero] at hZ; linarith)
  have h1 : V = vl / P := by rw [eq_div_iff hP0.ne']; exact hV
  have h2 : 1 / P ≤ Zd * eU * eCB := by
    rw [div_le_iff₀ hP0]
    calc (1 : ℝ) ≤ eUh * eCB := hUh
      _ = Zd * eU * eCB * P := by rw [← hU, ← hZ]; ring
  calc V = vl * (1 / P) := by rw [h1]; ring
    _ ≤ sM / (r4 * a2) * (Zd * eU * eCB) := mul_le_mul hvl h2 (by positivity) (by positivity)
    _ = (sM / r4 * eCB) * (eU * Zd) / a2 := by field_simp
    _ ≤ max 1 (sM / r4 * eCB) * (eU * Zd) / a2 := by gcongr; exact le_max_right _ _

end VolumeChangeDeterminant
end MonopoleEquations
