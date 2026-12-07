import MonopoleEquations.QuotientGluingModel.LocalDiffeomorphHomologyTransfer

open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations
namespace ModelCellDecomposition

theorem norm_unitVector {z : ℂ} (hz : z ≠ 0) : ‖unitVector z‖ = 1 := by
  simp [unitVector, hz]

def circleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle := ⟨unitVector z, mem_sphere_zero_iff_norm.2 (norm_unitVector hz)⟩

@[simp] theorem coe_circleOfNeZero (z : ℂ) (hz : z ≠ 0) : ((circleOfNeZero z hz : Circle) : ℂ) = unitVector z := rfl

def pointOfLogCoords (r : ℝ) (m : ℝ × ℝ) (a b : ℂ) : ComplexTwoSpace :=
  ((Real.exp (r * m.1) : ℝ) * a, (Real.exp (r * m.2) : ℝ) * b)

def scaledLogSupNorm (r : ℝ) (κ : ComplexTwoSpace) : ℝ := ‖((logNorm κ.1 / r, logNorm κ.2 / r) : ℝ × ℝ)‖

def logNormShell (r : ℝ) : Set ComplexTwoSpace := {κ | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ 35 < scaledLogSupNorm r κ ∧ scaledLogSupNorm r κ < 40}

def scaledLogCoords (r : ℝ) (κ : ComplexTwoSpace) : ℂ := ⟨logNorm κ.1 / r, logNorm κ.2 / r⟩

theorem scaledLogCoords_ne_zero {r : ℝ} {κ : ComplexTwoSpace} (h : κ ∈ logNormShell r) : scaledLogCoords r κ ≠ 0 := by
  intro h0
  have h1 : logNorm κ.1 / r = 0 := congrArg Complex.re h0
  have h2 : logNorm κ.2 / r = 0 := congrArg Complex.im h0
  have := h.2.2.1
  simp [scaledLogSupNorm, h1, h2] at this
  linarith

def supNormReIm (u : ℂ) : ℝ := ‖((u.re, u.im) : ℝ × ℝ)‖

theorem supNormReIm_pos {u : ℂ} (hu : u ≠ 0) : 0 < supNormReIm u := by
  unfold supNormReIm
  rw [norm_pos_iff]
  intro h
  apply hu
  apply Complex.ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

def rescaleToSupNorm (s : ℝ) (u : ℂ) : ℝ × ℝ := (s / supNormReIm u) • ((u.re, u.im) : ℝ × ℝ)

theorem norm_rescaleToSupNorm {s : ℝ} (hs : 0 < s) {u : ℂ} (hu : u ≠ 0) : ‖rescaleToSupNorm s u‖ = s := by
  have := supNormReIm_pos hu
  unfold rescaleToSupNorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs this)]
  unfold supNormReIm at this ⊢
  field_simp

theorem logNorm_pointOfLogCoords_fst_div {r : ℝ} (hr : r ≠ 0) (m : ℝ × ℝ) {a : ℂ} (ha : ‖a‖ = 1) (b : ℂ) :
    logNorm (pointOfLogCoords r m a b).1 / r = m.1 := by
  have : ‖(pointOfLogCoords r m a b).1‖ = Real.exp (r * m.1) := by
    simp only [pointOfLogCoords, norm_mul, Complex.norm_real, Real.norm_eq_abs, ha, mul_one,
      abs_of_pos (Real.exp_pos _)]
  rw [logNorm, this, Real.log_exp]; field_simp

theorem logNorm_pointOfLogCoords_snd_div {r : ℝ} (hr : r ≠ 0) (m : ℝ × ℝ) (a : ℂ) {b : ℂ} (hb : ‖b‖ = 1) :
    logNorm (pointOfLogCoords r m a b).2 / r = m.2 := by
  have : ‖(pointOfLogCoords r m a b).2‖ = Real.exp (r * m.2) := by
    simp only [pointOfLogCoords, norm_mul, Complex.norm_real, Real.norm_eq_abs, hb, mul_one,
      abs_of_pos (Real.exp_pos _)]
  rw [logNorm, this, Real.log_exp]; field_simp

theorem scaledLogSupNorm_pointOfLogCoords {r : ℝ} (hr : r ≠ 0) (m : ℝ × ℝ) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    scaledLogSupNorm r (pointOfLogCoords r m a b) = ‖m‖ := by
  unfold scaledLogSupNorm; rw [logNorm_pointOfLogCoords_fst_div hr m ha, logNorm_pointOfLogCoords_snd_div hr m a hb]

theorem pointOfLogCoords_fst_ne_zero (r : ℝ) (m : ℝ × ℝ) {a : ℂ} (ha : ‖a‖ = 1) (b : ℂ) : (pointOfLogCoords r m a b).1 ≠ 0 := by
  have : a ≠ 0 := by intro h; simp [h] at ha
  simp [pointOfLogCoords, this]

theorem pointOfLogCoords_snd_ne_zero (r : ℝ) (m : ℝ × ℝ) (a : ℂ) {b : ℂ} (hb : ‖b‖ = 1) : (pointOfLogCoords r m a b).2 ≠ 0 := by
  have : b ≠ 0 := by intro h; simp [h] at hb
  simp [pointOfLogCoords, this]

theorem unitVector_ofReal_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = 1) : unitVector ((r : ℂ) * z) = z := by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [unitVector, hz, abs_of_pos hr]
  field_simp

theorem ofReal_exp_logNorm_mul_unitVector {r : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    ((Real.exp (r * (logNorm z / r)) : ℝ) : ℂ) * unitVector z = z := by
  have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz).ne'
  rw [mul_div_cancel₀ _ hr]
  simp [logNorm, unitVector, Real.exp_log (norm_pos_iff.2 hz)]
  field_simp

theorem rescaleToSupNorm_scaledLogCoords {r : ℝ} {κ : ComplexTwoSpace} (h : κ ∈ logNormShell r) :
    rescaleToSupNorm (scaledLogSupNorm r κ) (unitVector (scaledLogCoords r κ)) = (logNorm κ.1 / r, logNorm κ.2 / r) := by
  have hw := scaledLogCoords_ne_zero h
  have hn : 0 < ‖scaledLogCoords r κ‖ := norm_pos_iff.2 hw
  have hre : (unitVector (scaledLogCoords r κ)).re = logNorm κ.1 / r / ‖scaledLogCoords r κ‖ := by simp [unitVector, scaledLogCoords, Complex.div_ofReal_re]
  have him : (unitVector (scaledLogCoords r κ)).im = logNorm κ.2 / r / ‖scaledLogCoords r κ‖ := by simp [unitVector, scaledLogCoords, Complex.div_ofReal_im]
  have hs : supNormReIm (unitVector (scaledLogCoords r κ)) = scaledLogSupNorm r κ / ‖scaledLogCoords r κ‖ := by
    unfold supNormReIm scaledLogSupNorm; rw [hre, him]
    have : ((logNorm κ.1 / r / ‖scaledLogCoords r κ‖, logNorm κ.2 / r / ‖scaledLogCoords r κ‖) : ℝ × ℝ) =
        ‖scaledLogCoords r κ‖⁻¹ • (logNorm κ.1 / r, logNorm κ.2 / r) := by
      ext <;> simp [div_eq_inv_mul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]; ring
  have hk : 0 < scaledLogSupNorm r κ := by linarith [h.2.2.1]
  unfold rescaleToSupNorm; rw [hs, hre, him]
  ext <;> simp <;> field_simp

theorem scaledLogCoords_pointOfLogCoords {r : ℝ} (hr : r ≠ 0) {s : ℝ} (u : ℂ) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    scaledLogCoords r (pointOfLogCoords r (rescaleToSupNorm s u) a b) = ((s / supNormReIm u : ℝ) : ℂ) * u := by
  apply Complex.ext
  · simp only [scaledLogCoords]; rw [logNorm_pointOfLogCoords_fst_div hr _ ha]; simp [rescaleToSupNorm]
  · simp only [scaledLogCoords]; rw [logNorm_pointOfLogCoords_snd_div hr _ _ hb]; simp [rescaleToSupNorm]

end ModelCellDecomposition
end MonopoleEquations
