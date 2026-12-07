import MonopoleEquations.WeightedAnalysis.ScaledJetNormNearOrigin
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeRayLimit

def commutatorCLM (Y : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 :=
  ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2) Y - (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip Y
theorem commutatorCLM_apply (Y a : GaugeAmbientAlgebra 2 2) : commutatorCLM Y a = Y * a - a * Y := by simp [commutatorCLM]

theorem scaledCovariantDeriv_eq (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : scaledCovariantDeriv y g z =
    (‖z‖ • fderiv ℝ g z 1 + (z.im / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g z),
      ‖z‖ • fderiv ℝ g z Complex.I - (z.re / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g z)) := by
  simp [scaledCovariantDeriv, commutatorCLM_apply]

theorem sq_norm_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem clm_apply_eq_re_smul_add_im_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) (u : ℂ) :
    L u = u.re • L 1 + u.im • L Complex.I := by
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul]

theorem clm_apply_I_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) (w : ℂ) :
    L (Complex.I * w) = (-w.im) • L 1 + w.re • L Complex.I := by
  rw [clm_apply_eq_re_smul_add_im_smul L]; simp

theorem norm_smul_clm_apply_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) {w : ℂ} (hw : w ≠ 0) :
    ‖w‖ • L 1 = (w.re / ‖w‖) • L w - (w.im / ‖w‖) • L (Complex.I * w) := by
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h2 := sq_norm_eq_re_sq_add_im_sq w
  rw [clm_apply_I_mul, clm_apply_eq_re_smul_add_im_smul L w]
  match_scalars <;> field_simp <;> first | ring1 | linarith [h2]

theorem norm_smul_clm_apply_I {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) {w : ℂ} (hw : w ≠ 0) :
    ‖w‖ • L Complex.I = (w.im / ‖w‖) • L w + (w.re / ‖w‖) • L (Complex.I * w) := by
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h2 := sq_norm_eq_re_sq_add_im_sq w
  rw [clm_apply_I_mul, clm_apply_eq_re_smul_add_im_smul L w]
  match_scalars <;> field_simp <;> first | ring1 | linarith [h2]

theorem fderiv_apply_self_eq_scaledCovariantDeriv (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ g z z = (z.re / ‖z‖) • (scaledCovariantDeriv y g z).1 + (z.im / ‖z‖) • (scaledCovariantDeriv y g z).2 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [scaledCovariantDeriv_eq, clm_apply_eq_re_smul_add_im_smul (fderiv ℝ g z) z]
  match_scalars <;> field_simp <;> ring

theorem fderiv_apply_I_mul_sub_commutator_eq (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ g z (Complex.I * z) - commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g z) =
      (-(z.im / ‖z‖)) • (scaledCovariantDeriv y g z).1 + (z.re / ‖z‖) • (scaledCovariantDeriv y g z).2 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h2 := sq_norm_eq_re_sq_add_im_sq z
  rw [scaledCovariantDeriv_eq, clm_apply_I_mul (fderiv ℝ g z) z]
  match_scalars <;> field_simp <;> first | ring1 | linarith [h2]

theorem abs_re_div_norm_le_one_and_abs_im_div_norm_le_one (z : ℂ) : |z.re / ‖z‖| ≤ 1 ∧ |z.im / ‖z‖| ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [abs_div, abs_div, abs_norm, div_le_one hr, div_le_one hr]
  exact ⟨Complex.abs_re_le_norm z, Complex.abs_im_le_norm z⟩

theorem norm_smul_add_smul_le_two_mul_norm_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (u v : E) (w : E × E) (hu : u = w.1) (hv : v = w.2) : ‖a • u + b • v‖ ≤ 2 * ‖w‖ := by
  subst hu hv
  calc ‖a • w.1 + b • w.2‖ ≤ ‖a • w.1‖ + ‖b • w.2‖ := norm_add_le _ _
    _ = |a| * ‖w.1‖ + |b| * ‖w.2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖w‖ + 1 * ‖w‖ := by
        gcongr
        · exact norm_fst_le w
        · exact norm_snd_le w
    _ = 2 * ‖w‖ := by ring

theorem norm_fderiv_apply_self_le (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ g z z‖ ≤ 2 * ‖scaledCovariantDeriv y g z‖ := by
  rw [fderiv_apply_self_eq_scaledCovariantDeriv y g hz]; exact norm_smul_add_smul_le_two_mul_norm_prod (abs_re_div_norm_le_one_and_abs_im_div_norm_le_one z).1 (abs_re_div_norm_le_one_and_abs_im_div_norm_le_one z).2 _ _ _ rfl rfl

theorem norm_fderiv_angular_sub_commutator_le (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ g z (Complex.I * z) - commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g z)‖ ≤ 2 * ‖scaledCovariantDeriv y g z‖ := by
  rw [fderiv_apply_I_mul_sub_commutator_eq y g hz]
  exact norm_smul_add_smul_le_two_mul_norm_prod (by rw [abs_neg]; exact (abs_re_div_norm_le_one_and_abs_im_div_norm_le_one z).2) (abs_re_div_norm_le_one_and_abs_im_div_norm_le_one z).1 _ _ _ rfl rfl

theorem toGaugeAlgebra_torusVector (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) =
    ((![quaternionMk 0 0 (y 0) 0, quaternionMk 0 0 (y 1) 0] : Fin 2 → ℍ), (![⟨0, y 2⟩, ⟨0, y 3⟩] : Fin 2 → ℂ)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, torusVector, InfinitesimalGaugeAlgebra.basisVector, imaginaryQuaternion, PiLp.single_apply]
  · fin_cases i <;> apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, torusVector, InfinitesimalGaugeAlgebra.basisVector, PiLp.single_apply]

theorem quaternionExpJ_eq (α : ℝ) : quaternionExpJ α = Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := by
  ext <;> simp [quaternionExpJ]

theorem hasDerivAt_quaternionExpJ_mul (a θ : ℝ) : HasDerivAt (fun t : ℝ => quaternionExpJ (t * a)) (quaternionMk 0 0 a 0 * quaternionExpJ (θ * a)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => t * a) a θ := by simpa using (hasDerivAt_id θ).mul_const a
  have hc := (Real.hasDerivAt_cos (θ * a)).comp θ h1
  have hs := (Real.hasDerivAt_sin (θ * a)).comp θ h1
  have h := (hc.smul_const (1 : ℍ)).add (hs.smul_const (quaternionMk 0 0 1 0))
  have hf : (fun t : ℝ => quaternionExpJ (t * a)) = fun t => Real.cos (t * a) • (1 : ℍ) + Real.sin (t * a) • quaternionMk 0 0 1 0 := by
    funext t; exact quaternionExpJ_eq _
  rw [hf]
  have h' : HasDerivAt (fun t : ℝ => Real.cos (t * a) • (1 : ℍ) + Real.sin (t * a) • quaternionMk 0 0 1 0)
      ((-Real.sin (θ * a) * a) • 1 + (Real.cos (θ * a) * a) • quaternionMk 0 0 1 0) θ := h
  refine h'.congr_deriv ?_
  rw [quaternionExpJ_eq]
  ext <;> simp <;> ring

theorem hasDerivAt_cexp_mul_I (a θ : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (t * a * Complex.I))
    (⟨0, a⟩ * Complex.exp (θ * a * Complex.I)) θ := by
  have hf : HasDerivAt (fun t : ℝ => (t : ℂ) * (a * Complex.I)) (a * Complex.I) θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const ((a : ℂ) * Complex.I)
  have h := hf.cexp
  have e1 : (fun t : ℝ => Complex.exp (t * a * Complex.I)) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (a * Complex.I)) := by
    funext t; rw [mul_assoc]
  rw [e1]
  refine h.congr_deriv ?_
  rw [mul_assoc, mul_comm]
  congr 1
  apply Complex.ext <;> simp

theorem hasDerivAt_torusExp (y : Fin 4 → ℝ) (θ : ℝ) :
    HasDerivAt (fun t => torusExp y t) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ := by
  rw [toGaugeAlgebra_torusVector]
  unfold torusExp
  refine HasDerivAt.prodMk ?_ ?_
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_quaternionExpJ_mul (y 0) θ
    · simpa using hasDerivAt_quaternionExpJ_mul (y 1) θ
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_cexp_mul_I (y 2) θ
    · simpa using hasDerivAt_cexp_mul_I (y 3) θ

theorem norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  apply QuaternionStarNorm.norm_eq_one_of_sum_sq_eq_one
  simp [quaternionExpJ]

theorem norm_cexp_mul_I (a θ : ℝ) : ‖Complex.exp (θ * a * Complex.I)‖ = 1 := by
  rw [show (θ : ℂ) * a * Complex.I = ((θ * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [torusExp, norm_quaternionExpJ]
  · fin_cases b <;> simp [torusExp, norm_cexp_mul_I]

theorem torusExp_zero (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> ext <;> simp [torusExp, quaternionExpJ]
  · fin_cases i <;> simp [torusExp]

theorem norm_le_one_of_mem_unitary {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖u‖ ≤ 1 := by
  rw [mem_unitary_iff] at hu
  rw [norm_prod_le_iff, pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun a => (hu.1 a).le, fun b => (hu.2 b).le⟩

theorem norm_star_mul_mul_le {u X : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖star u * X * u‖ ≤ ‖X‖ := by
  have h1 := norm_le_one_of_mem_unitary hu
  have h2 := norm_le_one_of_mem_unitary (Unitary.star_mem hu)
  calc ‖star u * X * u‖ ≤ ‖star u‖ * ‖X‖ * ‖u‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr; exact norm_mul_le _ _
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

end GaugeRayLimit
end MonopoleEquations
