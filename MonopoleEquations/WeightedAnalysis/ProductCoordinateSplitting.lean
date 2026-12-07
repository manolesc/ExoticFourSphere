import Mathlib
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarSymbolProductCoordinates
open WeightedPuncturedPlane

abbrev RealTwoSpace := EuclideanSpace ℝ (Fin 2)
abbrev ComplexProdRealTwoSpace := WithLp 2 (ℂ × RealTwoSpace)

def firstComplexCoord : RealFourSpace →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 4)).smulRight (1 : ℂ) +
  (EuclideanSpace.proj (1 : Fin 4)).smulRight Complex.I

def lastTwoCoords : RealFourSpace →L[ℝ] RealTwoSpace := piLpCLM fun j : Fin 2 => EuclideanSpace.proj (Fin.natAdd 2 j)

theorem firstComplexCoord_re (x : RealFourSpace) : (firstComplexCoord x).re = x 0 := by simp [firstComplexCoord]
theorem firstComplexCoord_im (x : RealFourSpace) : (firstComplexCoord x).im = x 1 := by simp [firstComplexCoord]

theorem norm_firstComplexCoord_sq (x : RealFourSpace) : ‖firstComplexCoord x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, firstComplexCoord_re, firstComplexCoord_im]; ring

theorem norm_lastTwoCoords_sq (x : RealFourSpace) : ‖lastTwoCoords x‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [lastTwoCoords, Fin.sum_univ_two]

theorem norm_realFourSpace_sq (x : RealFourSpace) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four]
  ring

def splitLinearMap : RealFourSpace →ₗ[ℝ] ComplexProdRealTwoSpace :=
  (WithLp.linearEquiv 2 ℝ (ℂ × RealTwoSpace)).symm.toLinearMap ∘ₗ (firstComplexCoord.prod lastTwoCoords).toLinearMap

theorem splitLinearMap_apply (x : RealFourSpace) : splitLinearMap x = WithLp.toLp 2 (firstComplexCoord x, lastTwoCoords x) := rfl

theorem norm_splitLinearMap (x : RealFourSpace) : ‖splitLinearMap x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, splitLinearMap_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_firstComplexCoord_sq, norm_lastTwoCoords_sq, norm_realFourSpace_sq]

def splitIsometry : RealFourSpace →ₗᵢ[ℝ] ComplexProdRealTwoSpace := ⟨splitLinearMap, norm_splitLinearMap⟩

theorem finrank_realFourSpace_eq_finrank_complexProdRealTwoSpace : Module.finrank ℝ RealFourSpace = Module.finrank ℝ ComplexProdRealTwoSpace := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × RealTwoSpace)).finrank_eq, Module.finrank_prod]
  simp

def splitIsometryEquiv : RealFourSpace ≃ₗᵢ[ℝ] ComplexProdRealTwoSpace := splitIsometry.toLinearIsometryEquiv finrank_realFourSpace_eq_finrank_complexProdRealTwoSpace

theorem splitIsometryEquiv_apply (x : RealFourSpace) : splitIsometryEquiv x = WithLp.toLp 2 (firstComplexCoord x, lastTwoCoords x) := rfl

def splitCoords (x : RealFourSpace) : ℂ × RealTwoSpace := (firstComplexCoord x, lastTwoCoords x)

theorem splitCoords_eq_ofLp_comp : splitCoords = WithLp.ofLp ∘ splitIsometryEquiv := rfl

theorem measurePreserving_splitCoords : MeasurePreserving splitCoords :=
  (WithLp.volume_preserving_ofLp ℂ RealTwoSpace).comp (LinearIsometryEquiv.measurePreserving splitIsometryEquiv)

def firstComplexCoordSection : ℂ →L[ℝ] RealFourSpace := Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
  Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))

theorem firstComplexCoord_firstComplexCoordSection (y : ℂ) : firstComplexCoord (firstComplexCoordSection y) = y := by
  apply Complex.ext <;> simp [firstComplexCoord_re, firstComplexCoord_im, firstComplexCoordSection]

theorem norm_firstComplexCoord_le (x : RealFourSpace) : ‖firstComplexCoord x‖ ≤ ‖x‖ := by
  have h1 := norm_firstComplexCoord_sq x
  have h2 := norm_realFourSpace_sq x
  nlinarith [norm_nonneg (firstComplexCoord x), norm_nonneg x, sq_nonneg (x 2), sq_nonneg (x 3),
    sq_nonneg (‖firstComplexCoord x‖ - ‖x‖), sq_nonneg (‖firstComplexCoord x‖ + ‖x‖)]

theorem norm_firstComplexCoordSection_apply (y : ℂ) : ‖firstComplexCoordSection y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_realFourSpace_sq, Complex.sq_norm, Complex.normSq_apply]
  simp [firstComplexCoordSection]; ring

theorem opNorm_firstComplexCoord_le_one : ‖firstComplexCoord‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_firstComplexCoord_le x

theorem opNorm_firstComplexCoordSection_le_one : ‖firstComplexCoordSection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [norm_firstComplexCoordSection_apply]

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def scaledJetSqNorm (c : ℝ) (k : ℕ) (f : ℂ → A) (w : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (c ^ j * ‖iteratedFDeriv ℝ j f w‖) ^ 2

theorem scaledJetNormSq_eq_scaledJetSqNorm_lengthScale (k : ℕ) (f : ℂ → A) (w : ℂ) : scaledJetNormSq k f w = scaledJetSqNorm (lengthScale w) k f w := rfl

theorem scaledJetSqNorm_nonneg (c : ℝ) (k : ℕ) (f : ℂ → A) (w : ℂ) : 0 ≤ scaledJetSqNorm c k f w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetSqNorm_le_pow_mul_of_le_mul {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 ≤ t) (hab : a ≤ t * b) (k : ℕ)
    (f : ℂ → A) (w : ℂ) : scaledJetSqNorm a k f w ≤ t ^ (2 * k) * scaledJetSqNorm b k f w := by
  unfold scaledJetSqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : a ^ j ≤ (t * b) ^ j := pow_le_pow_left₀ ha hab j
  have h2 : t ^ j ≤ t ^ k := pow_le_pow_right₀ ht hjk
  have hn := norm_nonneg (iteratedFDeriv ℝ j f w)
  have h3 : a ^ j * ‖iteratedFDeriv ℝ j f w‖ ≤ t ^ k * (b ^ j * ‖iteratedFDeriv ℝ j f w‖) := by
    rw [mul_pow] at h1
    calc a ^ j * ‖iteratedFDeriv ℝ j f w‖ ≤ t ^ j * b ^ j * ‖iteratedFDeriv ℝ j f w‖ :=
          mul_le_mul_of_nonneg_right h1 hn
      _ ≤ t ^ k * b ^ j * ‖iteratedFDeriv ℝ j f w‖ := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ a ^ j * ‖iteratedFDeriv ℝ j f w‖ := by positivity
  calc (a ^ j * ‖iteratedFDeriv ℝ j f w‖) ^ 2 ≤ (t ^ k * (b ^ j * ‖iteratedFDeriv ℝ j f w‖)) ^ 2 :=
        pow_le_pow_left₀ h4 h3 2
    _ = t ^ (2 * k) * (b ^ j * ‖iteratedFDeriv ℝ j f w‖) ^ 2 := by ring

theorem scaledJetSqNorm_congr {c : ℝ} {k : ℕ} {f g : ℂ → A} {w : ℂ} (h : f =ᶠ[𝓝 w] g) : scaledJetSqNorm c k f w = scaledJetSqNorm c k g w := by
  unfold scaledJetSqNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem scaledJetSqNorm_comp_le_opNorm_sq_mul {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A'] (L : A →L[ℝ] A') {c : ℝ} (hc : 0 ≤ c)
    (k : ℕ) {f : ℂ → A} (hf : ContDiff ℝ ∞ f) (w : ℂ) :
    scaledJetSqNorm c k (fun w => L (f w)) w ≤ ‖L‖ ^ 2 * scaledJetSqNorm c k f w := by
  unfold scaledJetSqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x := w)) (n := j) (by exact_mod_cast le_top)
  have h0 : 0 ≤ c ^ j * ‖iteratedFDeriv ℝ j (fun w => L (f w)) w‖ := by positivity
  have h1 : c ^ j * ‖iteratedFDeriv ℝ j (fun w => L (f w)) w‖ ≤ ‖L‖ * (c ^ j * ‖iteratedFDeriv ℝ j f w‖) := by
    have := mul_le_mul_of_nonneg_left h (pow_nonneg hc j)
    simpa [Function.comp_def, mul_left_comm] using this
  calc _ ≤ (‖L‖ * (c ^ j * ‖iteratedFDeriv ℝ j f w‖)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = _ := by ring

theorem continuous_scaledJetSqNorm {c : ℝ} {k : ℕ} {f : ℂ → A} (hf : ContDiff ℝ ∞ f) : Continuous (scaledJetSqNorm c k f) := by
  unfold scaledJetSqNorm
  refine continuous_finset_sum _ fun j _ => ?_
  exact (continuous_const.mul (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).pow 2

theorem norm_compContinuousLinearMap_smul_firstComplexCoord {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) A) {c : ℝ} (hc : 0 < c) :
    ‖M.compContinuousLinearMap (fun _ => c • firstComplexCoord)‖ = c ^ j * ‖M‖ := by
  have hT : ‖c • firstComplexCoord‖ ≤ c := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    simpa using mul_le_mul_of_nonneg_left opNorm_firstComplexCoord_le_one hc.le
  have hS : ‖c⁻¹ • firstComplexCoordSection‖ ≤ c⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    simpa using mul_le_mul_of_nonneg_left opNorm_firstComplexCoordSection_le_one (inv_nonneg.2 hc.le)
  apply le_antisymm
  · calc _ ≤ ‖M‖ * ∏ _i : Fin j, ‖c • firstComplexCoord‖ := M.norm_compContinuousLinearMap_le _
      _ ≤ ‖M‖ * ∏ _i : Fin j, c := by gcongr
      _ = c ^ j * ‖M‖ := by simp [Finset.prod_const]; ring
  · have hM : M = (M.compContinuousLinearMap (fun _ => c • firstComplexCoord)).compContinuousLinearMap
        (fun _ => c⁻¹ • firstComplexCoordSection) := by
      ext v
      simp [firstComplexCoord_firstComplexCoordSection, smul_smul, hc.ne']
    have h := (M.compContinuousLinearMap (fun _ => c • firstComplexCoord)).norm_compContinuousLinearMap_le
      (fun _ : Fin j => c⁻¹ • firstComplexCoordSection)
    rw [← hM] at h
    have h2 : ∏ _i : Fin j, ‖c⁻¹ • firstComplexCoordSection‖ ≤ ∏ _i : Fin j, c⁻¹ := by gcongr
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h3 : ‖M‖ ≤ ‖M.compContinuousLinearMap (fun _ => c • firstComplexCoord)‖ * c⁻¹ ^ j :=
      h.trans (mul_le_mul_of_nonneg_left (by simpa [Finset.prod_const] using h2) (norm_nonneg _))
    have hcj : 0 < c ^ j := pow_pos hc j
    rw [inv_pow] at h3
    calc c ^ j * ‖M‖ ≤ c ^ j * (‖M.compContinuousLinearMap (fun _ => c • firstComplexCoord)‖ * (c ^ j)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hcj.le
      _ = _ := by field_simp

theorem jetNormSq_comp_affine_firstComplexCoord {f : ℂ → A} (hf : ContDiff ℝ ∞ f) (z : ℂ) {c : ℝ} (hc : 0 < c) (k : ℕ) (x : RealFourSpace) :
    jetNormSq k (fun x => f (z + c • firstComplexCoord x)) x = scaledJetSqNorm c k f (z + c • firstComplexCoord x) := by
  unfold jetNormSq scaledJetSqNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (fun x => f (z + c • firstComplexCoord x)) = (fun y => f (z + y)) ∘ (c • firstComplexCoord) := rfl
  have hg : ContDiff ℝ ∞ (fun y => f (z + y)) := hf.comp (contDiff_const.add contDiff_id)
  rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left, norm_compContinuousLinearMap_smul_firstComplexCoord _ hc]
  rfl
end

end PlanarSymbolProductCoordinates
end MonopoleEquations
