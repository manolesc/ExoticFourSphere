import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.ModelPotentialChargeDensity

def smoothCutoff (s : ℝ) : ℝ := Real.smoothTransition (10 * s - 1)

def cutoffDivId (s : ℝ) : ℝ := smoothCutoff s / s

theorem contDiff_smoothCutoff : ContDiff ℝ ∞ smoothCutoff :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

theorem contDiff_cutoffDivId : ContDiff ℝ ∞ cutoffDivId := by
  rw [contDiff_iff_contDiffAt]; intro s
  rcases lt_or_ge 0 s with h | h
  · exact (contDiff_smoothCutoff.contDiffAt).div contDiffAt_id h.ne'
  · have : cutoffDivId =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show s < 1 / 10 by linarith)] with t ht
      have ht' : t < 1 / 10 := ht
      simp [cutoffDivId, smoothCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 10 * t - 1 ≤ 0)]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem smoothCutoff_eq_one_of_le {s : ℝ} (h : 1 / 5 ≤ s) : smoothCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoffDivId_eq_one_div_of_le {s : ℝ} (h : 1 / 5 ≤ s) : cutoffDivId s = 1 / s := by
  simp [cutoffDivId, smoothCutoff_eq_one_of_le h]

def imMulConjTable (y : RealFourSpace) : Fin 4 → Fin 3 → ℝ :=
  ![![y 1, y 2, y 3], ![-y 0, -y 3, y 2], ![y 3, -y 0, -y 1], ![-y 2, y 1, -y 0]]

theorem imMulConjTable_eq (y : RealFourSpace) (i : Fin 4) (k : Fin 3) : imMulConjTable y i k = -(imCoords (quaternionBasis i * star (coordsToQuaternion y)) k) := by
  fin_cases i <;> fin_cases k <;> simp [imMulConjTable, imCoords, quaternionBasis, coordsToQuaternion]

def imMulConjCoord (i : Fin 4) (k : Fin 3) : RealFourSpace →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun y => imMulConjTable y i k
    map_add' := fun x y => by fin_cases i <;> fin_cases k <;> simp [imMulConjTable] <;> ring
    map_smul' := fun c x => by fin_cases i <;> fin_cases k <;> simp [imMulConjTable] }

@[simp] theorem imMulConjCoord_apply (i : Fin 4) (k : Fin 3) (y : RealFourSpace) : imMulConjCoord i k y = imMulConjTable y i k := rfl

def modelPotential : GaugePotential 1 0 := fun y => WithLp.toLp 2 fun i => WithLp.toLp 2 fun α =>
  Sum.elim (fun p => cutoffDivId (‖y‖ ^ 2) * imMulConjTable y i p.2) (fun _ => 0) α

theorem modelPotential_apply (y : RealFourSpace) (i : Fin 4) (k : Fin 3) :
    modelPotential y i (.inl (0, k)) = cutoffDivId (‖y‖ ^ 2) * imMulConjTable y i k := rfl

theorem contDiff_modelPotential : ContDiff ℝ ∞ modelPotential := by
  refine (contDiff_piLp 2).2 fun i => (contDiff_piLp 2).2 fun α => ?_
  rcases α with ⟨a, k⟩ | b
  · show ContDiff ℝ ∞ (fun y => cutoffDivId (‖y‖ ^ 2) * imMulConjCoord i k y)
    exact (contDiff_cutoffDivId.comp (contDiff_norm_sq ℝ)).mul (imMulConjCoord i k).contDiff
  · exact b.elim0

theorem modelPotential_apply_of_le_norm (y : RealFourSpace) (hy : 1 / 2 ≤ ‖y‖) (i : Fin 4) (k : Fin 3) :
    modelPotential y i (.inl (0, k)) = -(imCoords (quaternionBasis i * star (coordsToQuaternion y)) k) / ‖y‖ ^ 2 := by
  have h : 1 / 5 ≤ ‖y‖ ^ 2 := by nlinarith
  rw [modelPotential_apply, cutoffDivId_eq_one_div_of_le h, imMulConjTable_eq]; ring

theorem hasFDerivAt_cutoffDivId_mul_imMulConjCoord (i : Fin 4) (k : Fin 3) (x : RealFourSpace) :
    HasFDerivAt (fun y : RealFourSpace => cutoffDivId (‖y‖ ^ 2) * imMulConjCoord i k y)
      (cutoffDivId (‖x‖ ^ 2) • imMulConjCoord i k + (imMulConjCoord i k x * deriv cutoffDivId (‖x‖ ^ 2)) • (2 • innerSL ℝ x)) x := by
  have h1 : HasFDerivAt (fun y : RealFourSpace => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : RealFourSpace => cutoffDivId (‖y‖ ^ 2)) (deriv cutoffDivId (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    ((contDiff_cutoffDivId.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt x h1
  refine HasFDerivAt.congr_fderiv (h2.mul (imMulConjCoord i k).hasFDerivAt) ?_
  rw [mul_smul]

end MonopoleEquations.ModelPotentialChargeDensity
