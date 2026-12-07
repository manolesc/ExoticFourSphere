import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundCutoffWeight
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace OuterWeightedDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane

abbrev AmbientSpace : Type := GaugeAmbientAlgebraL2 2 2
def toAmbientSpace : GaugeAmbientAlgebra 2 2 →L[ℝ] AmbientSpace := ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra 2 2).symm : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebraL2 2 2)
def ofAmbientSpace : AmbientSpace →L[ℝ] GaugeAmbientAlgebra 2 2 := (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra 2 2 : GaugeAmbientAlgebraL2 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2)
theorem ofAmbientSpace_toAmbientSpace (x : GaugeAmbientAlgebra 2 2) : ofAmbientSpace (toAmbientSpace x) = x := (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra 2 2).apply_symm_apply x
abbrev AmbientSpacePair : Type := PiLp 2 (fun _ : Fin 2 => AmbientSpace)
def pairSingle (i : Fin 2) : AmbientSpace →L[ℝ] AmbientSpacePair := piLpCLM fun j => if i = j then ContinuousLinearMap.id ℝ AmbientSpace else 0
def pairProj (i : Fin 2) : AmbientSpacePair →L[ℝ] AmbientSpace := piLpProj AmbientSpace i
def unitDirectionCoord : Fin 2 → ℂ → ℝ := ![fun z => z.re / ‖z‖, fun z => z.im / ‖z‖]
def tanhCoord : Fin 2 → ℂ → ℝ := ![fun z => Real.tanh z.re, fun z => Real.tanh z.im]
def blendedCoeff (i : Fin 2) (z : ℂ) : ℝ := diskCutoff z * unitDirectionCoord i z - (1 - diskCutoff z) * (tanhCoord i z / 2)
def blendedCoeffMap (z : ℂ) : AmbientSpace →L[ℝ] AmbientSpacePair := ∑ i, blendedCoeff i z • pairSingle i
def conjImaginaryUnit : AmbientSpace →L[ℝ] AmbientSpace := toAmbientSpace ∘L ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2) imaginaryUnitGauge (star imaginaryUnitGauge) ∘L ofAmbientSpace
def outerSqrtCoshWeight (z : ℂ) : ℝ := √(coshWeight z) * (1 - diskCutoff z)
def outerWeightedSubOne (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : AmbientSpace := outerSqrtCoshWeight z • toAmbientSpace (g z - 1)

theorem isAdjointPair_pairSingle_pairProj (i : Fin 2) : IsAdjointPair (pairSingle i) (pairProj i) := by
  intro v w
  simp only [pairSingle, pairProj, PiLp.inner_apply, Fin.sum_univ_two, piLpCLM_apply, piLpProj_apply]
  fin_cases i <;> simp
theorem pairProj_comp_pairSingle (i j : Fin 2) : pairProj i ∘L pairSingle j = if i = j then 1 else 0 := by
  ext v : 1
  fin_cases i <;> fin_cases j <;> simp [pairSingle, pairProj]
theorem pairProj_comp_blendedCoeffMap (i : Fin 2) (z : ℂ) : pairProj i ∘L blendedCoeffMap z = blendedCoeff i z • (1 : AmbientSpace →L[ℝ] AmbientSpace) := by
  ext v : 1
  fin_cases i <;> simp [blendedCoeffMap, pairSingle, pairProj, Fin.sum_univ_two]

section
variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus]
theorem isScaledDerivBounded_unitDirectionCoord (i : Fin 2) : IsScaledDerivBounded 0 (unitDirectionCoord i) := by
  fin_cases i
  · exact isScaledDerivBounded_re_div_norm
  · exact isScaledDerivBounded_im_div_norm
theorem isScaledDerivBounded_tanhCoord (i : Fin 2) : IsScaledDerivBounded 0 (tanhCoord i) := by
  fin_cases i
  · exact (Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.1
  · exact (Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.2.1
theorem isScaledDerivBounded_blendedCoeff (i : Fin 2) : IsScaledDerivBounded 0 (blendedCoeff i) := by
  refine isScaledDerivBounded_of_eqOn_cover (O := {z | ‖z‖ < 1 / 2}) (O' := {z | 1 < ‖z‖}) (g := unitDirectionCoord i) (g' := (-(1 / 2) : ℝ) • tanhCoord i)
    ((contDiff_cutoff.contDiffOn.mul (isScaledDerivBounded_unitDirectionCoord i).contDiffOn).sub ((contDiffOn_const.sub contDiff_cutoff.contDiffOn).mul
      ((isScaledDerivBounded_tanhCoord i).contDiffOn.div_const 2))) (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm) (exists_norm_lt_or_one_lt_of_lt_slowWeight (by norm_num)) ?_ ?_ (isScaledDerivBounded_unitDirectionCoord i) ((isScaledDerivBounded_tanhCoord i).smul _)
  · intro z hz
    have hz' : ‖z‖ < 1 / 2 := hz
    simp only [blendedCoeff, cutoff_eq_one_of_norm_le_half hz'.le]; ring
  · intro z hz
    have hz' : 1 < ‖z‖ := hz
    simp only [blendedCoeff, cutoff_eq_zero_of_one_le_norm hz'.le, Pi.smul_apply, smul_eq_mul]; ring
theorem isScaledDerivBounded_blendedCoeffMap : IsScaledDerivBounded 0 blendedCoeffMap := by
  have h : ∀ i, IsScaledDerivBounded 0 (fun z => blendedCoeff i z • pairSingle i) := fun i =>
    isScaledDerivBounded_congr (isScaledDerivBounded_clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (pairSingle i)) (isScaledDerivBounded_blendedCoeff i)) (fun z _ => by simp)
  exact isScaledDerivBounded_congr ((h 0).add (h 1)) (fun z _ => by simp [blendedCoeffMap, Fin.sum_univ_two])
theorem isOrthonormalAnticommuting_and_isCoercive_blendedCoeffMap [Fact GradientTypeCoercive] : IsOrthonormalAnticommuting pairSingle ∧ IsGloballyCoercive conjImaginaryUnit pairSingle blendedCoeffMap := by
  refine (Fact.out : GradientTypeCoercive) AmbientSpace AmbientSpacePair conjImaginaryUnit pairSingle pairProj blendedCoeffMap 1 one_pos isScaledDerivBounded_blendedCoeffMap isAdjointPair_pairSingle_pairProj pairProj_comp_pairSingle ?_ ?_
  · intro ε hε
    refine ⟨0, fun z hz hT _ => ?_⟩
    have hT' : ‖z‖ < 1 / 4 := hT
    have hc : diskCutoff z = 1 := cutoff_eq_one_of_norm_le_half (by linarith)
    have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hs : z.re / ‖z‖ * (z.re / ‖z‖) + z.im / ‖z‖ * (z.im / ‖z‖) - 1 = 0 := by
      field_simp; nlinarith
    rw [pairProj_comp_blendedCoeffMap, pairProj_comp_blendedCoeffMap, smul_smul, smul_smul, ← add_smul, ← sub_smul]
    simp only [blendedCoeff, unitDirectionCoord, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [sub_self, zero_mul, sub_zero, one_mul]
    rw [hs, zero_smul, norm_zero]; exact hε.le
  · intro z hz
    have hz' : 1 < ‖z‖ := hz
    refine ⟨?_, ?_⟩ <;> rw [pairProj_comp_blendedCoeffMap] <;> congr 1 <;> simp [blendedCoeff, tanhCoord, cutoff_eq_zero_of_one_le_norm hz'.le]
end

end OuterWeightedDecay
end MonopoleEquations
