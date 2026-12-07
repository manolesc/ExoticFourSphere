import MonopoleEquations.WeightedAnalysis.SymbolDiagonalSum
import MonopoleEquations.WeightedAnalysis.PairingRatioLogDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricAsymptotics
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fieldDiagonal_zero (hA : FieldComponentProperties) : fieldDiagonal 0 0 0 = 0 := by
  obtain ⟨L, hL⟩ := exists_clm_fieldDiagonal_eq_sum_smul hA; rw [hL]; simp
theorem fieldInfinitesimalAction_zero (hA : FieldComponentProperties) : fieldInfinitesimalAction 0 = 0 := by
  obtain ⟨R, hR⟩ := exists_clm_fieldInfinitesimalAction_eq hA; rw [hR, map_zero]

theorem abs_le_of_eq {x y B : ℝ} (h : x = y) (hb : |y| ≤ B) : |x| ≤ B := h ▸ hb

theorem norm_symbolDiagonalSum_le (hA : FieldComponentProperties) : ∃ K, 0 ≤ K ∧ ∀ (p : Fin 2 → Fin 3 → ℝ) (B : ℝ),
    (∀ j k, |p j k| ≤ B) → ‖symbolDiagonalSum p‖ ≤ K * (6 * B) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_symbolDiagonalSum_le hA
  refine ⟨K, hK0, fun p B h => (hK p).trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
  simp only [Fin.sum_univ_two]
  linarith [h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2]

theorem norm_sub_sub_rotatedModel_le (hA : FieldComponentProperties) (hS : SymbolComplexStructureProperties) : ∃ K, 0 ≤ K ∧ ∀ (r e B : ℝ) (Y : GaugeAlgebra) (a : Fin 2 → ℝ)
    (d n : Fin 2 → Fin 3 → ℝ),
    (∀ j, |r * d j 0 - r * n j 0 - ![-(r * a 1), r * a 0] j * (e - 1)| ≤ B ∧
      |r * d j 1 - r * n j 1 - ![-(r * a 1), r * a 0] j * (-(1 / 10))| ≤ B ∧
      |r * d j 2 - r * n j 2 - ![-(r * a 1), r * a 0] j * (-(1 / 2))| ≤ B) →
    ‖r • ∑ j, symbol j ∘L (fieldInfinitesimalAction (a j • Y) + fieldDiagonal (d j 0) (d j 1) (d j 2)) -
      r • ∑ j, symbol j ∘L fieldDiagonal (n j 0) (n j 1) (n j 2) -
      symbol 0 ∘L ((-(r * a 1)) • (1 : FieldSpace →L[ℝ] FieldSpace) - (r * a 0) • fieldSymbolComplexStructure) ∘L
        (fieldDiagonal (e - 1) (-(1 / 10)) (-(1 / 2)) + fieldSymbolComplexStructure ∘L fieldInfinitesimalAction Y)‖ ≤ K * (6 * B) := by
  obtain ⟨K, hK0, hK⟩ := norm_symbolDiagonalSum_le hA
  refine ⟨K, hK0, fun r e B Y a d n h => ?_⟩
  rw [symbol_sum_sub_eq_symbolDiagonalSum hA hS]
  refine hK _ B fun j k => ?_
  fin_cases k
  · exact (h j).1
  · exact (h j).2.1
  · exact (h j).2.2

theorem norm_sub_rotatedModel_le (hA : FieldComponentProperties) (hS : SymbolComplexStructureProperties) : ∃ K, 0 ≤ K ∧ ∀ (r e B : ℝ) (Y : GaugeAlgebra) (a : Fin 2 → ℝ)
    (d : Fin 2 → Fin 3 → ℝ),
    (∀ j, |r * d j 0 - ![-(r * a 1), r * a 0] j * (e - 1)| ≤ B ∧
      |r * d j 1 - ![-(r * a 1), r * a 0] j * (-(1 / 10))| ≤ B ∧
      |r * d j 2 - ![-(r * a 1), r * a 0] j * (-(1 / 2))| ≤ B) →
    ‖r • ∑ j, symbol j ∘L (fieldInfinitesimalAction (a j • Y) + fieldDiagonal (d j 0) (d j 1) (d j 2)) -
      symbol 0 ∘L ((-(r * a 1)) • (1 : FieldSpace →L[ℝ] FieldSpace) - (r * a 0) • fieldSymbolComplexStructure) ∘L
        (fieldDiagonal (e - 1) (-(1 / 10)) (-(1 / 2)) + fieldSymbolComplexStructure ∘L fieldInfinitesimalAction Y)‖ ≤ K * (6 * B) := by
  obtain ⟨K, hK0, hK⟩ := norm_sub_sub_rotatedModel_le hA hS
  refine ⟨K, hK0, fun r e B Y a d h => ?_⟩
  have h2 := hK r e B Y a d (fun _ _ => 0) (fun j => by simpa using h j)
  have hz : r • ∑ j : Fin 2, symbol j ∘L fieldDiagonal ((fun _ _ => (0 : ℝ)) j 0) ((fun _ _ => (0 : ℝ)) j 1)
      ((fun _ _ => (0 : ℝ)) j 2) = 0 := by simp [fieldDiagonal_zero hA]
  rwa [hz, sub_zero] at h2

theorem norm_sub_le_div_slowWeight_outsideUnitDisk (hG : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hM : WeightProperties) (hA : FieldComponentProperties) (hZ : InterpolatedMetricFamilyProperties) (hSd : SeedReferenceProperties)
    {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : ∃ C, ∀ z ∈ originComplement, z ∈ outsideUnitDisk →
    ‖D.symmetricModelPart s z - D.massTerm‖ ≤ C / slowWeight z ∧ ‖D.conjugatedZerothOrderPart s z - D.modelCoefficient s z‖ ≤ C / slowWeight z := by
  obtain ⟨K, hK0, hK⟩ := norm_symbolDiagonalSum_le hA
  obtain ⟨Cr, hCr0, hCr⟩ := exists_lengthScale_mul_logWeightDeriv_slowWeight_le hG hT
  have hτ := tauAt_mem_Icc hM hD s
  refine ⟨K * (6 * (2 * Cr)), fun z hz hF => ?_⟩
  have h1 : 1 < ‖z‖ := hF
  have hchi : diskCutoff z = 0 := (hG.2.1 z).2.2.2 h1.le
  have hell : lengthScale z = 1 := lengthScale_eq_one_of_one_lt_norm hG h1
  have hr := slowWeight_pos hG z
  have hu : ∀ j, |logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j)| ≤ Cr / slowWeight z := fun j => by
    have := hCr (D.path.tauAt s) z hz j; rwa [hell, one_mul] at this
  have hAz : D.basePotential s z = fun _ => 0 := by
    have h := (hSd.2.2.2.2.2.1 _ hτ (D.path.exponentsAt s)).2.2 z hz
    funext j; fin_cases j
    · show potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0
      rw [show D.warpedMetricAt s = warpedMetric (D.path.tauAt s) from rfl, show D.referenceConfigurationAt s = referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s) from rfl, h.2.2.1,
        show PlanarFieldEquations.radialCutoff z = 0 from hchi]; simp
    · show potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0
      rw [show D.warpedMetricAt s = warpedMetric (D.path.tauAt s) from rfl, show D.referenceConfigurationAt s = referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s) from rfl, h.2.2.2.1,
        show PlanarFieldEquations.radialCutoff z = 0 from hchi]; simp
  constructor
  · have e : D.symmetricModelPart s z - D.massTerm = symbolDiagonalSum (fun j => ![partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j,
        partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j, partialLogDeriv (modelWeight 0) z j]) := by
      unfold CouplingPath.symmetricModelPart symbolDiagonalSum
      rw [hell, hchi, hAz]
      simp [fieldInfinitesimalAction_zero hA]
    rw [e]
    refine (hK _ (Cr / slowWeight z) fun j k => ?_).trans ?_
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      · rw [partialLogDeriv_modelWeight_of_one_lt_norm hG hM hZ hτ hz h1]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := hu j
        have : 0 ≤ Cr / slowWeight z := div_nonneg hCr0 hr.le
        nlinarith [abs_nonneg (logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j))]
    · rw [show K * (6 * (Cr / slowWeight z)) = K * (6 * Cr) / slowWeight z by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hr.le
  · have e : D.conjugatedZerothOrderPart s z - D.modelCoefficient s z = -symbolDiagonalSum (fun j => ![partialLogDeriv (D.weightedPairingRatio s) z j, partialLogDeriv (D.pairingRatio s) z j,
        partialLogDeriv (D.pairingRatio s) z j]) := by
      unfold CouplingPath.conjugatedZerothOrderPart symbolDiagonalSum
      rw [hell, one_smul, sub_sub_cancel_left]
      simp
    rw [e, norm_neg]
    refine (hK _ (2 * Cr / slowWeight z) fun j k => ?_).trans (le_of_eq (by ring))
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · rw [partialLogDeriv_weightedPairingRatio_of_one_lt_norm hG hZ hM hD s hz h1, abs_mul]
      have := hu j; norm_num; rw [mul_div_assoc]; linarith
    · rw [partialLogDeriv_pairingRatio_of_one_lt_norm hG hZ hM hD s hz h1, abs_mul]
      have := hu j; norm_num; rw [mul_div_assoc]; linarith
    · rw [partialLogDeriv_pairingRatio_of_one_lt_norm hG hZ hM hD s hz h1, abs_mul]
      have := hu j; norm_num; rw [mul_div_assoc]; linarith

end WarpedMetricAsymptotics
end MonopoleEquations
