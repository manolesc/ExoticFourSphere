import MonopoleEquations.WeightedAnalysis.OuterRotatedModelComparison
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricAsymptotics
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem exp_two_lt_eight : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

theorem norm_mul_slowWeight_le_eight (hG : ScaleFunctionsProperties) {z : ℂ} (hz : z ∈ originComplement) (h : ‖z‖ ≤ 1 / 2) : ‖z‖ * slowWeight z ≤ 8 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 (Set.mem_compl_singleton_iff.1 hz)
  have h1 := ((hG.2.2.2.1 z hz).2.2 h).2.2
  have hr := slowWeight_pos hG z
  have h2 : ‖z‖ ≤ Real.exp (2 - slowWeight z) := by
    rw [← Real.exp_log hn]; exact Real.exp_le_exp.2 (by linarith)
  have h3 : slowWeight z ≤ Real.exp (slowWeight z) := by linarith [Real.add_one_le_exp (slowWeight z)]
  calc ‖z‖ * slowWeight z ≤ Real.exp (2 - slowWeight z) * Real.exp (slowWeight z) :=
        mul_le_mul h2 h3 hr.le (Real.exp_pos _).le
    _ = Real.exp 2 := by rw [← Real.exp_add]; ring_nf
    _ ≤ 8 := exp_two_lt_eight.le

theorem norm_sub_le_div_slowWeight_innerDisk (hG : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hM : WeightProperties) (hMT : CoefficientsScaledBoundedEquivariant) (hA : FieldComponentProperties) (hS : SymbolComplexStructureProperties)
    (hZ : InterpolatedMetricFamilyProperties) (hSd : SeedReferenceProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : ∃ C, ∀ z ∈ originComplement, z ∈ innerDisk →
    ‖D.symmetricModelPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (1 / 10) s‖ ≤ C / slowWeight z ∧ ‖D.fiberDirectionPart s z‖ ≤ C / slowWeight z ∧
    ‖D.conjugatedZerothOrderPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (-(1 / 10)) s‖ ≤ C / slowWeight z := by
  obtain ⟨K, hK0, hK⟩ := norm_sub_sub_rotatedModel_le hA hS
  obtain ⟨K', hK0', hK'⟩ := norm_sub_rotatedModel_le hA hS
  obtain ⟨Cr, hCr0, hCr⟩ := exists_lengthScale_mul_logWeightDeriv_slowWeight_le hG hT
  obtain ⟨CW, hCW0, hCW⟩ := exists_abs_logWeightDeriv_fiberWarp_le hZ
  obtain ⟨C1, hC1⟩ := ((hT (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ).2.2.2.1 (-1) _
    (((hT (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ).2.2.2.2.2.2.2.2.2.2.2.1 (-1) _ (hMT D hD).2.2.1).1 s)).2.1
  obtain ⟨C2, hC2⟩ := ((hT (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ).2.2.2.1 (-1) _ ((hMT D hD).2.2.2.2.2.1 s (-1))).2.1
  have hτ := tauAt_mem_Icc hM hD s
  refine ⟨K' * (6 * Cr) + K * (6 * (3 * Cr + 16 * CW)) + |C1| + |C2|, fun z hz hTz => ?_⟩
  have h4 : ‖z‖ < 1 / 4 := hTz
  have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.1 hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hchi : diskCutoff z = 1 := (hG.2.1 z).2.2.1 (by linarith)
  have hell : lengthScale z = ‖z‖ := lengthScale_eq_norm_of_norm_lt hG hz h4
  have hr := slowWeight_pos hG z
  have hrr := norm_mul_slowWeight_le_eight hG hz (by linarith)
  have hu : ∀ j, |‖z‖ * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j)| ≤ Cr / slowWeight z := fun j => by
    have := hCr (D.path.tauAt s) z hz j; rwa [hell] at this
  have hw1 : ∀ j, |‖z‖ * logWeightDeriv (D.path.tauAt s) z 1 (coordDirection j)| ≤ 8 * CW / slowWeight z ∧
      |‖z‖ * logWeightDeriv (D.path.tauAt s) z 2 (coordDirection j)| ≤ 8 * CW / slowWeight z := fun j => by
    obtain ⟨h1, h2⟩ := hCW _ hτ z (by linarith) j
    have hz8 : ‖z‖ ≤ 8 / slowWeight z := by rw [le_div_iff₀ hr]; exact hrr
    have e8 : CW * (8 / slowWeight z) = 8 * CW / slowWeight z := by ring
    simp only [abs_mul, abs_of_pos hn]
    constructor
    · calc ‖z‖ * |logWeightDeriv (D.path.tauAt s) z 1 (coordDirection j)| ≤ 1 * (CW * ‖z‖) :=
            mul_le_mul (by linarith) h1 (abs_nonneg _) zero_le_one
        _ ≤ CW * (8 / slowWeight z) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hz8 hCW0
        _ = _ := e8
    · calc ‖z‖ * |logWeightDeriv (D.path.tauAt s) z 2 (coordDirection j)| ≤ 1 * (CW * ‖z‖) :=
            mul_le_mul (by linarith) h2 (abs_nonneg _) zero_le_one
        _ ≤ CW * (8 / slowWeight z) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hz8 hCW0
        _ = _ := e8
  set Y := torusVector (D.path.exponentsAt s) with hY
  set a : Fin 2 → ℝ := ![z.im / ‖z‖ ^ 2, -(z.re / ‖z‖ ^ 2)] with ha
  have hAz : D.basePotential s z = fun j => a j • Y := by
    have h := (hSd.2.2.2.2.2.1 _ hτ (D.path.exponentsAt s)).2.2 z hz
    funext j; fin_cases j
    · show potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = _
      rw [show D.warpedMetricAt s = warpedMetric (D.path.tauAt s) from rfl, show D.referenceConfigurationAt s = referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s) from rfl, h.2.2.1,
        show PlanarFieldEquations.radialCutoff z = 1 from hchi, one_mul]; rfl
    · show potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = _
      rw [show D.warpedMetricAt s = warpedMetric (D.path.tauAt s) from rfl, show D.referenceConfigurationAt s = referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s) from rfl, h.2.2.2.1,
        show PlanarFieldEquations.radialCutoff z = 1 from hchi, one_mul]; rfl
  have c1 : -(‖z‖ * a 1) = z.re / ‖z‖ := by
    simp only [ha, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]; field_simp
  have c2 : ‖z‖ * a 0 = z.im / ‖z‖ := by
    simp only [ha, Matrix.cons_val_zero]; field_simp
  have hrot : angularRotation fieldSymbolComplexStructure z = (-(‖z‖ * a 1)) • (1 : FieldSpace →L[ℝ] FieldSpace) - (‖z‖ * a 0) • fieldSymbolComplexStructure := by
    rw [c1, c2]; rfl
  have hx : ∀ j, ![-(‖z‖ * a 1), ‖z‖ * a 0] j = ‖z‖ * logWeightDeriv (D.path.tauAt s) z 3 (coordDirection j) := by
    intro j; rw [c1, c2, logWeightDeriv_three hz0, norm_mul_fderivLogNorm_coordDirection hz0 j]; fin_cases j <;> rfl
  have hBs : D.symmetricModelPart s z = ‖z‖ • ∑ j, symbol j ∘L (fieldInfinitesimalAction (a j • Y) + fieldDiagonal (partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j)
      (partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (partialLogDeriv (modelWeight 0) z j)) := by
    unfold CouplingPath.symmetricModelPart
    rw [hell, hchi, hAz]
    simp only [sub_self, mul_zero, zero_smul, add_zero]
  have hCnn : 0 ≤ K * (6 * (3 * Cr + 16 * CW)) := by positivity
  have hCnn' : 0 ≤ K' * (6 * Cr) := by positivity
  have hC1' : ‖D.remainderPart s z‖ ≤ |C1| / slowWeight z := by
    have := hC1 z hz
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at this
    exact this.trans (div_le_div_of_nonneg_right (le_abs_self _) hr.le)
  have hC2' : ‖D.fiberDirectionPart s z‖ ≤ |C2| / slowWeight z := by
    have := hC2 z hz
    rw [hchi, one_smul, Real.rpow_neg_one, ← div_eq_mul_inv] at this
    exact this.trans (div_le_div_of_nonneg_right (le_abs_self _) hr.le)
  have hu2 : ∀ j, |1 / 2 * (‖z‖ * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j))| ≤ Cr / slowWeight z := fun j => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hu j, abs_nonneg (‖z‖ * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j))]
  refine ⟨?_, ?_, ?_⟩
  · have hent0 : ∀ j, |‖z‖ * partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j -
          ![-(‖z‖ * a 1), ‖z‖ * a 0] j * (1 / 10 - 1)| ≤ Cr / slowWeight z ∧
        |‖z‖ * partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j - ![-(‖z‖ * a 1), ‖z‖ * a 0] j * (-(1 / 10))| ≤ Cr / slowWeight z ∧
        |‖z‖ * partialLogDeriv (modelWeight 0) z j - ![-(‖z‖ * a 1), ‖z‖ * a 0] j * (-(1 / 2))| ≤ Cr / slowWeight z := by
      intro j
      rw [hx j, partialLogDeriv_modelWeight_of_norm_lt hG hM hZ hτ hz h4, partialLogDeriv_modelWeight_of_norm_lt hG hM hZ hτ hz h4, partialLogDeriv_modelWeight_of_norm_lt hG hM hZ hτ hz h4]
      exact ⟨abs_le_of_eq (by ring) (hu2 j), abs_le_of_eq (by ring) (hu2 j), abs_le_of_eq (by ring) (hu2 j)⟩
    have hb := hK' ‖z‖ (1 / 10) (Cr / slowWeight z) Y a (fun j => ![partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j,
      partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j, partialLogDeriv (modelWeight 0) z j]) hent0
    calc ‖D.symmetricModelPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (1 / 10) s‖ = ‖‖z‖ • ∑ j, symbol j ∘L (fieldInfinitesimalAction (a j • Y) +
          fieldDiagonal (partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (partialLogDeriv (modelWeight 0) z j)) -
          symbol 0 ∘L ((-(‖z‖ * a 1)) • (1 : FieldSpace →L[ℝ] FieldSpace) - (‖z‖ * a 0) • fieldSymbolComplexStructure) ∘L
            (fieldDiagonal (1 / 10 - 1) (-(1 / 10)) (-(1 / 2)) + fieldSymbolComplexStructure ∘L fieldInfinitesimalAction Y)‖ := by
          rw [hBs, hrot]; rfl
      _ ≤ K' * (6 * (Cr / slowWeight z)) := hb
      _ = K' * (6 * Cr) / slowWeight z := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [abs_nonneg C1, abs_nonneg C2]) hr.le
  · exact hC2'.trans (div_le_div_of_nonneg_right (by linarith [abs_nonneg C1, abs_nonneg C2]) hr.le)
  · have hv : ∀ j, |5 / 2 * (‖z‖ * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j)) - ‖z‖ * logWeightDeriv (D.path.tauAt s) z 1 (coordDirection j) +
        ‖z‖ * logWeightDeriv (D.path.tauAt s) z 2 (coordDirection j)| ≤ (3 * Cr + 16 * CW) / slowWeight z := fun j => by
      obtain ⟨a1, a2⟩ := abs_le.1 (hu j)
      obtain ⟨b1, b2⟩ := abs_le.1 (hw1 j).1
      obtain ⟨c1', c2'⟩ := abs_le.1 (hw1 j).2
      have e : (3 * Cr + 16 * CW) / slowWeight z = 3 * (Cr / slowWeight z) + 2 * (8 * CW / slowWeight z) := by ring
      have : 0 ≤ Cr / slowWeight z := div_nonneg hCr0 hr.le
      rw [e, abs_le]; constructor <;> linarith
    have hent1 : ∀ j, |‖z‖ * partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j - ‖z‖ * partialLogDeriv (D.weightedPairingRatio s) z j -
          ![-(‖z‖ * a 1), ‖z‖ * a 0] j * (-(1 / 10) - 1)| ≤ (3 * Cr + 16 * CW) / slowWeight z ∧
        |‖z‖ * partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j - ‖z‖ * partialLogDeriv (D.pairingRatio s) z j -
          ![-(‖z‖ * a 1), ‖z‖ * a 0] j * (-(1 / 10))| ≤ (3 * Cr + 16 * CW) / slowWeight z ∧
        |‖z‖ * partialLogDeriv (modelWeight 0) z j - ‖z‖ * partialLogDeriv (D.pairingRatio s) z j -
          ![-(‖z‖ * a 1), ‖z‖ * a 0] j * (-(1 / 2))| ≤ (3 * Cr + 16 * CW) / slowWeight z := by
      intro j
      rw [hx j, partialLogDeriv_modelWeight_of_norm_lt hG hM hZ hτ hz h4, partialLogDeriv_modelWeight_of_norm_lt hG hM hZ hτ hz h4, partialLogDeriv_modelWeight_of_norm_lt hG hM hZ hτ hz h4,
        partialLogDeriv_weightedPairingRatio_of_norm_lt hG hZ hM hD s hz h4, partialLogDeriv_pairingRatio hG hZ hM hD s hz]
      exact ⟨abs_le_of_eq (by ring) (hv j), abs_le_of_eq (by ring) (hv j), abs_le_of_eq (by ring) (hv j)⟩
    have hb := hK ‖z‖ (-(1 / 10)) ((3 * Cr + 16 * CW) / slowWeight z) Y a
      (fun j => ![partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j, partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j, partialLogDeriv (modelWeight 0) z j])
      (fun j => ![partialLogDeriv (D.weightedPairingRatio s) z j, partialLogDeriv (D.pairingRatio s) z j, partialLogDeriv (D.pairingRatio s) z j]) hent1
    calc ‖D.conjugatedZerothOrderPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (-(1 / 10)) s‖ = ‖(‖z‖ • ∑ j, symbol j ∘L (fieldInfinitesimalAction (a j • Y) +
          fieldDiagonal (partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (partialLogDeriv (modelWeight 0) z j)) -
          ‖z‖ • ∑ j, symbol j ∘L fieldDiagonal (partialLogDeriv (D.weightedPairingRatio s) z j) (partialLogDeriv (D.pairingRatio s) z j) (partialLogDeriv (D.pairingRatio s) z j) -
          symbol 0 ∘L ((-(‖z‖ * a 1)) • (1 : FieldSpace →L[ℝ] FieldSpace) - (‖z‖ * a 0) • fieldSymbolComplexStructure) ∘L
            (fieldDiagonal (-(1 / 10) - 1) (-(1 / 10)) (-(1 / 2)) + fieldSymbolComplexStructure ∘L fieldInfinitesimalAction Y)) + D.fiberDirectionPart s z + D.remainderPart s z‖ := by
          congr 1
          unfold CouplingPath.conjugatedZerothOrderPart CouplingPath.modelCoefficient CouplingPath.cylinderModel
          rw [hBs, hell, hrot]
          abel
      _ ≤ ‖‖z‖ • ∑ j, symbol j ∘L (fieldInfinitesimalAction (a j • Y) +
          fieldDiagonal (partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (partialLogDeriv (modelWeight 0) z j)) -
          ‖z‖ • ∑ j, symbol j ∘L fieldDiagonal (partialLogDeriv (D.weightedPairingRatio s) z j) (partialLogDeriv (D.pairingRatio s) z j) (partialLogDeriv (D.pairingRatio s) z j) -
          symbol 0 ∘L ((-(‖z‖ * a 1)) • (1 : FieldSpace →L[ℝ] FieldSpace) - (‖z‖ * a 0) • fieldSymbolComplexStructure) ∘L
            (fieldDiagonal (-(1 / 10) - 1) (-(1 / 10)) (-(1 / 2)) + fieldSymbolComplexStructure ∘L fieldInfinitesimalAction Y)‖ + ‖D.fiberDirectionPart s z‖ + ‖D.remainderPart s z‖ :=
          norm_add₃_le
      _ ≤ K * (6 * ((3 * Cr + 16 * CW) / slowWeight z)) + |C2| / slowWeight z + |C1| / slowWeight z :=
          add_le_add (add_le_add hb hC2') hC1'
      _ = (K * (6 * (3 * Cr + 16 * CW)) + |C2| + |C1|) / slowWeight z := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hr.le

end WarpedMetricAsymptotics
end MonopoleEquations
