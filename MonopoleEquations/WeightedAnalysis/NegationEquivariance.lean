import MonopoleEquations.WeightedAnalysis.DeformationNegationSymmetry
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.NegationEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fderiv_neg_apply_of_even {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ∀ x, f (-x) = f x)
    (z v : ℂ) : fderiv ℝ f (-z) v = -fderiv ℝ f z v := by
  have h := (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).comp_right_fderiv (f := f) (x := -z)
  have hc : f ∘ (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ) = f := funext fun x => hf x
  rw [hc] at h
  rw [h]; simp

theorem partialLogDeriv_neg_of_even {f : ℂ → ℝ} (hf : ∀ x, f (-x) = f x) (z : ℂ) (j : Fin 2) : partialLogDeriv f (-z) j = -partialLogDeriv f z j := by
  simp only [partialLogDeriv, fderiv_neg_apply_of_even hf, hf]; ring
theorem derivAlongReal_neg_of_even {f : ℂ → ℝ} (hf : ∀ x, f (-x) = f x) (z : ℂ) : derivAlongReal f (-z) = -derivAlongReal f z := fderiv_neg_apply_of_even hf z 1
theorem derivAlongImag_neg_of_even {f : ℂ → ℝ} (hf : ∀ x, f (-x) = f x) (z : ℂ) : derivAlongImag f (-z) = -derivAlongImag f z := fderiv_neg_apply_of_even hf z _

theorem anticommutesWithFieldNegation_fieldDiagonal_of_eq_neg (hF : FieldComponentProperties) {a b c a' b' c' : ℝ} (h1 : a' = -a) (h2 : b' = -b) (h3 : c' = -c) :
    AnticommutesWithFieldNegation (fieldDiagonal a b c) (fieldDiagonal a' b' c') := by subst h1 h2 h3; exact anticommutesWithFieldNegation_fieldDiagonal_neg hF a b c

section
variable [Fact ScaleFunctionsProperties] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FrameChangeActionProperties]

theorem lengthScale_neg (z : ℂ) : lengthScale (-z) = lengthScale z := by
  obtain ⟨-, -, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact (h z).2.2.2.2.1
theorem cutoff_neg (z : ℂ) : WeightedPuncturedPlane.diskCutoff (-z) = WeightedPuncturedPlane.diskCutoff z := by
  obtain ⟨-, -, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact (h z).2.2.2.1
theorem modelWeight_neg (a : ℝ) (x : ℂ) : modelWeight a (-x) = modelWeight a x := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : WeightProperties); exact (h x).2.2.2.2.2.2.2 a

variable (D : CouplingPath) (hD : D.IsAdmissible)
include hD

theorem tauAt_mem_Icc (s : ℝ) : D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, h3, -⟩ := h D hD
  exact (h3 s).1
theorem weights_warps_neg (s : ℝ) (x : ℂ) : D.baseConnectionWeight s (-x) = D.baseConnectionWeight s x ∧ D.fiberConnectionWeight s (-x) = D.fiberConnectionWeight s x ∧ D.spinorWeight s (-x) = D.spinorWeight s x ∧
    D.weightedPairingRatio s (-x) = D.weightedPairingRatio s x ∧ D.pairingRatio s (-x) = D.pairingRatio s x ∧
    (D.warpedMetricAt s).logConformalFactor (-x) = (D.warpedMetricAt s).logConformalFactor x ∧ (D.warpedMetricAt s).firstFiberWarp (-x) = (D.warpedMetricAt s).firstFiberWarp x ∧ (D.warpedMetricAt s).secondFiberWarp (-x) = (D.warpedMetricAt s).secondFiberWarp x := by
  obtain ⟨-, -, -, -, -, -, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := h D hD
  obtain ⟨hwa, hwh, hwf, -, -, -, hN, hN', hσ, hP, hQ, -⟩ := hev s x
  exact ⟨hwa, hwh, hwf, hN, hN', hσ, hP, hQ⟩

theorem basePotential_eq_neg_gaugeNegationSymmetry_neg (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) (j : Fin 2) : D.basePotential s z j = -gaugeNegationSymmetry (D.basePotential s (-z) j) := by
  obtain ⟨-, -, -, -, -, hc, -⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htor, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hz' : -z ∈ originComplement := neg_ne_zero.mpr hz
  obtain ⟨-, -, hAt, hAh, -⟩ := (hc _ (tauAt_mem_Icc D hD s) (D.path.exponentsAt s)).2.2 z hz
  obtain ⟨-, -, hAt', hAh', -⟩ := (hc _ (tauAt_mem_Icc D hD s) (D.path.exponentsAt s)).2.2 (-z) hz'
  have hch : PlanarFieldEquations.radialCutoff (-z) = PlanarFieldEquations.radialCutoff z := cutoff_neg z
  fin_cases j
  · show potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = -gaugeNegationSymmetry (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z))
    rw [show D.warpedMetricAt s = warpedMetric (D.path.tauAt s) from rfl, show D.referenceConfigurationAt s = referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s) from rfl, hAt, hAt',
      map_smul, show gaugeNegationSymmetry (torusVector (D.path.exponentsAt s)) = torusVector (D.path.exponentsAt s) from htor _, hch, norm_neg, Complex.neg_im, ← neg_smul]
    congr 1; ring
  · show potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = -gaugeNegationSymmetry (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z))
    rw [show D.warpedMetricAt s = warpedMetric (D.path.tauAt s) from rfl, show D.referenceConfigurationAt s = referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s) from rfl, hAh, hAh',
      map_smul, show gaugeNegationSymmetry (torusVector (D.path.exponentsAt s)) = torusVector (D.path.exponentsAt s) from htor _, hch, norm_neg, Complex.neg_re, ← neg_smul]
    congr 1; ring

theorem fiberPotentials_odd (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) : firstFiberPotential (D.referenceConfigurationAt s) (-z) = -firstFiberPotential (D.referenceConfigurationAt s) z ∧ gaugeNegationSymmetry (firstFiberPotential (D.referenceConfigurationAt s) z) = -firstFiberPotential (D.referenceConfigurationAt s) z ∧
    secondFiberPotential (D.referenceConfigurationAt s) (-z) = -secondFiberPotential (D.referenceConfigurationAt s) z ∧ gaugeNegationSymmetry (secondFiberPotential (D.referenceConfigurationAt s) z) = -secondFiberPotential (D.referenceConfigurationAt s) z := by
  obtain ⟨-, -, -, -, -, hc, -⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, heS, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hz' : -z ∈ originComplement := neg_ne_zero.mpr hz
  obtain ⟨-, -, -, -, ha1, ha3, -⟩ := (hc _ (tauAt_mem_Icc D hD s) (D.path.exponentsAt s)).2.2 z hz
  obtain ⟨-, -, -, -, ha1', ha3', -⟩ := (hc _ (tauAt_mem_Icc D hD s) (D.path.exponentsAt s)).2.2 (-z) hz'
  have hch : PlanarFieldEquations.radialCutoff (-z) = PlanarFieldEquations.radialCutoff z := cutoff_neg z
  have hs : gaugeNegationSymmetry diagonalBasisSum = -diagonalBasisSum := heS
  rw [show D.referenceConfigurationAt s = referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s) from rfl, ha1, ha1', ha3, ha3', map_smul, map_smul, hs, hch,
    Complex.neg_re, Complex.neg_im, Real.tanh_neg, Real.tanh_neg, smul_neg, smul_neg, ← neg_smul, ← neg_smul]
  refine ⟨?_, rfl, ?_, rfl⟩ <;> congr 1 <;> ring

theorem intertwinesNegationSymmetries_symmetricModelPart (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) : IntertwinesNegationSymmetries (D.symmetricModelPart s z) (D.symmetricModelPart s (-z)) := by
  have hF : FieldComponentProperties := Fact.out
  have hS : SymbolComplexStructureProperties := Fact.out
  obtain ⟨-, -, hM, -⟩ := (Fact.out : MassTermProperties) D hD
  have hM' : IntertwinesNegationSymmetries D.massTerm D.massTerm := hM
  unfold CouplingPath.symmetricModelPart
  rw [lengthScale_neg, cutoff_neg]
  exact IntertwinesNegationSymmetries.add (IntertwinesNegationSymmetries.smul _ (IntertwinesNegationSymmetries.sum_fin_two fun j => intertwinesNegationSymmetries_symbol_comp hS j (AnticommutesWithFieldNegation.add (anticommutesWithFieldNegation_fieldInfinitesimalAction hF hS (basePotential_eq_neg_gaugeNegationSymmetry_neg D hD s hz j))
    (anticommutesWithFieldNegation_fieldDiagonal_of_eq_neg hF (partialLogDeriv_neg_of_even (modelWeight_neg _) z j) (partialLogDeriv_neg_of_even (modelWeight_neg _) z j) (partialLogDeriv_neg_of_even (modelWeight_neg _) z j)))))
    (IntertwinesNegationSymmetries.smul _ hM')

theorem intertwinesNegationSymmetries_fiberDirectionPart (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) : IntertwinesNegationSymmetries (D.fiberDirectionPart s z) (D.fiberDirectionPart s (-z)) := by
  have hF : FieldComponentProperties := Fact.out
  have hS : SymbolComplexStructureProperties := Fact.out
  have hlP : ∀ x, logFirstFiberWarp (D.warpedMetricAt s) (-x) = logFirstFiberWarp (D.warpedMetricAt s) x := fun x => by simp only [logFirstFiberWarp, (weights_warps_neg D hD s x).2.2.2.2.2.2.1]
  have hlQ : ∀ x, logSecondFiberWarp (D.warpedMetricAt s) (-x) = logSecondFiberWarp (D.warpedMetricAt s) x := fun x => by simp only [logSecondFiberWarp, (weights_warps_neg D hD s x).2.2.2.2.2.2.2]
  obtain ⟨h1, h1', h3, h3'⟩ := fiberPotentials_odd D hD s hz
  rw [fiberDirectionPart_eq_deformationPerturbationForm, fiberDirectionPart_eq_deformationPerturbationForm, derivAlongReal_neg_of_even hlP, derivAlongImag_neg_of_even hlP, derivAlongReal_neg_of_even hlQ, derivAlongImag_neg_of_even hlQ, lengthScale_neg, h1, h3]
  exact intertwines_deformationPerturbationForm_neg hF hS _ _ _ _ _ _ h1' h3'

theorem intertwinesNegationSymmetries_remainderPart (s : ℝ) (z : ℂ) : IntertwinesNegationSymmetries (D.remainderPart s z) (D.remainderPart s (-z)) := by
  have hF : FieldComponentProperties := Fact.out
  have hS : SymbolComplexStructureProperties := Fact.out
  unfold CouplingPath.remainderPart
  rw [lengthScale_neg]
  refine IntertwinesNegationSymmetries.smul _ (IntertwinesNegationSymmetries.sum_fin_two fun j => intertwinesNegationSymmetries_symbol_comp hS j (anticommutesWithFieldNegation_fieldDiagonal_of_eq_neg hF (partialLogDeriv_neg_of_even ?_ z j) (partialLogDeriv_neg_of_even ?_ z j) (partialLogDeriv_neg_of_even ?_ z j)))
  all_goals
    intro x
    obtain ⟨hwa, hwh, hwf, -, -, hσ, hP, hQ⟩ := weights_warps_neg D hD s x
    simp only [WarpedMetric.fiberWarpProduct, hwa, hwh, hwf, hσ, hP, hQ, modelWeight_neg]

theorem intertwinesNegationSymmetries_conjugatedZerothOrderPart (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) : IntertwinesNegationSymmetries (D.conjugatedZerothOrderPart s z) (D.conjugatedZerothOrderPart s (-z)) := by
  have hF : FieldComponentProperties := Fact.out
  have hS : SymbolComplexStructureProperties := Fact.out
  have hN : ∀ x, D.weightedPairingRatio s (-x) = D.weightedPairingRatio s x := fun x => (weights_warps_neg D hD s x).2.2.2.1
  have hN' : ∀ x, D.pairingRatio s (-x) = D.pairingRatio s x := fun x => (weights_warps_neg D hD s x).2.2.2.2.1
  unfold CouplingPath.conjugatedZerothOrderPart CouplingPath.modelCoefficient
  rw [lengthScale_neg]
  exact IntertwinesNegationSymmetries.sub (((intertwinesNegationSymmetries_symmetricModelPart D hD s hz).add (intertwinesNegationSymmetries_fiberDirectionPart D hD s hz)).add (intertwinesNegationSymmetries_remainderPart D hD s z))
    (IntertwinesNegationSymmetries.smul _ (IntertwinesNegationSymmetries.sum_fin_two fun j => intertwinesNegationSymmetries_symbol_comp hS j
      (anticommutesWithFieldNegation_fieldDiagonal_of_eq_neg hF (partialLogDeriv_neg_of_even hN z j) (partialLogDeriv_neg_of_even hN' z j) (partialLogDeriv_neg_of_even hN' z j))))

end
end MonopoleEquations.NegationEquivariance

namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath NegationEquivariance

theorem deformationParts_intertwine_negationSymmetries [Fact ScaleFunctionsProperties] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FrameChangeActionProperties]
    (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) : ∀ s, ∀ z ∈ WeightedPuncturedPlane.originComplement, D.symmetricModelPart s z ∘L ModelDeformationComplex.fieldNegationSymmetry = ModelDeformationComplex.deformationNegationSymmetry ∘L D.symmetricModelPart s (-z) ∧
      D.fiberDirectionPart s z ∘L ModelDeformationComplex.fieldNegationSymmetry = ModelDeformationComplex.deformationNegationSymmetry ∘L D.fiberDirectionPart s (-z) ∧ D.remainderPart s z ∘L ModelDeformationComplex.fieldNegationSymmetry = ModelDeformationComplex.deformationNegationSymmetry ∘L D.remainderPart s (-z) ∧
      D.conjugatedZerothOrderPart s z ∘L ModelDeformationComplex.fieldNegationSymmetry = ModelDeformationComplex.deformationNegationSymmetry ∘L D.conjugatedZerothOrderPart s (-z) :=
  fun s _ hz => ⟨intertwinesNegationSymmetries_symmetricModelPart D hD s hz, intertwinesNegationSymmetries_fiberDirectionPart D hD s hz, intertwinesNegationSymmetries_remainderPart D hD s _, intertwinesNegationSymmetries_conjugatedZerothOrderPart D hD s hz⟩

end MonopoleEquations
