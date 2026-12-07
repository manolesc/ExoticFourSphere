import MonopoleEquations.WeightedAnalysis.SymmetricModelPartBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
@[simp] theorem mkDeformationCLM_fst_fst (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).fst.fst = m x := rfl
@[simp] theorem mkDeformationCLM_fst_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkDeformationCLM m y φ x).fst.snd k = y k x := rfl
@[simp] theorem mkDeformationCLM_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).snd = φ x := rfl
end
theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ k, u.fst.snd k = v.fst.snd k)
    (h2 : u.snd = v.snd) : u = v :=
  WithLp.ofLp_injective _ (Prod.ext (WithLp.ofLp_injective _ (Prod.ext h0 (PiLp.ext h1))) h2)

def slotMapZeroPosNegNeg : FieldSpace →L[ℝ] DeformationTarget := mkDeformationCLM (-connectionComponent 0) ![connectionComponent 1, -connectionComponent 2, -connectionComponent 3] 0
def slotMapTwoNegPosNeg : FieldSpace →L[ℝ] DeformationTarget := mkDeformationCLM (-connectionComponent 2) ![-connectionComponent 3, connectionComponent 0, -connectionComponent 1] 0
def slotMapZeroNegNegPos : FieldSpace →L[ℝ] DeformationTarget := mkDeformationCLM (-connectionComponent 0) ![-connectionComponent 1, -connectionComponent 2, connectionComponent 3] 0
def slotMapTwoPosPosPos : FieldSpace →L[ℝ] DeformationTarget := mkDeformationCLM (-connectionComponent 2) ![connectionComponent 3, connectionComponent 0, connectionComponent 1] 0
def bracketSlotMapOneWithSpinorFirstUnit : FieldSpace →L[ℝ] DeformationTarget := mkDeformationCLM (-(InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 1)) ![-(InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 0), -(InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 3), InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 2]
  (-(imaginaryUnitAction 0 ∘L infinitesimalRepresentation diagonalBasisSum ∘L spinorComponent))
def bracketSlotMapThreeWithSpinorThirdUnit : FieldSpace →L[ℝ] DeformationTarget := mkDeformationCLM (-(InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 3)) ![-(InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 2), InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 1, -(InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 0)]
  (-(imaginaryUnitAction 2 ∘L infinitesimalRepresentation diagonalBasisSum ∘L spinorComponent))

theorem fiberDirectionPart_eq [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    D.fiberDirectionPart s z = (lengthScale z / 2 * derivAlongReal (logFirstFiberWarp (D.warpedMetricAt s)) z) • slotMapZeroPosNegNeg + (lengthScale z / 2 * derivAlongImag (logFirstFiberWarp (D.warpedMetricAt s)) z) • slotMapTwoNegPosNeg +
      (lengthScale z / 2 * derivAlongReal (logSecondFiberWarp (D.warpedMetricAt s)) z) • slotMapZeroNegNegPos + (lengthScale z / 2 * derivAlongImag (logSecondFiberWarp (D.warpedMetricAt s)) z) • slotMapTwoPosPosPos +
      (lengthScale z ^ D.coneExponentAt s * ((1 - diskCutoff z) * Real.tanh z.re / 2)) • bracketSlotMapOneWithSpinorFirstUnit +
      (lengthScale z ^ D.coneExponentAt s * ((1 - diskCutoff z) * Real.tanh z.im / 2)) • bracketSlotMapThreeWithSpinorThirdUnit := by
  obtain ⟨-, -, h1, h3⟩ := referenceConfiguration_components_warpedMetric (tauAt_mem_Icc_and_coneExponentAt_bounds hD s).1 (D.path.exponentsAt s) hz
  have e1 : firstFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum := h1
  have e3 : secondFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum := h3
  simp only [CouplingPath.fiberDirectionPart]
  rw [e1, e3]
  ext u : 1
  refine deformationTarget_ext ?_ (fun k => ?_) ?_
  · simp [slotMapZeroPosNegNeg, slotMapTwoNegPosNeg, slotMapZeroNegNegPos, slotMapTwoPosPosPos, bracketSlotMapOneWithSpinorFirstUnit, bracketSlotMapThreeWithSpinorThirdUnit]
    module
  · fin_cases k <;> simp [slotMapZeroPosNegNeg, slotMapTwoNegPosNeg, slotMapZeroNegNegPos, slotMapTwoPosPosPos, bracketSlotMapOneWithSpinorFirstUnit, bracketSlotMapThreeWithSpinorThirdUnit] <;> module
  · simp [slotMapZeroPosNegNeg, slotMapTwoNegPosNeg, slotMapZeroNegNegPos, slotMapTwoPosPosPos, bracketSlotMapOneWithSpinorFirstUnit, bracketSlotMapThreeWithSpinorThirdUnit]
    module
end ModelOperatorWeights
end MonopoleEquations
