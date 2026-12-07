import MonopoleEquations.WeightedAnalysis.ScaledConfigurationDiagonals
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem derivAlongReal_add {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (f + g) z = derivAlongReal f z + derivAlongReal g z := by
  simp [derivAlongReal, fderiv_add hf hg]
theorem derivAlongImag_add {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongImag (f + g) z = derivAlongImag f z + derivAlongImag g z := by
  simp [derivAlongImag, fderiv_add hf hg]
end

theorem potentialRe_add (m : WarpedMetric) (c v : ℂ → FieldSpace) : potentialRe m (c + v) = potentialRe m c + potentialRe m v := by
  funext z; simp [potentialRe, smul_add]
theorem potentialIm_add (m : WarpedMetric) (c v : ℂ → FieldSpace) : potentialIm m (c + v) = potentialIm m c + potentialIm m v := by
  funext z; simp [potentialIm, smul_add]
theorem firstFiberPotential_add (c v : ℂ → FieldSpace) : firstFiberPotential (c + v) = firstFiberPotential c + firstFiberPotential v := by
  funext z; simp [firstFiberPotential]
theorem secondFiberPotential_add (c v : ℂ → FieldSpace) : secondFiberPotential (c + v) = secondFiberPotential c + secondFiberPotential v := by
  funext z; simp [secondFiberPotential]
theorem spinorField_add (c v : ℂ → FieldSpace) : spinorField (c + v) = spinorField c + spinorField v := by
  funext z; simp [spinorField]

theorem differentiableAt_fst_apply {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) (i : Fin 4) :
    DifferentiableAt ℝ (fun x => (v x).fst i) z := (connectionComponent i).differentiableAt.comp z hv
theorem differentiableAt_snd_apply {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (fun x => (v x).snd) z := spinorComponent.differentiableAt.comp z hv
theorem differentiableAt_potentialRe {m : WarpedMetric} {v : ℂ → FieldSpace} {z : ℂ} (hσ : DifferentiableAt ℝ m.logConformalFactor z) (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (potentialRe m v) z := (Real.differentiableAt_exp.comp z hσ).smul (differentiableAt_fst_apply hv 0)
theorem differentiableAt_potentialIm {m : WarpedMetric} {v : ℂ → FieldSpace} {z : ℂ} (hσ : DifferentiableAt ℝ m.logConformalFactor z) (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (potentialIm m v) z := (Real.differentiableAt_exp.comp z hσ).smul (differentiableAt_fst_apply hv 2)

theorem adjointCovDerivRe_add (m : WarpedMetric) (c : ℂ → FieldSpace) {f g : ℂ → GaugeAlgebra} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : adjointCovDerivRe m c (f + g) z = adjointCovDerivRe m c f z + adjointCovDerivRe m c g z := by
  simp only [adjointCovDerivRe, derivAlongReal_add hf hg, Pi.add_apply, map_add]; abel
theorem adjointCovDerivIm_add (m : WarpedMetric) (c : ℂ → FieldSpace) {f g : ℂ → GaugeAlgebra} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : adjointCovDerivIm m c (f + g) z = adjointCovDerivIm m c f z + adjointCovDerivIm m c g z := by
  simp only [adjointCovDerivIm, derivAlongImag_add hf hg, Pi.add_apply, map_add]; abel
theorem scaledChiralOperator_add (m : WarpedMetric) (c : ℂ → FieldSpace) {f g : ℂ → MatterSpace} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : scaledChiralOperator m c (f + g) z = scaledChiralOperator m c f z + scaledChiralOperator m c g z := by
  simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, derivAlongReal_add hf hg, derivAlongImag_add hf hg, Pi.add_apply, map_add, smul_add, smul_sub]; abel
theorem adjointCovDerivRe_add_background (m : WarpedMetric) (c v : ℂ → FieldSpace) (f : ℂ → GaugeAlgebra) (z : ℂ) :
    adjointCovDerivRe m (c + v) f z = adjointCovDerivRe m c f z + InfinitesimalGaugeAlgebra.bracket (potentialRe m v z) (f z) := by
  simp only [adjointCovDerivRe, potentialRe_add, Pi.add_apply, map_add, ContinuousLinearMap.add_apply]; abel
theorem adjointCovDerivIm_add_background (m : WarpedMetric) (c v : ℂ → FieldSpace) (f : ℂ → GaugeAlgebra) (z : ℂ) :
    adjointCovDerivIm m (c + v) f z = adjointCovDerivIm m c f z + InfinitesimalGaugeAlgebra.bracket (potentialIm m v z) (f z) := by
  simp only [adjointCovDerivIm, potentialIm_add, Pi.add_apply, map_add, ContinuousLinearMap.add_apply]; abel

theorem infinitesimalActionDual_add_left (v v' w : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual (v + v') w = bifundamentalDoubletFirstRep.infinitesimalActionDual v w + bifundamentalDoubletFirstRep.infinitesimalActionDual v' w := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_left]
theorem infinitesimalActionDual_add_right (v w w' : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual v (w + w') = bifundamentalDoubletFirstRep.infinitesimalActionDual v w + bifundamentalDoubletFirstRep.infinitesimalActionDual v w' := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_right]

theorem deformationMassPart_add (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (v w : FieldSpace) : deformationMassPart t Φ (v + w) = deformationMassPart t Φ v + deformationMassPart t Φ w := by
  refine deformationTarget_ext ?_ (fun k => ?_) ?_
  · simp [deformationMassPart, infinitesimalActionDual_add_right, smul_add]
  · simp [deformationMassPart, QuaternionicRepresentation.scaledMomentMap, smul_add]; abel
  · simp [deformationMassPart, Finset.sum_add_distrib]
theorem deformationMassPart_fst_fst_add_spinor (t : GaugeFactor 2 2 → ℝ) (Φ Ψ : MatterSpace) (w : FieldSpace) :
    (deformationMassPart t (Φ + Ψ) w).fst.fst = (deformationMassPart t Φ w).fst.fst - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual Ψ w.snd) := by
  simp [deformationMassPart, infinitesimalActionDual_add_left, smul_add]; abel

end MonopoleEquations.ScaledConfigurationCalculus

namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem eq_of_exp_smul_eq {E : Type} [AddCommGroup E] [Module ℝ E] {a b : E} (x : ℝ)
    (h : Real.exp x • a = Real.exp x • b) : a = b := smul_right_injective E (Real.exp_pos x).ne' h

theorem exp_two_mul_eq_mul_self (x : ℝ) : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]

theorem differentiableAt_logConformalFactor {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ m.logConformalFactor z :=
  (hm.contDiffOn_logConformalFactor.contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_firstFiberPotential {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (firstFiberPotential v) z := differentiableAt_fst_apply hv 1
theorem differentiableAt_secondFiberPotential {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (secondFiberPotential v) z := differentiableAt_fst_apply hv 3

theorem differentiableAt_spinorField {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (spinorField v) z := differentiableAt_snd_apply hv

theorem deformationFirstOrderPart_add (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (c v w : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U)
    (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    deformationFirstOrderPart m c (v + w) z = deformationFirstOrderPart m c v z + deformationFirstOrderPart m c w z := by
  have hσ := differentiableAt_logConformalFactor hm hz
  obtain ⟨-, -, p3, p4, p5, p6, p7, -⟩ := hLF m U hm 0 c (v + w) z hz hc (hv.add hw)
  obtain ⟨-, -, q3, q4, q5, q6, q7, -⟩ := hLF m U hm 0 c v z hz hc hv
  obtain ⟨-, -, r3, r4, r5, r6, r7, -⟩ := hLF m U hm 0 c w z hz hc hw
  refine deformationTarget_ext ?_ (fun k => ?_) ?_
  · apply eq_of_exp_smul_eq (2 * m.logConformalFactor z)
    rw [orthogonalSum_fst_add, orthogonalSum_fst_add, smul_add, p3, q3, r3, potentialRe_add, potentialIm_add, firstFiberPotential_add, secondFiberPotential_add,
      adjointCovDerivRe_add m c (differentiableAt_potentialRe hσ hv) (differentiableAt_potentialRe hσ hw), adjointCovDerivIm_add m c (differentiableAt_potentialIm hσ hv) (differentiableAt_potentialIm hσ hw)]
    simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
  · fin_cases k
    · apply eq_of_exp_smul_eq (m.logConformalFactor z)
      simp only [Fin.zero_eta, orthogonalSum_fst_add, orthogonalSum_snd_add, PiLp.add_apply, smul_add]
      rw [p5, q5, r5, firstFiberPotential_add, secondFiberPotential_add, potentialRe_add, potentialIm_add,
        adjointCovDerivRe_add m c (differentiableAt_firstFiberPotential hv) (differentiableAt_firstFiberPotential hw), adjointCovDerivIm_add m c (differentiableAt_secondFiberPotential hv) (differentiableAt_secondFiberPotential hw)]
      simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
    · apply eq_of_exp_smul_eq (2 * m.logConformalFactor z)
      simp only [Fin.mk_one, orthogonalSum_fst_add, orthogonalSum_snd_add, PiLp.add_apply, smul_add]
      rw [p4, q4, r4, firstFiberPotential_add, secondFiberPotential_add, potentialRe_add, potentialIm_add,
        adjointCovDerivRe_add m c (differentiableAt_potentialIm hσ hv) (differentiableAt_potentialIm hσ hw), adjointCovDerivIm_add m c (differentiableAt_potentialRe hσ hv) (differentiableAt_potentialRe hσ hw)]
      simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
    · apply eq_of_exp_smul_eq (m.logConformalFactor z)
      simp only [Fin.reduceFinMk, orthogonalSum_fst_add, orthogonalSum_snd_add, PiLp.add_apply, smul_add]
      rw [p6, q6, r6, firstFiberPotential_add, secondFiberPotential_add, potentialRe_add, potentialIm_add,
        adjointCovDerivRe_add m c (differentiableAt_secondFiberPotential hv) (differentiableAt_secondFiberPotential hw), adjointCovDerivIm_add m c (differentiableAt_firstFiberPotential hv) (differentiableAt_firstFiberPotential hw)]
      simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
  · apply eq_of_exp_smul_eq (m.logConformalFactor z)
    rw [orthogonalSum_snd_add, smul_add, p7, q7, r7, spinorField_add, scaledChiralOperator_add m c (differentiableAt_spinorField hv) (differentiableAt_spinorField hw)]

end MonopoleEquations.ScaledConfigurationCalculus
