import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.LinearizedOperatorSplitting
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
@[simp] theorem orthogonalSum_add_fst (x y : OrthogonalSum W W') : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem orthogonalSum_add_snd (x y : OrthogonalSum W W') : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem orthogonalSum_smul_fst (c : ℝ) (x : OrthogonalSum W W') : (c • x).fst = c • x.fst := rfl
@[simp] theorem orthogonalSum_smul_snd (c : ℝ) (x : OrthogonalSum W W') : (c • x).snd = c • x.snd := rfl
@[simp] theorem orthogonalSum_sub_fst (x y : OrthogonalSum W W') : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem orthogonalSum_sub_snd (x y : OrthogonalSum W W') : (x - y).snd = x.snd - y.snd := rfl
end

@[simp] theorem mkField_fst_apply (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
theorem equationSpace_ext {u v : EquationSpace} (h1 : ∀ k, u.fst k = v.fst k) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ k, u.fst.snd k = v.fst.snd k)
    (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (orthogonalSum_ext h0 (PiLp.ext h1)) h2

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
theorem thirdFiberPotential_add (c v : ℂ → FieldSpace) : secondFiberPotential (c + v) = secondFiberPotential c + secondFiberPotential v := by
  funext z; simp [secondFiberPotential]
theorem matterField_add (c v : ℂ → FieldSpace) : spinorField (c + v) = spinorField c + spinorField v := by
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
theorem adjointCovDerivRe_add_base (m : WarpedMetric) (c v : ℂ → FieldSpace) (f : ℂ → GaugeAlgebra) (z : ℂ) :
    adjointCovDerivRe m (c + v) f z = adjointCovDerivRe m c f z + InfinitesimalGaugeAlgebra.bracket (potentialRe m v z) (f z) := by
  simp only [adjointCovDerivRe, potentialRe_add, Pi.add_apply, map_add, ContinuousLinearMap.add_apply]; abel
theorem adjointCovDerivIm_add_base (m : WarpedMetric) (c v : ℂ → FieldSpace) (f : ℂ → GaugeAlgebra) (z : ℂ) :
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
theorem deformationMassPart_add_matter_fst_fst (t : GaugeFactor 2 2 → ℝ) (Φ Ψ : MatterSpace) (w : FieldSpace) :
    (deformationMassPart t (Φ + Ψ) w).fst.fst = (deformationMassPart t Φ w).fst.fst - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual Ψ w.snd) := by
  simp [deformationMassPart, infinitesimalActionDual_add_left, smul_add]; abel

end MonopoleEquations.LinearizedOperatorSplitting

namespace MonopoleEquations.LinearizedOperatorSplitting
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem eq_of_exp_smul_eq {E : Type} [AddCommGroup E] [Module ℝ E] {a b : E} (x : ℝ)
    (h : Real.exp x • a = Real.exp x • b) : a = b := smul_right_injective E (Real.exp_pos x).ne' h

theorem exp_two_mul_eq_mul_self (x : ℝ) : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]

theorem differentiableAt_logConformalFactor {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ m.logConformalFactor z :=
  (hm.contDiffOn_logConformalFactor.contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem linearizedPrincipalPart_add (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (c v w : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U)
    (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    deformationFirstOrderPart m c (v + w) z = deformationFirstOrderPart m c v z + deformationFirstOrderPart m c w z := by
  have hσ := differentiableAt_logConformalFactor hm hz
  obtain ⟨-, -, p3, p4, p5, p6, p7, -⟩ := hLF m U hm 0 c (v + w) z hz hc (hv.add hw)
  obtain ⟨-, -, q3, q4, q5, q6, q7, -⟩ := hLF m U hm 0 c v z hz hc hv
  obtain ⟨-, -, r3, r4, r5, r6, r7, -⟩ := hLF m U hm 0 c w z hz hc hw
  refine deformationTarget_ext ?_ (fun k => ?_) ?_
  · apply eq_of_exp_smul_eq (2 * m.logConformalFactor z)
    rw [orthogonalSum_add_fst, orthogonalSum_add_fst, smul_add, p3, q3, r3, potentialRe_add, potentialIm_add, firstFiberPotential_add, thirdFiberPotential_add,
      adjointCovDerivRe_add m c (differentiableAt_potentialRe hσ hv) (differentiableAt_potentialRe hσ hw), adjointCovDerivIm_add m c (differentiableAt_potentialIm hσ hv) (differentiableAt_potentialIm hσ hw)]
    simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
  · fin_cases k
    · apply eq_of_exp_smul_eq (m.logConformalFactor z)
      simp only [Fin.zero_eta, orthogonalSum_add_fst, orthogonalSum_add_snd, PiLp.add_apply, smul_add]
      rw [p5, q5, r5, firstFiberPotential_add, thirdFiberPotential_add, potentialRe_add, potentialIm_add,
        adjointCovDerivRe_add m c (f := firstFiberPotential v) (g := firstFiberPotential w) (differentiableAt_fst_apply hv 1) (differentiableAt_fst_apply hw 1), adjointCovDerivIm_add m c (f := secondFiberPotential v) (g := secondFiberPotential w) (differentiableAt_fst_apply hv 3) (differentiableAt_fst_apply hw 3)]
      simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
    · apply eq_of_exp_smul_eq (2 * m.logConformalFactor z)
      simp only [Fin.mk_one, orthogonalSum_add_fst, orthogonalSum_add_snd, PiLp.add_apply, smul_add]
      rw [p4, q4, r4, firstFiberPotential_add, thirdFiberPotential_add, potentialRe_add, potentialIm_add,
        adjointCovDerivRe_add m c (f := potentialIm m v) (g := potentialIm m w) (differentiableAt_potentialIm hσ hv) (differentiableAt_potentialIm hσ hw), adjointCovDerivIm_add m c (f := potentialRe m v) (g := potentialRe m w) (differentiableAt_potentialRe hσ hv) (differentiableAt_potentialRe hσ hw)]
      simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
    · apply eq_of_exp_smul_eq (m.logConformalFactor z)
      simp only [Fin.reduceFinMk, orthogonalSum_add_fst, orthogonalSum_add_snd, PiLp.add_apply, smul_add]
      rw [p6, q6, r6, firstFiberPotential_add, thirdFiberPotential_add, potentialRe_add, potentialIm_add,
        adjointCovDerivRe_add m c (f := secondFiberPotential v) (g := secondFiberPotential w) (differentiableAt_fst_apply hv 3) (differentiableAt_fst_apply hw 3), adjointCovDerivIm_add m c (f := firstFiberPotential v) (g := firstFiberPotential w) (differentiableAt_fst_apply hv 1) (differentiableAt_fst_apply hw 1)]
      simp only [Pi.add_apply, map_add, smul_add, smul_sub]; abel
  · apply eq_of_exp_smul_eq (m.logConformalFactor z)
    rw [orthogonalSum_add_snd, smul_add, p7, q7, r7, matterField_add, scaledChiralOperator_add m c (f := spinorField v) (g := spinorField w) (differentiableAt_snd_apply hv) (differentiableAt_snd_apply hw)]

theorem linearizedEquations_add (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) (c v w : ℂ → FieldSpace) {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    linearizedEquations t m c (v + w) z = linearizedEquations t m c v z + linearizedEquations t m c w z := by
  have h2 := (hLF m U hm t c (v + w) z hz hc (hv.add hw)).2.1
  have h2v := (hLF m U hm t c v z hz hc hv).2.1
  have h2w := (hLF m U hm t c w z hz hc hw).2.1
  have hL := linearizedPrincipalPart_add hLF hm c v w hz hc hv hw
  refine equationSpace_ext (fun k => ?_) ?_
  · have a : (linearizedEquations t m c (v + w) z).fst k = (deformationFirstOrderPart m c (v + w) z + deformationMassPart t (spinorField c z) ((v + w) z)).fst.snd k :=
      by have h := congrArg (fun x : DeformationTarget => x.fst.snd k) h2; exact h
    have b : (linearizedEquations t m c v z).fst k = (deformationFirstOrderPart m c v z + deformationMassPart t (spinorField c z) (v z)).fst.snd k :=
      by have h := congrArg (fun x : DeformationTarget => x.fst.snd k) h2v; exact h
    have b' : (linearizedEquations t m c w z).fst k = (deformationFirstOrderPart m c w z + deformationMassPart t (spinorField c z) (w z)).fst.snd k :=
      by have h := congrArg (fun x : DeformationTarget => x.fst.snd k) h2w; exact h
    rw [orthogonalSum_add_fst, PiLp.add_apply, a, b, b', hL, Pi.add_apply, deformationMassPart_add]
    simp only [orthogonalSum_add_fst, orthogonalSum_add_snd, PiLp.add_apply]; abel
  · have a : (linearizedEquations t m c (v + w) z).snd = (deformationFirstOrderPart m c (v + w) z + deformationMassPart t (spinorField c z) ((v + w) z)).snd :=
      by have h := congrArg (fun x : DeformationTarget => x.snd) h2; exact h
    have b : (linearizedEquations t m c v z).snd = (deformationFirstOrderPart m c v z + deformationMassPart t (spinorField c z) (v z)).snd :=
      by have h := congrArg (fun x : DeformationTarget => x.snd) h2v; exact h
    have b' : (linearizedEquations t m c w z).snd = (deformationFirstOrderPart m c w z + deformationMassPart t (spinorField c z) (w z)).snd :=
      by have h := congrArg (fun x : DeformationTarget => x.snd) h2w; exact h
    rw [orthogonalSum_add_snd, a, b, b', hL, Pi.add_apply, deformationMassPart_add]
    simp only [orthogonalSum_add_snd]; abel

theorem exists_bilinear_equationQuadraticPart : ∃ L : (GaugeFactor 2 2 → ℝ) → FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace, ∀ c u v, L c u v = bifundamentalDoubletFirstRep.equationQuadraticPart c u v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨L, -, hL⟩, -⟩ := fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  exact ⟨L, hL⟩

theorem linearizedEquations_add_base (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) (c v w : ℂ → FieldSpace) {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    linearizedEquations t m (c + v) w z = linearizedEquations t m c w z + bifundamentalDoubletFirstRep.equationQuadraticPart t (v z) (w z) + bifundamentalDoubletFirstRep.equationQuadraticPart t (w z) (v z) := by
  have e1 := (hLF m U hm t c (v + w) z hz hc (hv.add hw)).1
  have e2 := (hLF m U hm t (c + v) w z hz (hc.add hv) hw).1
  have e3 := (hLF m U hm t c v z hz hc hv).1
  obtain ⟨L, hL⟩ := exists_bilinear_equationQuadraticPart
  rw [add_assoc] at e2
  have : linearizedEquations t m (c + v) w z = fieldEquations t m (c + (v + w)) z - fieldEquations t m (c + v) z - quadraticPart t (w z) := by
    rw [e2]; abel
  rw [this, e1, e3, linearizedEquations_add hLF hm t c v w hz hc hv hw]
  simp only [quadraticPart, Pi.add_apply, ← hL, map_add, ContinuousLinearMap.add_apply]; abel

theorem gaugeFixingCondition_add_base (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) (c v w : ℂ → FieldSpace) {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    gaugeFixingCondition t m (c + v) w z = gaugeFixingCondition t m c w z - ∑ i, InfinitesimalGaugeAlgebra.bracket ((v z).fst i) ((w z).fst i) -
      (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual (v z).snd (w z).snd) := by
  obtain ⟨-, h2, p3, -⟩ := hLF m U hm t (c + v) w z hz (hc.add hv) hw
  obtain ⟨-, h2', q3, -⟩ := hLF m U hm t c w z hz hc hw
  have a : gaugeFixingCondition t m (c + v) w z = (deformationFirstOrderPart m (c + v) w z + deformationMassPart t (spinorField (c + v) z) (w z)).fst.fst :=
    congrArg (fun x : DeformationTarget => x.fst.fst) h2
  have b : gaugeFixingCondition t m c w z = (deformationFirstOrderPart m c w z + deformationMassPart t (spinorField c z) (w z)).fst.fst :=
    congrArg (fun x : DeformationTarget => x.fst.fst) h2'
  have key : (deformationFirstOrderPart m (c + v) w z).fst.fst = (deformationFirstOrderPart m c w z).fst.fst - ∑ i, InfinitesimalGaugeAlgebra.bracket ((v z).fst i) ((w z).fst i) := by
    apply eq_of_exp_smul_eq (2 * m.logConformalFactor z)
    rw [smul_sub, p3, q3, adjointCovDerivRe_add_base, adjointCovDerivIm_add_base, firstFiberPotential_add, thirdFiberPotential_add]
    simp only [Pi.add_apply, potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, Fin.sum_univ_four, exp_two_mul_eq_mul_self, smul_smul]
    module
  rw [a, b, orthogonalSum_add_fst, orthogonalSum_add_fst, key, matterField_add, Pi.add_apply, deformationMassPart_add_matter_fst_fst, orthogonalSum_add_fst, orthogonalSum_add_fst]
  simp only [spinorField]; abel

end MonopoleEquations.LinearizedOperatorSplitting
