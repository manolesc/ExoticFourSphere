import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeGroup
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
end
@[simp] theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
@[simp] theorem mkFieldCLM_apply_fst (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (i : Fin 4) :
    (mkFieldCLM a φ x).fst i = a i x := rfl
@[simp] theorem mkFieldCLM_apply_snd (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkFieldCLM a φ x).snd = φ x := rfl
@[simp] theorem mkEquationCLM_apply_fst (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkEquationCLM y φ x).fst k = y k x := rfl
@[simp] theorem mkEquationCLM_apply_snd (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkEquationCLM y φ x).snd = φ x := rfl
end
@[simp] theorem connectionComponent_apply (i : Fin 4) (u : FieldSpace) : connectionComponent i u = u.fst i := rfl
@[simp] theorem spinorComponent_apply (u : FieldSpace) : spinorComponent u = u.snd := rfl
@[simp] theorem equationComponent_apply (k : Fin 3) (y : EquationSpace) : equationComponent k y = y.fst k := rfl
@[simp] theorem equationSpinorComponent_apply (y : EquationSpace) : equationSpinorComponent y = y.snd := rfl
theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem equationSpace_ext {u v : EquationSpace} (h1 : ∀ k, u.fst k = v.fst k) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2

theorem rapidEquivariantSubmodule_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} {u v : rapidEquivariantSubmodule σ}
    (h : ∀ z ∈ originComplement, u.1 z = v.1 z) : u = v := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z = 0
  · subst hz; rw [u.2.2.1, v.2.2.1]
  · exact h z hz

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem adjointPart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ |>.2.1
theorem positivePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).positivePart = bifundamentalDoubletFirstRep.groupAction g := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ |>.2.2.1

end MonopoleEquations.FieldEquationGaugeEquivariance

namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ k, u.fst.snd k = v.fst.snd k)
    (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (orthogonalSum_ext h0 (PiLp.ext h1)) h2
theorem eq_of_exp_smul_eq_exp_smul {A : Type} [AddCommGroup A] [Module ℝ A] {σ : ℝ} {a b : A}
    (h : Real.exp σ • a = Real.exp σ • b) : a = b :=
  smul_right_injective A (Real.exp_pos σ).ne' h
theorem differentiableAt_of_contDiffOn_of_isOpen {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

variable {m : WarpedMetric} {U : Set ℂ}

theorem gaugeAction_congr (hG : GaugeActionCoordFormulas) (hm : m.IsSmoothPositiveOn U) {g g' : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) (hg' : IsSmoothUnitaryGauge U g')
    {c c' : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hc' : ContDiffOn ℝ ∞ c' U) {z : ℂ} (hz : z ∈ U)
    (hgg : g =ᶠ[𝓝 z] g') (hcc : c z = c' z) : planarGaugeAction m g c z = planarGaugeAction m g' c' z := by
  obtain ⟨-, -, -, h⟩ := hG m U hm g hg c hc
  obtain ⟨-, -, -, h'⟩ := hG m U hm g' hg' c' hc'
  obtain ⟨hAt, hAh, h1, h3, hph, -⟩ := h z hz
  obtain ⟨hAt', hAh', h1', h3', hph', -⟩ := h' z hz
  have hdt : derivAlongReal g z = derivAlongReal g' z := by simp only [derivAlongReal, hgg.fderiv_eq]
  have hdh : derivAlongImag g z = derivAlongImag g' z := by simp only [derivAlongImag, hgg.fderiv_eq]
  have hgz : g z = g' z := hgg.eq_of_nhds
  refine fieldSpace_ext (fun i => ?_) ?_
  · fin_cases i
    · apply eq_of_exp_smul_eq_exp_smul (σ := m.logConformalFactor z)
      change potentialRe m (planarGaugeAction m g c) z = potentialRe m (planarGaugeAction m g' c') z
      rw [hAt, hAt', hdt, hgz]; simp only [potentialRe, hcc]
    · change firstFiberPotential (planarGaugeAction m g c) z = firstFiberPotential (planarGaugeAction m g' c') z
      rw [h1, h1', hgz]; simp only [firstFiberPotential, hcc]
    · apply eq_of_exp_smul_eq_exp_smul (σ := m.logConformalFactor z)
      change potentialIm m (planarGaugeAction m g c) z = potentialIm m (planarGaugeAction m g' c') z
      rw [hAh, hAh', hdh, hgz]; simp only [potentialIm, hcc]
    · change secondFiberPotential (planarGaugeAction m g c) z = secondFiberPotential (planarGaugeAction m g' c') z
      rw [h3, h3', hgz]; simp only [secondFiberPotential, hcc]
  · change spinorField (planarGaugeAction m g c) z = spinorField (planarGaugeAction m g' c') z
    rw [hph, hph', hgz]; simp only [spinorField, hcc]

theorem deformationFirstOrderPart_congr (hL : LinearizationCoordFormulas) (hm : m.IsSmoothPositiveOn U) {c c' v v' : ℂ → FieldSpace} {z : ℂ} (hz : z ∈ U)
    (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ c' z) (hv : DifferentiableAt ℝ v z)
    (hv' : DifferentiableAt ℝ v' z) (hcc : c z = c' z) (hvv : v =ᶠ[𝓝 z] v') :
    deformationFirstOrderPart m c v z = deformationFirstOrderPart m c' v' z := by
  obtain ⟨-, -, e1, e2, e3, e4, e5, -⟩ := hL m U hm (fun _ => 1) c v z hz hc hv
  obtain ⟨-, -, e1', e2', e3', e4', e5', -⟩ := hL m U hm (fun _ => 1) c' v' z hz hc' hv'
  have hAt : potentialRe m v =ᶠ[𝓝 z] potentialRe m v' := hvv.mono fun x hx => by simp only [potentialRe, hx]
  have hAh : potentialIm m v =ᶠ[𝓝 z] potentialIm m v' := hvv.mono fun x hx => by simp only [potentialIm, hx]
  have ha1 : firstFiberPotential v =ᶠ[𝓝 z] firstFiberPotential v' := hvv.mono fun x hx => by simp only [firstFiberPotential, hx]
  have ha3 : secondFiberPotential v =ᶠ[𝓝 z] secondFiberPotential v' := hvv.mono fun x hx => by simp only [secondFiberPotential, hx]
  have hph : spinorField v =ᶠ[𝓝 z] spinorField v' := hvv.mono fun x hx => by simp only [spinorField, hx]
  have r1 : derivAlongReal (potentialRe m v) z = derivAlongReal (potentialRe m v') z := by simp only [derivAlongReal, hAt.fderiv_eq]
  have r2 : derivAlongImag (potentialRe m v) z = derivAlongImag (potentialRe m v') z := by simp only [derivAlongImag, hAt.fderiv_eq]
  have r3 : derivAlongReal (potentialIm m v) z = derivAlongReal (potentialIm m v') z := by simp only [derivAlongReal, hAh.fderiv_eq]
  have r4 : derivAlongImag (potentialIm m v) z = derivAlongImag (potentialIm m v') z := by simp only [derivAlongImag, hAh.fderiv_eq]
  have r5 : derivAlongReal (firstFiberPotential v) z = derivAlongReal (firstFiberPotential v') z := by simp only [derivAlongReal, ha1.fderiv_eq]
  have r6 : derivAlongImag (firstFiberPotential v) z = derivAlongImag (firstFiberPotential v') z := by simp only [derivAlongImag, ha1.fderiv_eq]
  have r7 : derivAlongReal (secondFiberPotential v) z = derivAlongReal (secondFiberPotential v') z := by simp only [derivAlongReal, ha3.fderiv_eq]
  have r8 : derivAlongImag (secondFiberPotential v) z = derivAlongImag (secondFiberPotential v') z := by simp only [derivAlongImag, ha3.fderiv_eq]
  have r9 : derivAlongReal (spinorField v) z = derivAlongReal (spinorField v') z := by simp only [derivAlongReal, hph.fderiv_eq]
  have r10 : derivAlongImag (spinorField v) z = derivAlongImag (spinorField v') z := by simp only [derivAlongImag, hph.fderiv_eq]
  have q1 : potentialRe m v z = potentialRe m v' z := hAt.eq_of_nhds
  have q2 : potentialIm m v z = potentialIm m v' z := hAh.eq_of_nhds
  have q3 : firstFiberPotential v z = firstFiberPotential v' z := ha1.eq_of_nhds
  have q4 : secondFiberPotential v z = secondFiberPotential v' z := ha3.eq_of_nhds
  have q5 : spinorField v z = spinorField v' z := hph.eq_of_nhds
  have p1 : potentialRe m c z = potentialRe m c' z := by simp only [potentialRe, hcc]
  have p2 : potentialIm m c z = potentialIm m c' z := by simp only [potentialIm, hcc]
  have p3 : firstFiberPotential c z = firstFiberPotential c' z := by simp only [firstFiberPotential, hcc]
  have p4 : secondFiberPotential c z = secondFiberPotential c' z := by simp only [secondFiberPotential, hcc]
  refine deformationTarget_ext ?_ (fun k => ?_) ?_
  · apply eq_of_exp_smul_eq_exp_smul (σ := 2 * m.logConformalFactor z)
    rw [e1, e1']; simp only [adjointCovDerivRe, adjointCovDerivIm, r1, r2, r3, r4, q1, q2, q3, q4, p1, p2, p3, p4]
  · have k0 : (deformationFirstOrderPart m c v z).fst.snd 0 = (deformationFirstOrderPart m c' v' z).fst.snd 0 := by
      apply eq_of_exp_smul_eq_exp_smul (σ := m.logConformalFactor z)
      rw [e3, e3']; simp only [adjointCovDerivRe, adjointCovDerivIm, r5, r6, r7, r8, q1, q2, q3, q4, p1, p2, p3, p4]
    have k1 : (deformationFirstOrderPart m c v z).fst.snd 1 = (deformationFirstOrderPart m c' v' z).fst.snd 1 := by
      apply eq_of_exp_smul_eq_exp_smul (σ := 2 * m.logConformalFactor z)
      rw [e2, e2']; simp only [adjointCovDerivRe, adjointCovDerivIm, r1, r2, r3, r4, q1, q2, q3, q4, p1, p2, p3, p4]
    have k2 : (deformationFirstOrderPart m c v z).fst.snd 2 = (deformationFirstOrderPart m c' v' z).fst.snd 2 := by
      apply eq_of_exp_smul_eq_exp_smul (σ := m.logConformalFactor z)
      rw [e4, e4']; simp only [adjointCovDerivRe, adjointCovDerivIm, r5, r6, r7, r8, q1, q2, q3, q4, p1, p2, p3, p4]
    fin_cases k
    exacts [k0, k1, k2]
  · apply eq_of_exp_smul_eq_exp_smul (σ := m.logConformalFactor z)
    rw [e5, e5']; simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, r9, r10, q5, p1, p2, p3, p4]

end MonopoleEquations.FieldEquationGaugeEquivariance

namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
variable {m : WarpedMetric} {U : Set ℂ}

theorem linearizedEquations_and_gaugeFixingCondition_congr (hL : LinearizationCoordFormulas) (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) {c c' v v' : ℂ → FieldSpace} {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ c' z) (hv : DifferentiableAt ℝ v z)
    (hv' : DifferentiableAt ℝ v' z) (hcc : c z = c' z) (hvv : v =ᶠ[𝓝 z] v') :
    linearizedEquations t m c v z = linearizedEquations t m c' v' z ∧ gaugeFixingCondition t m c v z = gaugeFixingCondition t m c' v' z := by
  have e := (hL m U hm t c v z hz hc hv).2.1
  have e' := (hL m U hm t c' v' z hz hc' hv').2.1
  have hLP := deformationFirstOrderPart_congr hL hm hz hc hc' hv hv' hcc hvv
  have hph : spinorField c z = spinorField c' z := by simp only [spinorField, hcc]
  rw [hLP, hph, hvv.eq_of_nhds, ← e'] at e
  have e1 := congrArg (fun w : DeformationTarget => w.fst.fst) e
  have e2 := congrArg (fun w : DeformationTarget => w.fst.snd) e
  have e3 := congrArg (fun w : DeformationTarget => w.snd) e
  exact ⟨orthogonalSum_ext e2 e3, e1⟩

theorem fieldEquations_congr (hL : LinearizationCoordFormulas) (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) {c c' : ℂ → FieldSpace} {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ c' z) (hcc : c =ᶠ[𝓝 z] c') :
    fieldEquations t m c z = fieldEquations t m c' z := by
  have e1 := (hL m U hm t c (c' - c) z hz hc (hc'.sub hc)).1
  have e0 := (hL m U hm t c 0 z hz hc (differentiableAt_const 0)).1
  have hl : linearizedEquations t m c (c' - c) z = linearizedEquations t m c 0 z :=
    (linearizedEquations_and_gaugeFixingCondition_congr hL hm t hz hc hc (hc'.sub hc) (differentiableAt_const 0) rfl
      (hcc.mono fun x hx => by simp [hx])).1
  have hq : (c' - c) z = (0 : ℂ → FieldSpace) z := by simp [hcc.eq_of_nhds]
  rw [add_sub_cancel, hl, hq] at e1
  rw [add_zero] at e0
  rw [e1]; exact e0

theorem infinitesimalGaugeAction_congr (hL : LinearizationCoordFormulas) (hm : m.IsSmoothPositiveOn U) {c c' : ℂ → FieldSpace} {ξ ξ' : ℂ → GaugeAlgebra} {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ c' z) (hξ : DifferentiableAt ℝ ξ z)
    (hξ' : DifferentiableAt ℝ ξ' z) (hcc : c z = c' z) (hξξ : ξ =ᶠ[𝓝 z] ξ') :
    planarInfinitesimalGaugeAction m c ξ z = planarInfinitesimalGaugeAction m c' ξ' z := by
  rw [(hL m U hm (fun _ => 1) c 0 z hz hc (differentiableAt_const 0)).2.2.2.2.2.2.2 ξ hξ,
    (hL m U hm (fun _ => 1) c' 0 z hz hc' (differentiableAt_const 0)).2.2.2.2.2.2.2 ξ' hξ']
  have r1 : derivAlongReal ξ z = derivAlongReal ξ' z := by simp only [derivAlongReal, hξξ.fderiv_eq]
  have r2 : derivAlongImag ξ z = derivAlongImag ξ' z := by simp only [derivAlongImag, hξξ.fderiv_eq]
  have q : ξ z = ξ' z := hξξ.eq_of_nhds
  have p1 : potentialRe m c z = potentialRe m c' z := by simp only [potentialRe, hcc]
  have p2 : potentialIm m c z = potentialIm m c' z := by simp only [potentialIm, hcc]
  have p3 : firstFiberPotential c z = firstFiberPotential c' z := by simp only [firstFiberPotential, hcc]
  have p4 : secondFiberPotential c z = secondFiberPotential c' z := by simp only [secondFiberPotential, hcc]
  have p5 : spinorField c z = spinorField c' z := by simp only [spinorField, hcc]
  simp only [adjointCovDerivRe, adjointCovDerivIm, r1, r2, q, p1, p2, p3, p4, p5]

end MonopoleEquations.FieldEquationGaugeEquivariance
