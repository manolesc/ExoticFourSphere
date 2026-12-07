import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace MassComplexStructureEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
theorem orthogonalSum_inner {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (x y : OrthogonalSum W W') : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ :=
  WithLp.prod_inner_apply x y
theorem fieldSpace_inner (u u' : FieldSpace) : ⟪u, u'⟫ = ∑ i, ⟪u.fst i, u'.fst i⟫ + ⟪u.snd, u'.snd⟫ := by
  rw [orthogonalSum_inner, PiLp.inner_apply]
theorem tensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]
theorem negationLift_action_single (i j : Fin 4) : leftRightMulCLM (star negationLift.1) (star negationLift.2.1) (EuclideanSpace.single i 1) j =
    if j = i then (![-1, 1, -1, 1] i : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, negationLift, Fin.sum_univ_four]
theorem negationLift_gaugeComponent : negationLift.2.2 = imaginaryUnitGauge := rfl
theorem fieldNegationSymmetry_fst (u : FieldSpace) (i : Fin 4) : (fieldNegationSymmetry u).fst i = (![-1, 1, -1, 1] i : ℝ) • gaugeNegationSymmetry (u.fst i) := by
  show pullbackTensorMap _ _ u.fst i = _
  rw [tensorMap_apply]
  fin_cases i <;> simp [negationLift_action_single, gaugeNegationSymmetry, negationLift_gaugeComponent]
theorem fieldNegationSymmetry_snd (u : FieldSpace) : (fieldNegationSymmetry u).snd = bifundamentalDoubletFirstRep.positiveAction negationLift u.snd := rfl
theorem star_imaginaryUnitGauge_mul_mul_star (x : GaugeAmbientAlgebra 2 2) : star imaginaryUnitGauge * x * star (star imaginaryUnitGauge) = imaginaryUnitGauge * x * star imaginaryUnitGauge := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> simp [imaginaryUnitGauge, star_imaginaryUnits]
  · simp [imaginaryUnitGauge]
theorem gaugeNegationSymmetry_isAdjointPair_self : IsAdjointPair gaugeNegationSymmetry gaugeNegationSymmetry := fun v w => by
  simp only [gaugeNegationSymmetry]
  rw [InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star]
  congr 1
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, GaugeAlgebraBracketFormulas.adjointAction_def, star_imaginaryUnitGauge_mul_mul_star]
theorem blockDiagonal_star_imaginaryUnitGauge_apply (i j : BifundamentalIndex ⊕ Fin 2) :
    blockDiagonal (bifundamentalMatrix ((star imaginaryUnitGauge).1 0) ((star imaginaryUnitGauge).1 1) ((star imaginaryUnitGauge).2 0)) (doubletMatrix ((star imaginaryUnitGauge).1 0) ((star imaginaryUnitGauge).2 1)) i j =
      -blockDiagonal (bifundamentalMatrix (imaginaryUnitGauge.1 0) (imaginaryUnitGauge.1 1) (imaginaryUnitGauge.2 0)) (doubletMatrix (imaginaryUnitGauge.1 0) (imaginaryUnitGauge.2 1)) i j := by
  rcases i with i | i <;> rcases j with j | j <;> simp [blockDiagonal, bifundamentalMatrix, doubletMatrix, imaginaryUnitGauge, conjImMatrix, star_imaginaryUnits]
theorem groupAction_star_imaginaryUnitGauge (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) v = -bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v := by
  apply PiLp.ext; intro i
  show (∑ j, v j * _) = -(∑ j, v j * _)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockDiagonal_star_imaginaryUnitGauge_apply, mul_neg]
theorem positiveAction_negationLift_isAdjointPair_self : IsAdjointPair (bifundamentalDoubletFirstRep.positiveAction negationLift) (bifundamentalDoubletFirstRep.positiveAction negationLift) := fun v w => by
  have h : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp only [QuaternionicRepresentation.positiveAction, negationLift, ContinuousLinearMap.mul_apply]
  rw [QuaternionicRepresentation.IsQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg h 1, h.inner_groupAction_left, groupAction_star_imaginaryUnitGauge, inner_neg_right, neg_neg]
  congr 1
  have := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L w) (h.groupAction_commute_quaternionMul imaginaryUnitGauge (imaginaryUnits 1))
  simpa using this
theorem fieldNegationSymmetry_isAdjointPair_self : IsAdjointPair fieldNegationSymmetry fieldNegationSymmetry := fun u u' => by
  rw [fieldSpace_inner, fieldSpace_inner]
  simp only [fieldNegationSymmetry_fst, fieldNegationSymmetry_snd, Fin.sum_univ_four]
  simp [inner_neg_left, inner_neg_right, gaugeNegationSymmetry_isAdjointPair_self _ _, positiveAction_negationLift_isAdjointPair_self _ _]
theorem deformationNegationSymmetry_isAdjointPair_self [Fact SymbolComplexStructureProperties] : IsAdjointPair deformationNegationSymmetry deformationNegationSymmetry := fun w w' => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  have e : deformationNegationSymmetry = ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L fieldNegationSymmetry ∘L quaternionicSymbolAdjoint := by
    calc deformationNegationSymmetry = (ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L quaternionicSymbolAdjoint) ∘L deformationNegationSymmetry := by rw [h3]; rfl
      _ = ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L (quaternionicSymbolAdjoint ∘L deformationNegationSymmetry) := rfl
      _ = ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L fieldNegationSymmetry ∘L quaternionicSymbolAdjoint := by rw [h1]
  rw [e]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rw [fieldNegationSymmetry_isAdjointPair_self]
end

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem lengthScale_neg (z : ℂ) : lengthScale (-z) = lengthScale z := by simp [lengthScale, diskCutoff, norm_neg]
theorem slowWeight_neg (z : ℂ) : slowWeight (-z) = slowWeight z := by simp [slowWeight, diskCutoff, norm_neg]
theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight z)
theorem slowWeight_isWeight [Fact ScaleFunctionsProperties] : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
theorem fderiv_lengthScale_isScaledDerivBounded [Fact ScaleFunctionsProperties] : IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.1
theorem neg_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : -z ∈ originComplement := by simpa [originComplement] using hz

theorem isScaledDerivBounded_of_eqOn_puncturedPlane [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : ∀ z ∈ originComplement, f z = g z) :
    IsScaledDerivBounded p g := ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.1 p f g hf h
theorem isScaledDerivBounded_clm_apply [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p fun z => L (f z) := ((Fact.out : ScaledDerivBoundedCalculus) A A' ℝ).2.2.2.2.1 L p f hf
theorem isScaledDerivBounded_bilinear_apply [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'}
    (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) : IsScaledDerivBounded (p + q) fun z => L (f z) (g z) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
theorem isScaledDerivBounded_const [Fact ScaledDerivBoundedCalculus] (c : A) : IsScaledDerivBounded 0 fun _ : ℂ => c := ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).1 c
theorem isScaledDerivBounded_rpow_smul [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (q : ℝ) :
    IsScaledDerivBounded (q + p) fun z => slowWeight z ^ q • f z := (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.1 p f hf).2.2.2.1 q
theorem isScaledDerivBounded_of_family [Fact ScaledDerivBoundedCalculus] {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A ℝ).2.2.2.2.2.2.2.2.2.2.2.1 p β h).1 t
theorem isScaledDerivBounded_slowWeight_smul [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded (p + 1) fun z => slowWeight z • f z := by
  have := isScaledDerivBounded_rpow_smul hf 1
  rw [add_comm] at this
  exact isScaledDerivBounded_of_eqOn_puncturedPlane this fun z _ => by simp
theorem differentiableAt_of_contDiffOn_puncturedPlane {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

def adjointCLM : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W) :=
  LinearMap.mkContinuous
    { toFun := fun T => ContinuousLinearMap.adjoint (𝕜 := ℝ) T
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp } 1 (fun T => by simp)

theorem isScaledDerivBounded_adjoint [Fact ScaledDerivBoundedCalculus] {p : ℝ} {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded p B) :
    IsScaledDerivBounded p (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z)) := isScaledDerivBounded_clm_apply adjointCLM hB

theorem isScaledDerivBounded_adjointZerothOrderTerm [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] (γs : Fin 2 → W' →L[ℝ] W)
    (Bs : ℂ → W' →L[ℝ] W) (hBs : IsScaledDerivBounded 0 Bs) : IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) := by
  have hc : ∀ i, IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) :=
    fun i => by
      have t1 := isScaledDerivBounded_clm_apply (ContinuousLinearMap.apply ℝ ℝ (coordDirection i)) fderiv_lengthScale_isScaledDerivBounded
      have t2 := (Fact.out : WeightClassProperties).2.2.2.2.2.1 slowWeight slowWeight_isWeight i
      exact isScaledDerivBounded_of_eqOn_puncturedPlane (t1.add (t2.smul (-1))) fun z _ => by
        simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]; ring
  have ht : ∀ i, IsScaledDerivBounded 0 (fun z => (fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) • γs i) :=
    fun i => isScaledDerivBounded_of_eqOn_puncturedPlane (isScaledDerivBounded_clm_apply (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (γs i)) (hc i))
      fun z _ => by simp
  exact isScaledDerivBounded_of_eqOn_puncturedPlane ((hBs.add (ht 0)).add (ht 1)) fun z _ => by
    simp [adjointZerothOrderTerm, Fin.sum_univ_two, add_assoc]

theorem fderiv_neg_apply_of_even {f : ℂ → ℝ} (hf : ∀ z, f (-z) = f z) (z v : ℂ) :
    fderiv ℝ f (-z) v = -fderiv ℝ f z v := by
  have h1 : f ∘ (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ) = f := funext fun x => hf x
  have h2 := (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).comp_right_fderiv (f := f) (x := z)
  rw [h1] at h2
  rw [h2]; simp

theorem fderiv_lengthScale_sub_div_slowWeight_neg (z : ℂ) (i : Fin 2) :
    fderiv ℝ lengthScale (-z) (coordDirection i) - lengthScale (-z) * fderiv ℝ slowWeight (-z) (coordDirection i) / slowWeight (-z) =
      -(fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) := by
  rw [fderiv_neg_apply_of_even lengthScale_neg, fderiv_neg_apply_of_even slowWeight_neg, lengthScale_neg, slowWeight_neg]; ring

theorem adjointZerothOrderTerm_comp_equivariant {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (γs : Fin 2 → W' →L[ℝ] W) (Bs : ℂ → W' →L[ℝ] W)
    (hγ : ∀ i, γs i ∘L σ' = -σ ∘L γs i) (hB : ∀ z ∈ originComplement, Bs z ∘L σ' = σ ∘L Bs (-z)) :
    ∀ z ∈ originComplement, adjointZerothOrderTerm γs Bs z ∘L σ' = σ ∘L adjointZerothOrderTerm γs Bs (-z) := fun z hz => by
  ext v
  have h1 := congrArg (fun L : W' →L[ℝ] W => L v) (hB z hz)
  have h2 := fun i => congrArg (fun L : W' →L[ℝ] W => L v) (hγ i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at h1 h2
  simp only [adjointZerothOrderTerm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, Fin.sum_univ_two, h1, h2, fderiv_lengthScale_sub_div_slowWeight_neg, map_add, map_smul, map_neg, smul_neg,
    neg_smul, neg_neg]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, map_neg, map_smul]

theorem adjoint_comp_equivariant {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (hσ : IsAdjointPair σ σ) (hσ' : IsAdjointPair σ' σ') (F : ℂ → W →L[ℝ] W')
    (h : ∀ z ∈ originComplement, F z ∘L σ = σ' ∘L F (-z)) {z : ℂ} (hz : z ∈ originComplement) :
    ContinuousLinearMap.adjoint (𝕜 := ℝ) (F z) ∘L σ' = σ ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) (F (-z)) := by
  ext v
  refine ext_inner_right ℝ fun w => ?_
  have h2 := congrArg (fun L : W →L[ℝ] W' => L w) (h (-z) (neg_mem_puncturedPlane hz))
  simp only [ContinuousLinearMap.comp_apply, neg_neg] at h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hσ, ContinuousLinearMap.adjoint_inner_left, h2, hσ']
end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem isRapidlyDecaying_of_mem_rapidEquivariantSubmodule {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : IsRapidlyDecaying u.1 := u.2.1
theorem rapidEquivariantSubmodule_apply_eq_neg {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) (z : ℂ) : u.1 z = σ (u.1 (-z)) := u.2.2.2 z
theorem rapidEquivariantSubmodule_apply_zero {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : u.1 0 = 0 := u.2.2.1
end

section
variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
theorem fderiv_clm_apply_comp (L : W →L[ℝ] W') {f : ℂ → W} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w => L (f w)) z = L.comp (fderiv ℝ f z) := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
theorem fderiv_congr_of_eqOn_puncturedPlane {f g : ℂ → W} {z : ℂ} (hz : z ∈ originComplement) (h : ∀ w ∈ originComplement, f w = g w) :
    fderiv ℝ f z = fderiv ℝ g z :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) h)
end

end MassComplexStructureEquivariance
end MonopoleEquations
