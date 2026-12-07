import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorRegularity
open ParametrizedGaugeSystem ContinuousLinearMap

theorem isInvertible_of_isInvertible_prod_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : E →L[ℝ] F) (h : (T.prod (0 : E →L[ℝ] RealCoordinateSpace 0)).IsInvertible) : T.IsInvertible := by
  have hs : ∀ p : RealCoordinateSpace 0, p = 0 := fun p => by ext i; exact Fin.elim0 i
  let e : (F × RealCoordinateSpace 0) ≃L[ℝ] F := ContinuousLinearEquiv.equivOfInverse (fst ℝ F (RealCoordinateSpace 0)) (inl ℝ F (RealCoordinateSpace 0))
    (fun p => Prod.ext rfl (hs p.2).symm) (fun y => by simp)
  have : T = (e : F × RealCoordinateSpace 0 →L[ℝ] F) ∘L T.prod 0 := by ext x; rfl
  rw [this]; exact IsInvertible.comp ⟨e, rfl⟩ h

section
variable {X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys Y₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys]

def deformationEquationPart (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (A : X₁ →L[ℝ] Y₁) (Λ : Xs →L[ℝ] Ys) (E : (X₁ × Xb) →L[ℝ] Ys)
    (c : ℝ) (φ : Xs) : (X₁ × Xb × Xs) →L[ℝ] (Y₁ × Yb × Ys) × RealCoordinateSpace 1 :=
  let u := fst ℝ X₁ (Xb × Xs)
  let b := fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  let x := snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  ((A ∘L u).prod ((D.circleSelfDualDiff ∘L b).prod (Λ ∘L x + E ∘L u.prod b))).prod ((c • (D.spinorInner φ ∘L x)).smulRight unitVector)

def deformationGaugePart (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (δ : X₁ →L[ℝ] L₁') (φ : Xs) :
    (X₁ × Xb × Xs) →L[ℝ] L₁' × Lb' :=
  let u := fst ℝ X₁ (Xb × Xs)
  let b := fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  let x := snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  (δ ∘L u + D.spinorPairingGauge φ ∘L x).prod (D.codifferential ∘L b + D.spinorPairingForm φ ∘L x)

theorem deformationOperator_eq_prod (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (A : X₁ →L[ℝ] Y₁) (δ : X₁ →L[ℝ] L₁')
    (Λ : Xs →L[ℝ] Ys) (E : (X₁ × Xb) →L[ℝ] Ys) (c : ℝ) (φ : Xs) :
    D.deformationOperator A δ Λ E c φ = ((deformationEquationPart D A Λ E c φ).prod (deformationGaugePart D δ φ)).prod 0 := rfl

theorem deformationEquationPart_apply (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (A : X₁ →L[ℝ] Y₁) (Λ : Xs →L[ℝ] Ys)
    (E : (X₁ × Xb) →L[ℝ] Ys) (c : ℝ) (φ : Xs) (v : X₁ × Xb × Xs) :
    deformationEquationPart D A Λ E c φ v = ((A v.1, D.circleSelfDualDiff v.2.1, Λ v.2.2 + E (v.1, v.2.1)), (c * D.spinorInner φ v.2.2) • unitVector) := by
  simp [deformationEquationPart, smul_eq_mul]
end

variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁']
  [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb']
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys] [Group G₁] [Group G]
  {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G} {t : ℝ}
  {σ : X₁ → Y₁} {O : Set X₁} {U : Set (ℝ × X₁)} {l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys}

theorem isOrientedIndexZero_linearPerturbationAt [Fact OperationsPreserveAdmissibility] {R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0} (hG₁ : 𝒢₁.IsOrientedIndexZero R₁)
    (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) : (𝒢₁.linearPerturbationAt t₁ σ O).IsOrientedIndexZero (fun _ => R₁ t₁) := by
  have h := ((Fact.out : OperationsPreserveAdmissibility) X₁ Y₁ L₁ L₁' G₁ 𝒢₁ hG₁.isAdmissible).2.2.2.2 t₁ σ O hF.isOpen hF.action_mem
    (fun x hx => (hF.subset_domain x hx).1) hF.contDiffOn hF.equivariant hF.isFiniteRankLimit_fderiv
  exact ⟨h.1, h.2.1 hG₁.cutoffPerturbable, h.2.2.1 0 R₁ hG₁.invariantOrientation⟩

theorem hasFDerivAt_fieldEquation_linearPerturbationAt (hV : (𝒢₁.linearPerturbationAt t₁ σ O).IsAdmissible) {y : X₁}
    (hy : ((1 : ℝ), y) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).domain) :
    HasFDerivAt ((𝒢₁.linearPerturbationAt t₁ σ O).fieldEquation 1) ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) y := by
  have h1 := (hV.contDiffOn_equation.contDiffAt (hV.isOpen_domain.mem_nhds hy)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun x : X₁ => ((1 : ℝ), x)) y := by fun_prop
  exact (h1.comp y h2).hasFDerivAt

theorem hasFDerivAt_productField (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) {y : X₁} {φ : Xs}
    (hA : HasFDerivAt ((𝒢₁.linearPerturbationAt t₁ σ O).fieldEquation 1) ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) y) (hU : ((1:ℝ), y) ∈ U) :
    HasFDerivAt (fun z : X₁ × Xb × Xs => (((𝒢₁.linearPerturbationAt t₁ σ O).fieldEquation 1 z.1, D.circleSelfDualDiff z.2.1,
        (D.fiberOperator (z.1, z.2.1) + l 1 (z.1, z.2.1)) z.2.2), D.radialProfile (D.spinorInner z.2.2 z.2.2) • unitVector))
      (deformationEquationPart D.toLinearPairingData ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) (D.fiberOperator (y, 0) + l 1 (y, 0))
        (fderiv ℝ (fun w => D.fiberOperator w φ) (y, 0) + fderiv ℝ (fun w => l 1 w φ) (y, 0))
        (2 * deriv D.radialProfile (D.spinorInner φ φ)) φ) (y, 0, φ) := by
  have hfst : HasFDerivAt (fun z : X₁ × Xb × Xs => z.1) (fst ℝ X₁ (Xb × Xs)) (y, 0, φ) :=
    hasFDerivAt_fst
  have hπ : HasFDerivAt (fun z : X₁ × Xb × Xs => (z.1, z.2.1))
      ((fst ℝ X₁ (Xb × Xs)).prod (fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs))) (y, 0, φ) :=
    ((fst ℝ X₁ (Xb × Xs)).prod (fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs))).hasFDerivAt
  have hx : HasFDerivAt (fun z : X₁ × Xb × Xs => z.2.2) (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)) (y, 0, φ) :=
    (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)).hasFDerivAt
  have h1 := hA.comp (y, 0, φ) hfst
  have h2 : HasFDerivAt (fun z : X₁ × Xb × Xs => D.circleSelfDualDiff z.2.1)
      (D.circleSelfDualDiff ∘L (fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs))) (y, 0, φ) :=
    (D.circleSelfDualDiff ∘L (fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs))).hasFDerivAt
  have hDr : HasFDerivAt D.fiberOperator (fderiv ℝ D.fiberOperator (y, 0)) (y, 0) :=
    (hD.contDiff_fiberOperator.differentiable (by simp) _).hasFDerivAt
  have hl : HasFDerivAt (l 1) (fderiv ℝ (l 1) (y, 0)) (y, 0) := by
    have hS : IsOpen {p : ℝ × X₁ × Xb | (p.1, p.2.1) ∈ U} := hOp.isOpenInvariant.1.preimage (by fun_prop)
    have h := (hOp.contDiffOn.contDiffAt (hS.mem_nhds (show ((1:ℝ), (y, (0:Xb))) ∈ _ from hU))).differentiableAt
      (by simp)
    have h2 : DifferentiableAt ℝ (fun w : X₁ × Xb => ((1 : ℝ), w)) (y, 0) := by fun_prop
    exact (h.comp (y, 0) h2).hasFDerivAt
  have hM := (hDr.add hl).comp (y, 0, φ) hπ
  have h3 := hM.clm_apply hx
  have hE1 : fderiv ℝ (fun w => D.fiberOperator w φ) (y, 0) = (fderiv ℝ D.fiberOperator (y, 0)).flip φ := by
    have := (hDr.clm_apply (hasFDerivAt_const φ (y, 0))).fderiv
    simpa using this
  have hE2 : fderiv ℝ (fun w => l 1 w φ) (y, 0) = (fderiv ℝ (l 1) (y, 0)).flip φ := by
    have := (hl.clm_apply (hasFDerivAt_const φ (y, 0))).fderiv
    simpa using this
  have hq := (D.spinorInner).hasFDerivAt_of_bilinear hx hx
  have hψ : HasDerivAt D.radialProfile (deriv D.radialProfile (D.spinorInner φ φ)) (D.spinorInner φ φ) :=
    (hD.radialProfile_nondegenerate_zero.1.differentiable (by simp) _).hasDerivAt
  have h4 := (hψ.comp_hasFDerivAt (y, 0, φ) hq).smul_const unitVector
  refine (((h1.prodMk (h2.prodMk h3)).prodMk h4)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [deformationEquationPart_apply, hE1, hE2]
  simp
  rw [hD.linearData_spec.spinorInner_symm v.2.2 φ]; congr 1; ring

theorem homotopySystem_linearizedEquation_eq (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l)
    (hV : (𝒢₁.linearPerturbationAt t₁ σ O).IsAdmissible) {y : X₁} {φ : Xs}
    (hy : ((1 : ℝ), y) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet) (hφ : D.spinorInner φ φ = D.profileZero) :
    (D.homotopySystem 𝒢 t σ U l).linearizedEquation 1 (y, 0, φ) = deformationEquationPart D.toLinearPairingData ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) (D.fiberOperator (y, 0) + l 1 (y, 0))
        (fderiv ℝ (fun w => D.fiberOperator w φ) (y, 0) + fderiv ℝ (fun w => l 1 w φ) (y, 0))
        (2 * deriv D.radialProfile D.profileZero) φ := by
  have hyO : y ∈ O := hy.1.2
  have hU : ((1:ℝ), y) ∈ U := hOp.zeroSet_subset hy
  have h := hasFDerivAt_productField (φ := φ) hD hOp (hasFDerivAt_fieldEquation_linearPerturbationAt hV hy.1) hU
  rw [hφ] at h
  have hS : IsOpen {z : X₁ × Xb × Xs | z.1 ∈ D.zeroNeighborhood ∧ D.spinorInner z.2.2 z.2.2 < D.profileBound} :=
    (hD.zeroNeighborhood_isOpen_invariant.1.preimage continuous_fst).inter (isOpen_lt (f := fun z : X₁ × Xb × Xs => D.spinorInner z.2.2 z.2.2) (by fun_prop) continuous_const)
  have hz : (y, (0 : Xb), φ) ∈ {z : X₁ × Xb × Xs | z.1 ∈ D.zeroNeighborhood ∧ D.spinorInner z.2.2 z.2.2 < D.profileBound} :=
    ⟨(hF.subset_domain y hyO).2, by show D.spinorInner φ φ < D.profileBound; rw [hφ]; exact hD.radialProfile_nondegenerate_zero.2.2.1⟩
  refine (h.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [hS.mem_nhds hz] with z hz
  show 𝒢.fieldEquation t z + (((1 : ℝ) • σ z.1, 0, l 1 (z.1, z.2.1) z.2.2), 0) = _
  rw [hD.fieldEquation_eq z hz.1 hz.2]
  simp [ParametrizedGaugeSystem.linearPerturbationAt]

theorem exists_infinitesimalGaugeAction_deformationOperator_eq [Fact OrbitDirectionsEquivariant] [Fact ProductStructureProperties] [Fact HomotopySystemOriented] [Fact OperationsPreserveAdmissibility] [Fact SignedZeroCountEqSumSigns]
    [Fact ApproximableIsClosedIdeal] {R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0}
    {R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0}
    (hG₁ : 𝒢₁.IsOrientedIndexZero R₁) (hG : 𝒢.IsOrientedIndexZero R) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O)
    (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) (y : X₁) (φ : Xs) (hy : ((1 : ℝ), y) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet)
    (hs : Function.Surjective ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y))
    (hL : D.toLinearPairingData.IsComplexLineKernel (D.fiberOperator (y, 0) + l 1 (y, 0)) φ) (hφ : D.spinorInner φ φ = D.profileZero) : ∃ E c ρ,
    D.toLinearPairingData.InfinitesimalGaugeAction ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) (𝒢₁.gaugeFixing t₁ y) (𝒢₁.infinitesimalAction t₁ y) (D.fiberOperator (y, 0) + l 1 (y, 0)) E c φ ρ ∧
    ((D.homotopySystem 𝒢 t σ U l).deformationOperator 1 (y, 0, φ)).prod 0 =
      D.toLinearPairingData.deformationOperator ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) (𝒢₁.gaugeFixing t₁ y) (D.fiberOperator (y, 0) + l 1 (y, 0)) E c φ := by
  have hFG := isOrientedIndexZero_linearPerturbationAt hG₁ hF
  have hyO : y ∈ O := hy.1.2
  have hU : ((1:ℝ), y) ∈ U := hOp.zeroSet_subset hy
  have hΩ₁ : (t₁, y) ∈ 𝒢₁.domain := (hF.subset_domain y hyO).1
  have hDF := homotopySystem_linearizedEquation_eq hD hF hOp hFG.isAdmissible hy hφ
  have hHG := (Fact.out : HomotopySystemOriented) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD
    σ O U l hF hOp
  have hPB := (Fact.out : ProductStructureProperties) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD
  have hΛφ : (D.fiberOperator (y, 0) + l 1 (y, 0)) φ = 0 := (hL.apply_eq_zero_iff φ).2 ⟨1, 0, by simp⟩
  have hz : ((1:ℝ), ((y, 0, φ) : X₁ × Xb × Xs)) ∈ (D.homotopySystem 𝒢 t σ U l).zeroSet :=
    (hHG.2.2 1 (y, 0, φ)).2 ⟨hy, by simp, hΛφ, hφ⟩
  have hOT := ((Fact.out : OrbitDirectionsEquivariant) _ _ _ _ _ (D.homotopySystem 𝒢 t σ U l) hHG.1.isAdmissible).2.2.2.2 1 (y, 0, φ) hz.1
  have hDd := hOT.1 hz.2
  rw [hDF] at hDd
  have hc0 : deriv D.radialProfile D.profileZero ≠ 0 := hD.radialProfile_nondegenerate_zero.2.2.2.2.1.ne
  have hCS := ((Fact.out : SignedZeroCountEqSumSigns) X₁ Y₁ L₁ L₁' G₁ (𝒢₁.linearPerturbationAt t₁ σ O) (fun _ => R₁ t₁) hFG 1).1 y 1 hy hs
  refine ⟨fderiv ℝ (fun w => D.fiberOperator w φ) (y, 0) + fderiv ℝ (fun w => l 1 w φ) (y, 0),
    2 * deriv D.radialProfile D.profileZero, (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)) ∘L 𝒢.infinitesimalAction t (y, 0, φ), ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_,
    hD.gaugeFixing_adjoint y, fun x ξ f => hD.fiber_gaugeFixing_adjoint (y, 0, φ) x ξ f, hD.infinitesimalAction_one_eq_complexStructure (y, 0, φ)⟩, ?_⟩
  · exact isInvertible_of_isInvertible_prod_zero _ hCS.1
  · exact hG₁.isAdmissible.isInvertible_gaugeFixing_comp_infinitesimalAction t₁ y hΩ₁
  · exact (((Fact.out : OrbitDirectionsEquivariant) _ _ _ _ _ (𝒢₁.linearPerturbationAt t₁ σ O) hFG.isAdmissible).2.2.2.2 1 y hy.1).1 hy.2
  · exact ((Fact.out : ApproximableIsClosedIdeal) (X₁ × Xb) Ys Ys).2.1 _ _ ((hD.isFiniteIndex_fiberOperator (y, 0)).2.2.2.2 φ)
      ((hOp.comm_complexStructure_and_isFiniteRankLimit 1 (y, 0) hU).2.2.1 φ)
  · have := hD.radialProfile_nondegenerate_zero.2.2.2.2.1; linarith
  · intro ξ f
    have h := congrArg (fun T : (L₁ × Lb) →L[ℝ] (Y₁ × Yb × Ys) × RealCoordinateSpace 1 => T (ξ, f)) hDd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, deformationEquationPart_apply] at h
    obtain ⟨h1, h2⟩ : (((D.homotopySystem 𝒢 t σ U l).infinitesimalAction 1 (y, 0, φ)) (ξ, f)).1 = 𝒢₁.infinitesimalAction t₁ y ξ ∧
        (((D.homotopySystem 𝒢 t σ U l).infinitesimalAction 1 (y, 0, φ)) (ξ, f)).2.1 = D.functionDifferential f := hPB.1 (y, 0, φ) ξ f
    have h3 := congrArg (fun p => p.1.2.2) h
    have h4 := congrArg (fun p => p.2 0) h
    simp only [Prod.fst_zero, Prod.snd_zero] at h3 h4
    rw [h1, h2] at h3
    have h5 : D.spinorInner φ (((D.homotopySystem 𝒢 t σ U l).infinitesimalAction 1 (y, 0, φ)) (ξ, f)).2.2 = 0 := by simpa [unitVector, hc0] using h4
    exact ⟨h3, h5⟩
  · rw [deformationOperator_eq_prod]
    show (((D.homotopySystem 𝒢 t σ U l).linearizedEquation 1 (y, 0, φ)).prod ((D.homotopySystem 𝒢 t σ U l).gaugeFixing 1 (y, 0, φ))).prod 0 = _
    rw [hDF]
    congr 2
    refine ContinuousLinearMap.ext fun v => ?_
    show 𝒢.gaugeFixing t (y, 0, φ) v = _
    rw [hD.gaugeFixing_eq]; rfl

end DeformationOperatorRegularity

theorem homotopyDeformationAtRegularEnd [Fact OrbitDirectionsEquivariant] [Fact ProductStructureProperties] [Fact HomotopySystemOriented] [Fact OperationsPreserveAdmissibility] [Fact SignedZeroCountEqSumSigns]
    [Fact ApproximableIsClosedIdeal] : HomotopyDeformationAtRegularEnd := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD σ O U l hF hOp y φ hy hs hL hφ
  exact DeformationOperatorRegularity.exists_infinitesimalGaugeAction_deformationOperator_eq hG₁ hG hD hF hOp y φ hy hs hL hφ

instance instFactHomotopyDeformationAtRegularEnd
    [Fact OrbitDirectionsEquivariant] [Fact ProductStructureProperties] [Fact HomotopySystemOriented] [Fact OperationsPreserveAdmissibility] [Fact SignedZeroCountEqSumSigns] [Fact ApproximableIsClosedIdeal] :
    Fact HomotopyDeformationAtRegularEnd := ⟨homotopyDeformationAtRegularEnd⟩

end MonopoleEquations
