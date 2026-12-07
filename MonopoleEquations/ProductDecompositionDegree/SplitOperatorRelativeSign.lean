import MonopoleEquations.ProductDecompositionDegree.PassiveBlockInvertibility
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace PassiveBlockInvertibility
open ContinuousLinearMap

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRankLimit_comp_of_right [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h
theorem isFiniteRankLimit_comp_of_left [Fact ApproximableIsClosedIdeal] {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h
theorem isFiniteRankLimit_prod [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'
theorem isFiniteRankLimit_of_finiteDimensional [Fact ApproximableIsClosedIdeal] (K : E →L[ℝ] F) (h : FiniteDimensional ℝ E ∨ FiniteDimensional ℝ F) :
    IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K h)
theorem isFiniteRankLimit_zero [Fact ApproximableIsClosedIdeal] : IsFiniteRankLimit (0 : E →L[ℝ] F) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 0 isFiniteRank_zero

theorem inverse_apply_apply {T : E →L[ℝ] F} (h : T.IsInvertible) (x : E) : T.inverse (T x) = x := by
  obtain ⟨e, rfl⟩ := h; rw [ContinuousLinearMap.inverse_equiv]; exact e.symm_apply_apply x

theorem isInvertible_prod_zero {T : E →L[ℝ] F} (h : T.IsInvertible) :
    (T.prod (0 : E →L[ℝ] RealCoordinateSpace 0)).IsInvertible := by
  apply isInvertible_of_bijective
  have hb := bijective_of_isInvertible h
  refine ⟨fun x y hxy => hb.1 (congrArg Prod.fst hxy), fun ⟨f, z⟩ => ?_⟩
  obtain ⟨x, hx⟩ := hb.2 f
  exact ⟨x, Prod.ext hx (Subsingleton.elim _ _)⟩
end

section
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys : Type}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁']
  [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb']
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys]
  (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys)

def targetProdReorder : (((Y₁ × L₁') × RealCoordinateSpace 0) × (Yb × Ys × RealCoordinateSpace 1 × Lb')) ≃L[ℝ]
    ((((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0) where
  toFun p := ((((p.1.1.1, p.2.1, p.2.2.1), p.2.2.2.1), (p.1.1.2, p.2.2.2.2)), p.1.2)
  invFun q := (((q.1.1.1.1, q.1.2.1), q.2), (q.1.1.1.2.1, q.1.1.1.2.2, q.1.1.2, q.1.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem splitDeformationOperator_eq_conjugate (A : X₁ →L[ℝ] Y₁) (δ : X₁ →L[ℝ] L₁') (Λ : Xs →L[ℝ] Ys) (φ : Xs) :
    D.splitDeformationOperator A δ Λ φ = conjugate (ContinuousLinearEquiv.refl ℝ (X₁ × Xb × Xs)) targetProdReorder
      (((A.prod δ).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0)).prodMap (passiveBlock D Λ φ)) :=
  ContinuousLinearMap.ext fun _ => rfl

theorem isFiniteRankLimit_sub_operatorWithPairings [Fact ApproximableIsClosedIdeal] {Λ Λ' : Xs →L[ℝ] Ys} (φ φ' : Xs) (hcΛ : IsFiniteRankLimit (Λ' - Λ)) :
    IsFiniteRankLimit (operatorWithPairings D Λ' φ' - operatorWithPairings D Λ φ) := by
  have : operatorWithPairings D Λ' φ' - operatorWithPairings D Λ φ =
      (Λ' - Λ).prod ((D.spinorInner φ' - D.spinorInner φ).prod (D.spinorInner (D.complexStructure φ') - D.spinorInner (D.complexStructure φ))) :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [this]
  exact isFiniteRankLimit_prod hcΛ (isFiniteRankLimit_prod (isFiniteRankLimit_of_finiteDimensional _ (Or.inr inferInstance)) (isFiniteRankLimit_of_finiteDimensional _ (Or.inr inferInstance)))

theorem isFiniteRankLimit_sub_passiveBlock [Fact ApproximableIsClosedIdeal] {Λ Λ' : Xs →L[ℝ] Ys} (φ φ' : Xs) (hcΛ : IsFiniteRankLimit (Λ' - Λ)) :
    IsFiniteRankLimit (passiveBlock D Λ' φ' - passiveBlock D Λ φ) := by
  have : passiveBlock D Λ' φ' - passiveBlock D Λ φ = augmentedDifferentialMap D ∘L (ContinuousLinearMap.inr ℝ Xb (Ys × ℝ × ℝ) ∘L
      ((operatorWithPairings D Λ' φ' - operatorWithPairings D Λ φ) ∘L ContinuousLinearMap.snd ℝ Xb Xs)) := by
    refine ContinuousLinearMap.ext fun ⟨b, x⟩ => ?_
    show augmentedDifferentialMap D (b, operatorWithPairings D Λ' φ' x) - augmentedDifferentialMap D (b, operatorWithPairings D Λ φ x) = augmentedDifferentialMap D (0, operatorWithPairings D Λ' φ' x - operatorWithPairings D Λ φ x)
    rw [← map_sub]; congr 1; exact Prod.ext (sub_self b) rfl
  rw [this]
  exact isFiniteRankLimit_comp_of_right _ (isFiniteRankLimit_comp_of_right _ (isFiniteRankLimit_comp_of_left _ (isFiniteRankLimit_sub_operatorWithPairings D φ φ' hcΛ)))

theorem relativeSign_passiveBlock_eq_one [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignEqOneOfComplexLinear] (hD : D.IsAdmissible) (hI : D.IsNondegenerate)
    {Λ Λ' : Xs →L[ℝ] Ys} {φ φ' : Xs} (hl : D.IsComplexLineKernel Λ φ) (hl' : D.IsComplexLineKernel Λ' φ') (hcΛ : IsFiniteRankLimit (Λ' - Λ)) :
    relativeSign (passiveBlock D Λ φ) (passiveBlock D Λ' φ') = 1 := by
  have hN : (operatorWithPairings D Λ φ).IsInvertible := isInvertible_of_bijective _ (bijective_operatorWithPairings D hD hl)
  have hN' : (operatorWithPairings D Λ' φ').IsInvertible := isInvertible_of_bijective _ (bijective_operatorWithPairings D hD hl')
  have hM := isInvertible_passiveBlock D hD hI hl
  set K := (operatorWithPairings D Λ φ).inverse ∘L operatorWithPairings D Λ' φ' with hK
  have hMK : (passiveBlock D Λ φ).inverse ∘L passiveBlock D Λ' φ' = (1 : Xb →L[ℝ] Xb).prodMap K := by
    refine ContinuousLinearMap.ext fun ⟨b, x⟩ => ?_
    have : passiveBlock D Λ' φ' (b, x) = passiveBlock D Λ φ (b, K x) := by
      rw [passiveBlock_apply, passiveBlock_apply, hK, ContinuousLinearMap.comp_apply, apply_inverse_apply hN]
    rw [ContinuousLinearMap.comp_apply, this, inverse_apply_apply hM]; rfl
  have h1 : (1 : Xb →L[ℝ] Xb) ∈ invertibleCompactPerturbations Xb :=
    ⟨⟨ContinuousLinearEquiv.refl ℝ Xb, rfl⟩, by rw [sub_self]; exact isFiniteRankLimit_zero⟩
  have hKG : K ∈ invertibleCompactPerturbations Xs := by
    refine ⟨(isInvertible_inverse hN).comp hN', ?_⟩
    have : K - 1 = (operatorWithPairings D Λ φ).inverse ∘L (operatorWithPairings D Λ' φ' - operatorWithPairings D Λ φ) := by
      refine ContinuousLinearMap.ext fun x => ?_
      show (operatorWithPairings D Λ φ).inverse (operatorWithPairings D Λ' φ' x) - x = (operatorWithPairings D Λ φ).inverse (operatorWithPairings D Λ' φ' x - operatorWithPairings D Λ φ x)
      rw [map_sub, inverse_apply_apply hN]
    rw [this]; exact isFiniteRankLimit_comp_of_right _ (isFiniteRankLimit_sub_operatorWithPairings D φ φ' hcΛ)
  have hjt : ∀ y : Ys × ℝ × ℝ, (operatorWithPairings D Λ φ).inverse (D.targetComplexStructure y.1, -y.2.2, y.2.1) =
      D.complexStructure ((operatorWithPairings D Λ φ).inverse y) := by
    intro y
    apply (bijective_operatorWithPairings D hD hl).1
    rw [apply_inverse_apply hN, operatorWithPairings_complexStructure D hD hl, apply_inverse_apply hN]
  have hcomm : K ∘L D.complexStructure = D.complexStructure ∘L K := by
    refine ContinuousLinearMap.ext fun x => ?_
    show (operatorWithPairings D Λ φ).inverse (operatorWithPairings D Λ' φ' (D.complexStructure x)) = D.complexStructure ((operatorWithPairings D Λ φ).inverse (operatorWithPairings D Λ' φ' x))
    rw [operatorWithPairings_complexStructure D hD hl' x, hjt]
  have hsK : compactPerturbationSign K = 1 := (Fact.out : SignEqOneOfComplexLinear) Xs D.complexStructure (hD.complexStructure_sq_eq_neg_one.1) K hKG hcomm
  have hs1 : compactPerturbationSign (1 : Xb →L[ℝ] Xb) = 1 := by
    unfold compactPerturbationSign; rw [if_pos (JoinedIn.refl h1)]
  unfold relativeSign
  rw [hMK, (((Fact.out : SignIsLocallyConstantHom) Xb).2.2.2.2 Xs 1 h1 K hKG).2, hs1, hsK, mul_one]

theorem isInvertible_and_relativeSign_splitDeformationOperator [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignEqOneOfComplexLinear] [Fact RelativeSignCalculus] (hD : D.IsAdmissible) (hI : D.IsNondegenerate)
    (A A' : X₁ →L[ℝ] Y₁) (δ δ' : X₁ →L[ℝ] L₁') (Λ Λ' : Xs →L[ℝ] Ys) (φ φ' : Xs)
    (hl : D.IsComplexLineKernel Λ φ) (hl' : D.IsComplexLineKernel Λ' φ') (hP : (A.prod δ).IsInvertible)
    (hP' : (A'.prod δ').IsInvertible) (hcP : IsFiniteRankLimit (A'.prod δ' - A.prod δ)) (hcΛ : IsFiniteRankLimit (Λ' - Λ)) :
    (D.splitDeformationOperator A δ Λ φ).IsInvertible ∧ IsFiniteRankLimit (D.splitDeformationOperator A' δ' Λ' φ' - D.splitDeformationOperator A δ Λ φ) ∧
    relativeSign (D.splitDeformationOperator A δ Λ φ) (D.splitDeformationOperator A' δ' Λ' φ') =
      relativeSign ((A.prod δ).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0)) ((A'.prod δ').prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0)) := by
  set P := (A.prod δ).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0) with hPdef
  set P' := (A'.prod δ').prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0) with hP'def
  have hPi : P.IsInvertible := isInvertible_prod_zero hP
  have hPi' : P'.IsInvertible := isInvertible_prod_zero hP'
  have hcP0 : IsFiniteRankLimit (P' - P) := by
    have : P' - P = (A'.prod δ' - A.prod δ).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0) :=
      ContinuousLinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)
    rw [this]; exact isFiniteRankLimit_prod hcP (isFiniteRankLimit_of_finiteDimensional _ (Or.inr inferInstance))
  have hMi := isInvertible_passiveBlock D hD hI hl
  have hMi' := isInvertible_passiveBlock D hD hI hl'
  have hcM := isFiniteRankLimit_sub_passiveBlock D φ φ' hcΛ
  have hS : (P.prodMap (passiveBlock D Λ φ)).IsInvertible := by
    obtain ⟨e, he⟩ := hPi; obtain ⟨e', he'⟩ := hMi
    exact ⟨e.prodCongr e', by rw [← he, ← he']; rfl⟩
  have hT : (P'.prodMap (passiveBlock D Λ' φ')).IsInvertible := by
    obtain ⟨e, he⟩ := hPi'; obtain ⟨e', he'⟩ := hMi'
    exact ⟨e.prodCongr e', by rw [← he, ← he']; rfl⟩
  have hcST : IsFiniteRankLimit (P'.prodMap (passiveBlock D Λ' φ') - P.prodMap (passiveBlock D Λ φ)) := by
    have : P'.prodMap (passiveBlock D Λ' φ') - P.prodMap (passiveBlock D Λ φ) =
        ((P' - P) ∘L ContinuousLinearMap.fst ℝ X₁ (Xb × Xs)).prod
          ((passiveBlock D Λ' φ' - passiveBlock D Λ φ) ∘L ContinuousLinearMap.snd ℝ X₁ (Xb × Xs)) :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [this]; exact isFiniteRankLimit_prod (isFiniteRankLimit_comp_of_left _ hcP0) (isFiniteRankLimit_comp_of_left _ hcM)
  rw [splitDeformationOperator_eq_conjugate D A δ Λ φ, splitDeformationOperator_eq_conjugate D A' δ' Λ' φ']
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hS
    exact ⟨((ContinuousLinearEquiv.refl ℝ _).symm.trans e).trans targetProdReorder, by
      rw [← he]; rfl⟩
  · have : conjugate (ContinuousLinearEquiv.refl ℝ (X₁ × Xb × Xs)) targetProdReorder (P'.prodMap (passiveBlock D Λ' φ')) -
        conjugate (ContinuousLinearEquiv.refl ℝ (X₁ × Xb × Xs)) targetProdReorder (P.prodMap (passiveBlock D Λ φ)) =
        ((targetProdReorder : (((Y₁ × L₁') × RealCoordinateSpace 0) × (Yb × Ys × RealCoordinateSpace 1 × Lb')) ≃L[ℝ] _) :
          _ →L[ℝ] ((((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0)) ∘L
          ((P'.prodMap (passiveBlock D Λ' φ') - P.prodMap (passiveBlock D Λ φ)) ∘L
            ((ContinuousLinearEquiv.refl ℝ (X₁ × Xb × Xs)).symm : (X₁ × Xb × Xs) →L[ℝ] _)) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [conjugate]
    rw [this]; exact isFiniteRankLimit_comp_of_right _ (isFiniteRankLimit_comp_of_left _ hcST)
  · have hR := (Fact.out : RelativeSignCalculus)
    rw [((hR _ _).2.2 _ _ hS hT hcST).2.1 _ _ (ContinuousLinearEquiv.refl ℝ (X₁ × Xb × Xs)) targetProdReorder,
      ((hR _ _).2.2 _ _ hPi hPi' hcP0).2.2.1 _ _ _ _ hMi hMi' hcM, relativeSign_passiveBlock_eq_one D hD hI hl hl' hcΛ, mul_one]

end
end PassiveBlockInvertibility

theorem splitOperatorRelativeSign_holds [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignEqOneOfComplexLinear] [Fact RelativeSignCalculus] : SplitOperatorRelativeSign := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    D hD hI A A' δ δ' Λ Λ' φ φ' hl hl' hP hP' hcP hcΛ
  exact PassiveBlockInvertibility.isInvertible_and_relativeSign_splitDeformationOperator D hD hI A A' δ δ' Λ Λ' φ φ' hl hl' hP hP' hcP hcΛ

instance instFactSignProductFormula
    [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignEqOneOfComplexLinear] [Fact RelativeSignCalculus] : Fact SplitOperatorRelativeSign := ⟨splitOperatorRelativeSign_holds⟩
end MonopoleEquations
