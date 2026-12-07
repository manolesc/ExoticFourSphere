import MonopoleEquations.ProductDecompositionDegree.AugmentedCircleOperators
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionIndex
open ContinuousLinearMap

theorem fst_realCoordinateSpace_zero_isInvertible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (fst ℝ E (RealCoordinateSpace 0)).IsInvertible := by
  refine isInvertible_of_bijective _ ⟨?_, ?_⟩
  · rintro ⟨a, v⟩ ⟨a', v'⟩ h
    simp only [coe_fst'] at h
    rw [h, realCoordinateSpace_zero_eq_zero v, realCoordinateSpace_zero_eq_zero v']
  · intro w; exact ⟨(w, 0), rfl⟩

section
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [Group G₁] [Group G]
  [CompleteSpace X₁] [CompleteSpace Y₁] [CompleteSpace L₁] [CompleteSpace L₁']
  [CompleteSpace Xb] [CompleteSpace Yb] [CompleteSpace Lb] [CompleteSpace Lb']
  [CompleteSpace Xs] [CompleteSpace Ys]
  (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
  (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)

theorem exists_ne_zero_spinorInner_self_lt_profileBound (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (w : X₁ × Xb) : ∃ x : Xs, x ≠ 0 ∧ D.spinorInner x x < D.profileBound := by
  obtain ⟨hF, hi, -⟩ := hD.isFiniteIndex_fiberOperator w
  have hk : 0 < Module.finrank ℝ (D.fiberOperator w).ker := by
    unfold index at hi; omega
  have := hF.finiteDimensional_ker
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  have hv0 : (v : Xs) ≠ 0 := fun h => hv (Subtype.ext h)
  have ha : 0 < D.spinorInner v v := hD.linearData_spec.inner_pos_of_ne_zero.1 _ hv0
  have hc : 0 < D.profileBound := lt_trans hD.radialProfile_nondegenerate_zero.2.1 hD.radialProfile_nondegenerate_zero.2.2.1
  set a := D.spinorInner v v
  set s := min 1 (D.profileBound / (2 * a))
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ D.profileBound / (2 * a) := min_le_right _ _
  have e : D.profileBound / (2 * a) * a = D.profileBound / 2 := by field_simp
  have hsa : s * a ≤ D.profileBound / 2 := by
    have := mul_le_mul_of_nonneg_right hs2 ha.le
    rw [e] at this; exact this
  refine ⟨s • (v : Xs), smul_ne_zero hs0.ne' hv0, ?_⟩
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem circleOperators_isFiniteIndex_and_index [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] [Fact IndexCalculus] [Fact IndexStability] [Fact ProductStructureProperties]
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0)
    (h₁ : 𝒢₁.IsOrientedIndexZero R₁) (h : 𝒢.IsOrientedIndexZero R) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (y : X₁) (hyO : y ∈ D.zeroNeighborhood)
    (hyΩ : (t₁, y) ∈ 𝒢₁.domain) :
    (IsFiniteIndex (D.circleSelfDualDiff.prod D.codifferential) ∧ index (D.circleSelfDualDiff.prod D.codifferential) = -1) ∧
      (IsFiniteIndex (D.codifferential ∘L D.functionDifferential) ∧ index (D.codifferential ∘L D.functionDifferential) = 0) := by
  have hv := h.isAdmissible
  have hv₁ := h₁.isAdmissible
  have PB := (Fact.out : ProductStructureProperties) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R h₁ h hD
  obtain ⟨x, hx0, hxc⟩ := exists_ne_zero_spinorInner_self_lt_profileBound D 𝒢₁ t₁ 𝒢 t hD (y, 0)
  set z : X₁ × Xb × Xs := (y, 0, x) with hz
  have hzΩ : (t, z) ∈ 𝒢.domain := PB.2.1 z hyO hyΩ hx0
  set u := fst ℝ X₁ (Xb × Xs) with hu
  set b := fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs) with hb
  set xp := snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs) with hxp
  set w := u.prod b with hw
  have hlap : IsFiniteIndex (D.codifferential ∘L D.functionDifferential) ∧ index (D.codifferential ∘L D.functionDifferential) = 0 := by
    set ρ := xp ∘L 𝒢.infinitesimalAction t z
    set Kl : (L₁ × Lb) →L[ℝ] (L₁' × Lb') := (D.spinorPairingGauge x ∘L ρ).prod (D.spinorPairingForm x ∘L ρ)
    have hKl : IsFiniteRankLimit Kl := isFiniteRankLimit_prod (isFiniteRankLimit_comp_clm _ (hD.linearData_spec.isFiniteRankLimit_spinorPairing x).1) (isFiniteRankLimit_comp_clm _ (hD.linearData_spec.isFiniteRankLimit_spinorPairing x).2)
    have e : 𝒢.gaugeFixing t z ∘L 𝒢.infinitesimalAction t z = (𝒢₁.gaugeFixing t₁ y ∘L 𝒢₁.infinitesimalAction t₁ y).prodMap (D.codifferential ∘L D.functionDifferential) + Kl := by
      refine ContinuousLinearMap.ext fun ⟨ξ, f⟩ => ?_
      have h1 := (PB.1 z ξ f).1
      have h2 := (PB.1 z ξ f).2
      simp only [comp_apply, add_apply, coe_prodMap', Prod.map_apply, prod_apply, Kl, ρ, hD.gaugeFixing_eq, h1, h2]
      simp [hxp, hz]
    have hN : IsFiniteIndex ((𝒢₁.gaugeFixing t₁ y ∘L 𝒢₁.infinitesimalAction t₁ y).prodMap (D.codifferential ∘L D.functionDifferential)) ∧
        index ((𝒢₁.gaugeFixing t₁ y ∘L 𝒢₁.infinitesimalAction t₁ y).prodMap (D.codifferential ∘L D.functionDifferential)) = 0 := by
      refine isFiniteIndex_and_index_eq_zero_of_sub_isFiniteRankLimit (hv.isInvertible_gaugeFixing_comp_infinitesimalAction t z hzΩ) ?_
      rw [e, sub_add_cancel_left]; exact isFiniteRankLimit_neg hKl
    have hR := isFiniteIndex_of_prodMap_right hN.1
    have h0 := isFiniteIndex_and_index_eq_zero_of_isInvertible (hv₁.isInvertible_gaugeFixing_comp_infinitesimalAction t₁ y hyΩ)
    have hs := isFiniteIndex_prodMap_and_index_prodMap_eq_add h0.1 hR
    refine ⟨hR, ?_⟩
    rw [hN.2, h0.2, zero_add] at hs; exact hs.2.symm
  refine ⟨?_, hlap⟩
  set Floc : X₁ × Xb × Xs → (Y₁ × Yb × Ys) × RealCoordinateSpace 1 := fun z' =>
    ((𝒢₁.fieldEquation t₁ (u z'), D.circleSelfDualDiff (b z'), D.fiberOperator (w z') (xp z')), D.radialProfile (D.spinorInner (xp z') (xp z')) • unitVector) with hFloc
  have hcont : Continuous fun z' : X₁ × Xb × Xs => D.spinorInner z'.2.2 z'.2.2 :=
    D.spinorInner.continuous₂.comp (continuous_snd.comp continuous_snd |>.prodMk (continuous_snd.comp continuous_snd))
  have hU : IsOpen {z' : X₁ × Xb × Xs | z'.1 ∈ D.zeroNeighborhood ∧ D.spinorInner z'.2.2 z'.2.2 < D.profileBound} :=
    (hD.zeroNeighborhood_isOpen_invariant.1.preimage continuous_fst).inter (isOpen_lt hcont continuous_const)
  have hzU : z ∈ {z' : X₁ × Xb × Xs | z'.1 ∈ D.zeroNeighborhood ∧ D.spinorInner z'.2.2 z'.2.2 < D.profileBound} := ⟨hyO, hxc⟩
  have hEq : 𝒢.fieldEquation t =ᶠ[𝓝 z] Floc :=
    Filter.eventually_of_mem (hU.mem_nhds hzU) (fun z' hz' => by
      rw [hD.fieldEquation_eq z' hz'.1 hz'.2]; rfl)
  have hF1 : HasFDerivAt (𝒢₁.fieldEquation t₁) (𝒢₁.linearizedEquation t₁ y) y := by
    have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × X₁ => 𝒢₁.fieldEquation p.1 p.2) (t₁, y) :=
      hv₁.contDiffOn_equation.contDiffAt (hv₁.isOpen_domain.mem_nhds hyΩ)
    have hd := hcd.differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (𝒢₁.fieldEquation t₁) y :=
      hd.comp y ((differentiableAt_const t₁).prodMk differentiableAt_id)
    exact hd'.hasFDerivAt
  have hDr : HasFDerivAt D.fiberOperator (fderiv ℝ D.fiberOperator (y, 0)) (y, 0) :=
    (hD.contDiff_fiberOperator.differentiable (by simp) _).hasFDerivAt
  set gRad : X₁ × Xb × Xs → RealCoordinateSpace 1 := fun z' => D.radialProfile (D.spinorInner (xp z') (xp z')) • unitVector with hgRad_def
  have hgRad : DifferentiableAt ℝ gRad z := by
    have h1 : DifferentiableAt ℝ (fun z' => D.spinorInner (xp z') (xp z')) z :=
      ((D.spinorInner ∘L xp).differentiableAt).clm_apply xp.differentiableAt
    exact ((hD.radialProfile_nondegenerate_zero.1.differentiable (by simp) _).comp z h1).smul_const unitVector
  set Cr : (X₁ × Xb × Xs) →L[ℝ] Ys := ((fderiv ℝ D.fiberOperator (y, 0)).comp w).flip x with hCr
  have h3 : HasFDerivAt (fun z' => D.fiberOperator (w z') (xp z')) ((D.fiberOperator (y, 0)).comp xp + Cr) z :=
    (hDr.comp z w.hasFDerivAt).clm_apply xp.hasFDerivAt
  have hall : HasFDerivAt Floc (((𝒢₁.linearizedEquation t₁ y ∘L u).prod ((D.circleSelfDualDiff ∘L b).prod
      ((D.fiberOperator (y, 0)).comp xp + Cr))).prod (fderiv ℝ gRad z)) z :=
    ((hF1.comp z u.hasFDerivAt).prodMk (((D.circleSelfDualDiff ∘L b).hasFDerivAt).prodMk h3)).prodMk hgRad.hasFDerivAt
  have hDF : 𝒢.linearizedEquation t z = (((𝒢₁.linearizedEquation t₁ y ∘L u).prod ((D.circleSelfDualDiff ∘L b).prod
      ((D.fiberOperator (y, 0)).comp xp + Cr))).prod (fderiv ℝ gRad z)) := by
    unfold ParametrizedGaugeSystem.linearizedEquation; rw [hEq.fderiv_eq]; exact hall.fderiv
  have hCrC : IsFiniteRankLimit Cr := by
    have hx := (hD.isFiniteIndex_fiberOperator (y, 0)).2.2.2.2 x
    have e : fderiv ℝ (fun w' => D.fiberOperator w' x) (y, 0) = (fderiv ℝ D.fiberOperator (y, 0)).flip x := by
      have := hDr.clm_apply (hasFDerivAt_const x (y, 0))
      rw [this.fderiv]; simp
    have e2 : Cr = fderiv ℝ (fun w' => D.fiberOperator w' x) (y, 0) ∘L w := by
      rw [e, hCr]; exact ContinuousLinearMap.ext fun v => rfl
    rw [e2]; exact isFiniteRankLimit_comp_clm _ hx
  have hδ : 𝒢.gaugeFixing t z = (𝒢₁.gaugeFixing t₁ y ∘L u + D.spinorPairingGauge x ∘L xp).prod (D.codifferential ∘L b + D.spinorPairingForm x ∘L xp) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hD.gaugeFixing_eq z v]; rfl
  set M : (X₁ × Xb × Xs) →L[ℝ] ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb') :=
    (((𝒢₁.linearizedEquation t₁ y ∘L u).prod ((D.circleSelfDualDiff ∘L b).prod (D.fiberOperator (y, 0) ∘L xp))).prod 0).prod
      ((𝒢₁.gaugeFixing t₁ y ∘L u).prod (D.codifferential ∘L b)) with hM
  have hTM : 𝒢.deformationOperator t z - M = (((0 : (X₁ × Xb × Xs) →L[ℝ] Y₁).prod
      ((0 : (X₁ × Xb × Xs) →L[ℝ] Yb).prod Cr)).prod (fderiv ℝ gRad z)).prod
      ((D.spinorPairingGauge x ∘L xp).prod (D.spinorPairingForm x ∘L xp)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [ParametrizedGaugeSystem.deformationOperator, hDF, hδ, hM]
  have hK : IsFiniteRankLimit (𝒢.deformationOperator t z - M) := by
    rw [hTM]
    exact isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_prod isFiniteRankLimit_zero (isFiniteRankLimit_prod isFiniteRankLimit_zero hCrC)) (isFiniteRankLimit_of_finiteDimensional _ (Or.inr inferInstance)))
      (isFiniteRankLimit_prod (isFiniteRankLimit_comp_clm _ (hD.linearData_spec.isFiniteRankLimit_spinorPairing x).1) (isFiniteRankLimit_comp_clm _ (hD.linearData_spec.isFiniteRankLimit_spinorPairing x).2))
  have hOri := h.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub t z hzΩ
  have hM' : IsFiniteIndex (M.prod (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0)) ∧
      index (M.prod (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0)) = 0 := by
    refine isFiniteIndex_and_index_eq_zero_of_sub_isFiniteRankLimit hOri.1 ?_
    have e0 : M.prod (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0) =
        (𝒢.deformationOperator t z).prod 0 - (𝒢.deformationOperator t z - M).prod (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0) := by
      refine ContinuousLinearMap.ext fun v => ?_; simp
    have e : M.prod (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0) - R t =
        ((𝒢.deformationOperator t z).prod 0 - R t) + -((𝒢.deformationOperator t z - M).prod (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0)) := by
      rw [e0]; abel
    rw [e]; exact isFiniteRankLimit_add hOri.2 (isFiniteRankLimit_neg (isFiniteRankLimit_prod hK isFiniteRankLimit_zero))
  set A := ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')
  set cY : (A × RealCoordinateSpace 0) →L[ℝ] (Y₁ × Yb × Ys) :=
    fst ℝ (Y₁ × Yb × Ys) (RealCoordinateSpace 1) ∘L fst ℝ ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁' × Lb') ∘L fst ℝ A (RealCoordinateSpace 0)
  set cR : (A × RealCoordinateSpace 0) →L[ℝ] RealCoordinateSpace 1 :=
    snd ℝ (Y₁ × Yb × Ys) (RealCoordinateSpace 1) ∘L fst ℝ ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁' × Lb') ∘L fst ℝ A (RealCoordinateSpace 0)
  set cL : (A × RealCoordinateSpace 0) →L[ℝ] (L₁' × Lb') :=
    snd ℝ ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁' × Lb') ∘L fst ℝ A (RealCoordinateSpace 0)
  set f : (A × RealCoordinateSpace 0) →L[ℝ] (((Y₁ × L₁') × RealCoordinateSpace 0) × ((Yb × Lb') × Ys)) × RealCoordinateSpace 1 :=
    (((((fst ℝ Y₁ (Yb × Ys) ∘L cY).prod (fst ℝ L₁' Lb' ∘L cL)).prod (0 : (A × RealCoordinateSpace 0) →L[ℝ] RealCoordinateSpace 0)).prod
      (((fst ℝ Yb Ys ∘L snd ℝ Y₁ (Yb × Ys) ∘L cY).prod (snd ℝ L₁' Lb' ∘L cL)).prod
        (snd ℝ Yb Ys ∘L snd ℝ Y₁ (Yb × Ys) ∘L cY))).prod cR) with hf
  have hfi : f.IsInvertible := by
    refine isInvertible_of_bijective f ⟨?_, ?_⟩
    · rintro ⟨⟨⟨⟨y1, yb, ys⟩, r⟩, ⟨l1, lb⟩⟩, v⟩ ⟨⟨⟨⟨y1', yb', ys'⟩, r'⟩, ⟨l1', lb'⟩⟩, v'⟩ hh
      simp [hf, cY, cR, cL] at hh
      obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hh
      rw [realCoordinateSpace_zero_eq_zero v, realCoordinateSpace_zero_eq_zero v']
    · rintro ⟨⟨⟨⟨y1, l1⟩, v⟩, ⟨⟨yb, lb⟩, ys⟩⟩, r⟩
      refine ⟨((((y1, yb, ys), r), (l1, lb)), 0), ?_⟩
      rw [realCoordinateSpace_zero_eq_zero v]; simp [hf, cY, cR, cL]
  set N := ((𝒢₁.deformationOperator t₁ y).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0)).prodMap ((D.circleSelfDualDiff.prod D.codifferential).prodMap (D.fiberOperator (y, 0)))
    with hN
  have eN : stabilization N 0 1 = f ∘L M.prod (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0) ∘L fst ℝ (X₁ × Xb × Xs) (RealCoordinateSpace 0) := by
    refine ContinuousLinearMap.ext fun ⟨⟨u0, b0, x0⟩, r⟩ => ?_
    simp [stabilization, hN, hf, hM, cY, cR, cL, ParametrizedGaugeSystem.deformationOperator, hu, hb, hxp]
  have hst : IsFiniteIndex (stabilization N 0 1) ∧ index (stabilization N 0 1) = 0 := by
    rw [eN]
    have := isFiniteIndex_and_index_comp_isInvertible_eq f (fst ℝ (X₁ × Xb × Xs) (RealCoordinateSpace 0)) hM'.1 hfi fst_realCoordinateSpace_zero_isInvertible
    exact ⟨this.1, this.2.trans hM'.2⟩
  have hNf : IsFiniteIndex N := isFiniteIndex_of_prodMap_left (T := N) (S := (0 : RealCoordinateSpace 0 →L[ℝ] RealCoordinateSpace 1)) hst.1
  have hindN := (isFiniteIndex_stabilization_and_index_eq hNf 0 1).2
  rw [hst.2] at hindN
  have hBD := isFiniteIndex_of_prodMap_right hNf
  have hB := isFiniteIndex_of_prodMap_left hBD
  have hT1 := isFiniteIndex_and_index_eq_zero_of_sub_isFiniteRankLimit (h₁.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub t₁ y hyΩ).1 (h₁.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub t₁ y hyΩ).2
  have hDr0 := hD.isFiniteIndex_fiberOperator (y, 0)
  have i1 := isFiniteIndex_prodMap_and_index_prodMap_eq_add hB hDr0.1
  have i2 := isFiniteIndex_prodMap_and_index_prodMap_eq_add hT1.1 i1.1
  refine ⟨hB, ?_⟩
  have e2 := hDr0.2.1
  rw [← hN] at i2
  push_cast at hindN
  linarith [i1.2, i2.2, hT1.2]

end
end ProductDecompositionIndex
end MonopoleEquations
