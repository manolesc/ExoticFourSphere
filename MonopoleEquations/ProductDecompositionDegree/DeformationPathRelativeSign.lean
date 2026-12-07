import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationPathRelativeSign
open ContinuousLinearMap
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys]

variable [CompleteSpace X₁] [CompleteSpace Y₁] [CompleteSpace L₁] [CompleteSpace L₁'] [CompleteSpace Xb]
  [CompleteSpace Yb] [CompleteSpace Lb] [CompleteSpace Lb'] [CompleteSpace Xs] [CompleteSpace Ys]

theorem apply_self_nonneg_of_pos {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ y, y ≠ 0 → 0 < q y y) (y : V) : 0 ≤ q y y := by
  by_cases hy : y = 0
  · subst hy; simp
  · exact (h y hy).le

theorem eq_zero_of_apply_self_eq_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ y, y ≠ 0 → 0 < q y y) (y : V) (hy : q y y = 0) : y = 0 := by
  by_contra hne; exact (h y hne).ne' hy

theorem eq_zero_of_mem_kernel_along_segment (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (hD : D.IsAdmissible) (hI : D.IsNondegenerate)
    {A : X₁ →L[ℝ] Y₁} {δ : X₁ →L[ℝ] L₁'} {d : L₁ →L[ℝ] X₁} {Λ : Xs →L[ℝ] Ys}
    {E : (X₁ × Xb) →L[ℝ] Ys} {c : ℝ} {φ : Xs} {ρ : (L₁ × Lb) →L[ℝ] Xs}
    (hP : D.InfinitesimalGaugeAction A δ d Λ E c φ ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u : X₁} {b : Xb} {x : Xs}
    (h1 : A u = 0) (h2 : D.circleSelfDualDiff b = 0) (h3 : Λ x + s • E (u, b) = 0) (h4 : D.spinorInner φ x = 0)
    (h5 : δ u + s • D.spinorPairingGauge φ x = 0)
    (h6 : D.codifferential b + s • D.spinorPairingForm φ x + (1 - s) • (D.spinorInner (D.complexStructure φ) x • D.volumeForm) = 0) :
    u = 0 ∧ b = 0 ∧ x = 0 := by
  obtain ⟨hJ, hsymm, ⟨hpos, hpos₁, hposb⟩, hipJ, hadj, hcplx, ⟨hone0, -⟩, hvol, -, -⟩ := hD
  obtain ⟨hΨ, hlap⟩ := hI
  have hφJ : D.spinorInner φ (D.complexStructure φ) = 0 := by
    have h := hipJ φ (D.complexStructure φ)
    have hJJ : D.complexStructure (D.complexStructure φ) = -φ := by
      have := congrArg (fun T => T φ) hJ.1; simpa using this
    rw [hJJ, map_neg, hsymm (D.complexStructure φ) φ] at h
    linarith
  obtain ⟨eδ, heδ⟩ := hP.isInvertible_comp_differential
  set ξ := eδ.symm (δ u) with hξdef
  have hξ : δ (d ξ) = δ u := by
    have : (eδ : L₁ →L[ℝ] L₁') ξ = δ u := eδ.apply_symm_apply _
    rw [heδ] at this; simpa using this
  have hAd : A (d ξ) = 0 := by have := congrArg (fun T => T ξ) hP.comp_differential_eq_zero; simpa using this
  obtain ⟨eA, heA⟩ := hP.isInvertible_prod
  have hu : u = d ξ := by
    have : (A.prod δ) u = (A.prod δ) (d ξ) := by simp [h1, hAd, hξ]
    rw [← heA] at this; exact eA.injective this
  obtain ⟨eL, heL⟩ := hlap
  set f := eL.symm (D.codifferential b) with hfdef
  have hf : D.augmentedSecondOrderOperator f = D.codifferential b := by rw [← heL]; exact eL.apply_symm_apply _
  simp only [LinearPairingData.augmentedSecondOrderOperator, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply] at hf
  obtain ⟨eΨ, heΨ⟩ := hΨ
  have hdd : D.circleSelfDualDiff (D.functionDifferential f) = 0 := by have := congrArg (fun T => T f) hcplx; simpa using this
  have hb : b = D.functionDifferential f := by
    have : D.augmentedFormOperator (b - D.functionDifferential f, -(D.circlePairing D.volumeForm f)) = D.augmentedFormOperator 0 := by
      simp only [LinearPairingData.augmentedFormOperator, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_zero,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_sub, h2, hdd]
      rw [← hf]
      ext <;> simp
    rw [← heΨ] at this
    have h' := congrArg Prod.fst (eΨ.injective this)
    simpa [sub_eq_zero] using h'
  have hρ := hP.action_mem_ker ξ f
  rw [← hu, ← hb] at hρ
  have hΛ : Λ (x - s • ρ (ξ, f)) = 0 := by
    have : Λ (ρ (ξ, f)) = -E (u, b) := eq_neg_of_add_eq_zero_left hρ.1
    rw [map_sub, map_smul, this, smul_neg, sub_neg_eq_add]; exact h3
  obtain ⟨a, a', hx⟩ := (hP.isComplexLineKernel.apply_eq_zero_iff _).1 hΛ
  have hφφ : 0 < D.spinorInner φ φ := hpos φ hP.isComplexLineKernel.ne_zero
  have ha : a = 0 := by
    have h := congrArg (D.spinorInner φ) hx
    simp only [map_sub, map_smul, map_add, h4, hρ.2, hφJ, smul_eq_mul] at h
    have : a * D.spinorInner φ φ = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hφφ.ne'
  rw [ha, zero_smul, zero_add] at hx
  have hone := congrArg (fun y => D.circlePairing y D.constOne) h6
  have hadj1 := hP.pairing_spinor_eq_inner_action x 0 D.constOne
  rw [hP.action_constOne] at hadj1
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, map_zero, zero_apply] at hone hadj1
  rw [hadj, hone0, map_zero] at hone
  have hxJ : D.spinorInner x (D.complexStructure φ) = 0 := by
    have hpos' : 0 < s + (1 - s) * D.circlePairing D.volumeForm D.constOne := by
      rcases hs.1.eq_or_lt with h | h
      · subst h; simpa using hvol
      · have := mul_nonneg (sub_nonneg.2 hs.2) hvol.le; linarith
    have hs' : D.spinorInner (D.complexStructure φ) x = D.spinorInner x (D.complexStructure φ) := hsymm _ _
    have : D.spinorInner x (D.complexStructure φ) * (s + (1 - s) * D.circlePairing D.volumeForm D.constOne) = 0 := by
      rw [hs'] at hone; linear_combination hone - s * hadj1
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hpos'.ne'
  have hA5 := congrArg (fun y => D.factorPairing y ξ) h5
  have hB6 := congrArg (fun y => D.circlePairing y f) h6
  have hadj2 := hP.pairing_spinor_eq_inner_action x ξ f
  have hadjA := hP.pairing_adjoint_eq_inner u ξ
  rw [← hu] at hadjA
  have hadjB := hadj b f
  rw [← hb] at hadjB
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, map_zero, zero_apply] at hA5 hB6
  have hsρ : s * D.spinorInner x (ρ (ξ, f)) = D.spinorInner x x := by
    have : s • ρ (ξ, f) = x - a' • D.complexStructure φ := by rw [← hx]; abel
    rw [← smul_eq_mul, ← map_smul, this, map_sub, map_smul, hxJ]; simp
  have hJx : D.spinorInner (D.complexStructure φ) x = 0 := by rw [hsymm]; exact hxJ
  rw [hJx] at hB6
  have hsum : D.factorInner u u + D.circleInner b b + D.spinorInner x x = 0 := by
    linear_combination hA5 + hB6 - hadjA - hadjB - s * hadj2 - hsρ
  have n1 := apply_self_nonneg_of_pos _ hpos₁ u
  have n2 := apply_self_nonneg_of_pos _ hposb b
  have n3 := apply_self_nonneg_of_pos _ hpos x
  exact ⟨eq_zero_of_apply_self_eq_zero _ hpos₁ u (by linarith), eq_zero_of_apply_self_eq_zero _ hposb b (by linarith),
    eq_zero_of_apply_self_eq_zero _ hpos x (by linarith)⟩

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  have : (0 : E →L[ℝ] F).range = ⊥ := by
    ext y; simp
  rw [this]; infer_instance

theorem isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := subset_closure isFiniteRank_zero

theorem isFiniteRankLimit_prod [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prod K') := ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'

theorem isFiniteRankLimit_comp_of_left [Fact ApproximableIsClosedIdeal] {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

theorem isFiniteRankLimit_add [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

theorem isFiniteRankLimit_smulRight [Fact ApproximableIsClosedIdeal] (f : E →L[ℝ] ℝ) (v : F) : IsFiniteRankLimit (f.smulRight v) := by
  have hI := (Fact.out : ApproximableIsClosedIdeal) ℝ F F
  have h1 : IsFiniteRankLimit ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    hI.1 _ (hI.2.2.2.2.2.2.2.2 _ (Or.inl inferInstance))
  have h2 := isFiniteRankLimit_comp_of_left f h1
  convert h2 using 1
  ext y; simp
end

theorem isFiniteRankLimit_deformationOperator_sub_split [Fact ApproximableIsClosedIdeal] (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (A : X₁ →L[ℝ] Y₁)
    (δ : X₁ →L[ℝ] L₁') (Λ : Xs →L[ℝ] Ys) (E : (X₁ × Xb) →L[ℝ] Ys) (c : ℝ) (φ : Xs)
    (hE : IsFiniteRankLimit E) (hδ : IsFiniteRankLimit (D.spinorPairingGauge φ)) (hm : IsFiniteRankLimit (D.spinorPairingForm φ)) :
    IsFiniteRankLimit (D.deformationOperator A δ Λ E c φ - D.splitDeformationOperator A δ Λ φ) := by
  have key : D.deformationOperator A δ Λ E c φ - D.splitDeformationOperator A δ Λ φ =
    ((((0 : (X₁ × Xb × Xs) →L[ℝ] Y₁).prod ((0 : (X₁ × Xb × Xs) →L[ℝ] Yb).prod
      (E ∘L ((fst ℝ X₁ (Xb × Xs)).prod (fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)))))).prod
      (((c + 1) • (D.spinorInner φ ∘L (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)))).smulRight unitVector)).prod
      ((D.spinorPairingGauge φ ∘L (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs))).prod
        (D.spinorPairingForm φ ∘L (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)) +
          (-(D.spinorInner (D.complexStructure φ) ∘L (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)))).smulRight D.volumeForm))).prod
      (0 : (X₁ × Xb × Xs) →L[ℝ] RealCoordinateSpace 0) := by
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨p, q, r⟩ := z
    simp [LinearPairingData.deformationOperator, LinearPairingData.splitDeformationOperator]
    constructor <;> module
  rw [key]
  exact isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_prod isFiniteRankLimit_zero (isFiniteRankLimit_prod isFiniteRankLimit_zero (isFiniteRankLimit_comp_of_left _ hE)))
    (isFiniteRankLimit_smulRight _ _)) (isFiniteRankLimit_prod (isFiniteRankLimit_comp_of_left _ hδ) (isFiniteRankLimit_add (isFiniteRankLimit_comp_of_left _ hm) (isFiniteRankLimit_smulRight _ _))))
    isFiniteRankLimit_zero

theorem injective_convexCombination_split_deformation (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (hD : D.IsAdmissible) (hI : D.IsNondegenerate)
    {A : X₁ →L[ℝ] Y₁} {δ : X₁ →L[ℝ] L₁'} {d : L₁ →L[ℝ] X₁} {Λ : Xs →L[ℝ] Ys}
    {E : (X₁ × Xb) →L[ℝ] Ys} {c : ℝ} {φ : Xs} {ρ : (L₁ × Lb) →L[ℝ] Xs}
    (hP : D.InfinitesimalGaugeAction A δ d Λ E c φ ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective ((1 - s) • D.splitDeformationOperator A δ Λ φ + s • D.deformationOperator A δ Λ E c φ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, b, x⟩ hz
  have h1 := congrArg (fun w => w.1.1.1.1) hz
  have h2 := congrArg (fun w => w.1.1.1.2.1) hz
  have h3 := congrArg (fun w => w.1.1.1.2.2) hz
  have h4 := congrArg (fun w => w.1.1.2 0) hz
  have h5 := congrArg (fun w => w.1.2.1) hz
  have h6 := congrArg (fun w => w.1.2.2) hz
  simp [LinearPairingData.splitDeformationOperator, LinearPairingData.deformationOperator, unitVector] at h1 h2 h3 h4 h5 h6
  have h1' : A u = 0 := by rw [← h1]; module
  have h2' : D.circleSelfDualDiff b = 0 := by rw [← h2]; module
  have h3' : Λ x + s • E (u, b) = 0 := by rw [← h3]; module
  have h5' : δ u + s • D.spinorPairingGauge φ x = 0 := by rw [← h5]; module
  have h6' : D.codifferential b + s • D.spinorPairingForm φ x + (1 - s) • (D.spinorInner (D.complexStructure φ) x • D.volumeForm) = 0 := by rw [← h6]; module
  have hk : s * c - (1 - s) < 0 := by
    rcases hs.1.eq_or_lt with h | h
    · subst h; norm_num
    · nlinarith [mul_neg_of_pos_of_neg h hP.coeff_neg, hs.2]
  have h4' : D.spinorInner φ x = 0 := by
    have : (s * c - (1 - s)) * D.spinorInner φ x = 0 := by linear_combination h4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hk.ne
    · exact h
  obtain ⟨rfl, rfl, rfl⟩ := eq_zero_of_mem_kernel_along_segment D hD hI hP hs h1' h2' h3' h4' h5' h6'
  rfl

theorem deformationOperator_isInvertible_relativeSign_eq_one [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact RelativeSignConstantOnPaths] [Fact SplitOperatorRelativeSign]
    (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (hD : D.IsAdmissible) (hI : D.IsNondegenerate)
    {A : X₁ →L[ℝ] Y₁} {δ : X₁ →L[ℝ] L₁'} {d : L₁ →L[ℝ] X₁} {Λ : Xs →L[ℝ] Ys}
    {E : (X₁ × Xb) →L[ℝ] Ys} {c : ℝ} {φ : Xs} {ρ : (L₁ × Lb) →L[ℝ] Xs}
    (hP : D.InfinitesimalGaugeAction A δ d Λ E c φ ρ) :
    (D.deformationOperator A δ Λ E c φ).IsInvertible ∧ IsFiniteRankLimit (D.deformationOperator A δ Λ E c φ - D.splitDeformationOperator A δ Λ φ) ∧
      relativeSign (D.splitDeformationOperator A δ Λ φ) (D.deformationOperator A δ Λ E c φ) = 1 := by
  have hB := (Fact.out : SplitOperatorRelativeSign) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys D hD hI A A δ δ Λ Λ φ φ
    hP.isComplexLineKernel hP.isComplexLineKernel hP.isInvertible_prod hP.isInvertible_prod (by simpa using isFiniteRankLimit_zero) (by simpa using isFiniteRankLimit_zero)
  have hC := isFiniteRankLimit_deformationOperator_sub_split D A δ Λ E c φ hP.isFiniteRankLimit_coupling (hD.isFiniteRankLimit_spinorPairing φ).1 (hD.isFiniteRankLimit_spinorPairing φ).2
  have hInd := ((Fact.out : IndexCalculus) _ _ (D.splitDeformationOperator A δ Λ φ)).1 hB.1
  have hR := ((Fact.out : RelativeSignConstantOnPaths) _ _).2 (D.splitDeformationOperator A δ Λ φ) (D.deformationOperator A δ Λ E c φ) hInd.1 hInd.2 hC
    (fun s hs => injective_convexCombination_split_deformation D hD hI hP hs)
  exact ⟨hR.2.1, hC, hR.2.2⟩
end DeformationPathRelativeSign

theorem deformationHomotopicToSplit_holds [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact RelativeSignConstantOnPaths] [Fact SplitOperatorRelativeSign] : DeformationHomotopicToSplit := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    D hD hI A δ d Λ E c φ ρ hP
  exact DeformationPathRelativeSign.deformationOperator_isInvertible_relativeSign_eq_one D hD hI hP

instance instFactDeformationHomotopicToSplit
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact RelativeSignConstantOnPaths] [Fact SplitOperatorRelativeSign] : Fact DeformationHomotopicToSplit := ⟨deformationHomotopicToSplit_holds⟩
end MonopoleEquations
