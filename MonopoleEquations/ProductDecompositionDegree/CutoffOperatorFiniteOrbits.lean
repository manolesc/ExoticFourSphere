import MonopoleEquations.ProductDecompositionDegree.EquivariantOperatorSumDifferentiable
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace EquivariantOperatorFamilySum

lemma exists_isComplexLineKernel_spinorInner_eq {X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
    [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
    [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
    [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
    [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys) (hD : D.IsAdmissible)
    {Λ : Xs →L[ℝ] Ys} {φ : Xs} {c₂ : ℝ} (hc : 0 < c₂) (hL : D.IsComplexLineKernel Λ φ) :
    ∃ φ', D.IsComplexLineKernel Λ φ' ∧ D.spinorInner φ' φ' = c₂ := by
  have hp : 0 < D.spinorInner φ φ := hD.inner_pos_of_ne_zero.1 φ hL.ne_zero
  set c := Real.sqrt (c₂ / D.spinorInner φ φ) with hcdef
  have hcpos : 0 < c := Real.sqrt_pos.2 (div_pos hc hp)
  have hcc : c * c = c₂ / D.spinorInner φ φ := Real.mul_self_sqrt (div_pos hc hp).le
  have hc0 : c ≠ 0 := hcpos.ne'
  refine ⟨c • φ, ⟨hL.comp_complexStructure, hL.surjective, smul_ne_zero hc0 hL.ne_zero, fun x => ?_⟩, ?_⟩
  · rw [hL.apply_eq_zero_iff x]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a / c, b / c, ?_⟩
      rw [map_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hc0, div_mul_cancel₀ _ hc0]
    · rintro ⟨a, b, rfl⟩
      exact ⟨a * c, b * c, by rw [map_smul, smul_smul, smul_smul]⟩
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hcc, div_mul_cancel₀ _ hp.ne']

end EquivariantOperatorFamilySum

open EquivariantOperatorFamilySum in
theorem existsCutoffOperatorFiniteOrbits_of_existsCutoffEquivariantOperator [Fact ApproximableIsClosedIdeal] [Fact OrbitMapOpenSeparated] [Fact OperationsPreserveAdmissibility] [Fact ExistsComplexFiniteRankCorrection] [Fact ExistsCutoffEquivariantOperator] :
    ExistsCutoffOperatorFiniteOrbits := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD σ O hF n y hy hdist
  have hFV : (𝒢₁.linearPerturbationAt t₁ σ O).IsAdmissible :=
    (((Fact.out : OperationsPreserveAdmissibility) X₁ Y₁ L₁ L₁' G₁ 𝒢₁ hG₁.isAdmissible).2.2.2.2 t₁ σ O hF.isOpen hF.action_mem
      (fun x hx => (hF.subset_domain x hx).1) hF.contDiffOn hF.equivariant hF.isFiniteRankLimit_fderiv).1
  have hsep : ∀ i j, i ≠ j → ∀ᶠ z in 𝓝 ((1 : ℝ), y j), ∀ g, z ≠ ((1 : ℝ), 𝒢₁.action t₁ g (y i)) := by
    intro i j hij
    have hne : (𝒢₁.linearPerturbationAt t₁ σ O).toOrbitSpace (1, y j) ≠ (𝒢₁.linearPerturbationAt t₁ σ O).toOrbitSpace (1, y i) := by
      intro h
      obtain ⟨-, g, hg⟩ :=
        (((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ _ hFV).2.2.1 (1, y j) (1, y i)).1 h
      exact hij (hdist j i g hg).symm
    filter_upwards [eventually_toOrbitSpace_ne (Fact.out : OrbitMapOpenSeparated) _ hFV _ _ (hy j).1 (hy i).1 hne] with z hz g hzg
    apply hz
    rw [hzg]
    exact ((((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ _ hFV).2.2.1 ((1 : ℝ), y i) ((1 : ℝ), 𝒢₁.action t₁ g (y i))).2 ⟨rfl, g, rfl⟩).symm
  let N₀ : Fin n → Set (ℝ × X₁) := fun j =>
    {z | (1 : ℝ) / 2 < z.1 ∧ ∀ i, i ≠ j → ∀ g, z ≠ ((1 : ℝ), 𝒢₁.action t₁ g (y i))}
  have hN : ∀ j, N₀ j ∈ 𝓝 ((1 : ℝ), y j) := by
    intro j
    have h1 : ∀ᶠ z : ℝ × X₁ in 𝓝 ((1 : ℝ), y j), (1 : ℝ) / 2 < z.1 :=
      (continuous_fst.tendsto ((1 : ℝ), y j)).eventually (lt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ z : ℝ × X₁ in 𝓝 ((1 : ℝ), y j),
        ∀ i, i ≠ j → ∀ g, z ≠ ((1 : ℝ), 𝒢₁.action t₁ g (y i)) := by
      rw [eventually_all]
      intro i
      by_cases hij : i = j
      · exact Eventually.of_forall fun z h => absurd hij h
      · exact (hsep i j hij).mono fun z hz _ => hz
    exact h1.and h2
  have hK : ∀ j, ∃ (K : Xs →L[ℝ] Ys) (φ : Xs), IsFiniteRank K ∧ K ∘L D.complexStructure = D.targetComplexStructure ∘L K ∧
      Function.Surjective (D.fiberOperator (y j, 0) + K : Xs →L[ℝ] Ys) ∧ φ ≠ 0 ∧
      ∀ x, (D.fiberOperator (y j, 0) + K) x = 0 ↔ ∃ a b : ℝ, x = a • φ + b • D.complexStructure φ := fun j =>
    (Fact.out : ExistsComplexFiniteRankCorrection) Xs Ys D.complexStructure D.targetComplexStructure (D.fiberOperator (y j, 0)) hD.linearData_spec.complexStructure_sq_eq_neg_one.1 hD.linearData_spec.complexStructure_sq_eq_neg_one.2
      (hD.isFiniteIndex_fiberOperator _).2.2.1 (hD.isFiniteIndex_fiberOperator _).1 (hD.isFiniteIndex_fiberOperator _).2.1
  choose K φ hKfin hKcx hKsurj hφ hKker using hK
  have hUl : ∀ j, ∃ U l, D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l ∧ l ((1 : ℝ), y j).1 (((1 : ℝ), y j).2, 0) = K j ∧
      ∀ s w, (s, w.1) ∈ U → l s w ≠ 0 → ∃ g, (s, 𝒢₁.action t₁ g w.1) ∈ N₀ j := fun j =>
    (Fact.out : ExistsCutoffEquivariantOperator) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD σ O hF _ (hy j)
      _ (hN j) (K j) (hKfin j) (hKcx j)
  choose U l hOp hval hsupp using hUl
  have hOpS := isEquivariantOperatorFamily_sum (Fact.out : ApproximableIsClosedIdeal) D 𝒢₁ t₁ σ O hF U l hOp
  have hval1 : ∀ j, (∑ i, l i 1 (y j, 0)) = K j := by
    intro j
    rw [Finset.sum_eq_single j]
    · exact hval j
    · intro i _ hij
      by_contra hne
      obtain ⟨g, hg⟩ := hsupp i 1 (y j, 0) ((hOp i).zeroSet_subset (hy j)) hne
      exact hg.2 j (Ne.symm hij) g rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  have hline : ∀ j, ∃ φ', D.toLinearPairingData.IsComplexLineKernel (D.fiberOperator (y j, 0) + ∑ i, l i 1 (y j, 0)) φ' ∧
      D.spinorInner φ' φ' = D.profileZero := by
    intro j
    rw [hval1 j]
    refine exists_isComplexLineKernel_spinorInner_eq D.toLinearPairingData hD.linearData_spec hD.radialProfile_nondegenerate_zero.2.1 ⟨?_, hKsurj j, hφ j, hKker j⟩
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, (hD.isFiniteIndex_fiberOperator _).2.2.1, hKcx j]
  choose φ' hφ' using hline
  refine ⟨(univ ×ˢ O) ∩ ⋂ j, U j, fun s w => ∑ j, l j s w, φ', hOpS, ?_, fun j => hφ' j⟩
  intro w hw
  apply Finset.sum_eq_zero
  intro j _
  by_contra hne
  obtain ⟨g, hg⟩ := hsupp j 0 w (mem_iInter.1 hw.2 j) hne
  have := hg.1
  norm_num at this

instance instFactAllCutsAdmissible
    [Fact ApproximableIsClosedIdeal] [Fact OrbitMapOpenSeparated] [Fact OperationsPreserveAdmissibility] [Fact ExistsComplexFiniteRankCorrection] [Fact ExistsCutoffEquivariantOperator] : Fact ExistsCutoffOperatorFiniteOrbits :=
  ⟨existsCutoffOperatorFiniteOrbits_of_existsCutoffEquivariantOperator⟩

end MonopoleEquations
