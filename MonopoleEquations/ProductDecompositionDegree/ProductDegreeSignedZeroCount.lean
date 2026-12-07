import MonopoleEquations.ProductDecompositionDegree.ProductDegreeHomotopyOrbits
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionDegree
open ParametrizedGaugeSystem ContinuousLinearMap

section
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type}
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
  [Group G₁] [Group G]
  {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G} {t : ℝ}
  {R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0}
  {R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0}

theorem exists_hasDegree_sign_mul_signedZeroCount [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] [Fact OrbitMapOpenSeparated] [Fact SignedZeroCountEqSumSigns] [Fact ProductInvertibleCoulombGauge]
    [Fact ExistsCutoffOperatorFiniteOrbits] [Fact HomotopySystemOriented] [Fact HomotopyZeroSetCompact] [Fact HomotopyDeformationAtRegularEnd] [Fact DeformationHomotopicToSplit] [Fact SplitOperatorRelativeSign]
    (h₁ : 𝒢₁.IsOrientedIndexZero R₁) (h : 𝒢.IsOrientedIndexZero R) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t)
    {σ : X₁ → Y₁} {O : Set X₁} (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hO : O.Nonempty)
    (h2 : (𝒢₁.linearPerturbationAt t₁ σ O).IsOrientedIndexZero (fun _ => R₁ t₁))
    (hcpt2 : IsCompact ((𝒢₁.linearPerturbationAt t₁ σ O).orbitZeroSetOn (Icc 0 1))) (hreg2 : (𝒢₁.linearPerturbationAt t₁ σ O).IsRegularAt 1) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ 𝒢.HasDegree R t (κ * (𝒢₁.linearPerturbationAt t₁ σ O).signedZeroCount (fun _ => R₁ t₁) 1) := by
  obtain ⟨q, y, hyZ, hyd, hyall⟩ := exists_orbit_representatives_of_finite (𝒢₁.linearPerturbationAt t₁ σ O) h2.isAdmissible 1 hreg2.1
  obtain ⟨U, l, φ, hOp, hl0, hline⟩ := (Fact.out : ExistsCutoffOperatorFiniteOrbits) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁
    𝒢 t R₁ R h₁ h hD σ O hF q y hyZ hyd
  obtain ⟨y₀, hy₀⟩ := hO
  obtain ⟨hInv, χ, -, hχ⟩ := (Fact.out : ProductInvertibleCoulombGauge) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁
    𝒢 t R₁ R h₁ h hD ⟨y₀, (hF.subset_domain y₀ hy₀).2, (hF.subset_domain y₀ hy₀).1⟩
  obtain ⟨hHg, hHm, hHZ⟩ := (Fact.out : HomotopySystemOriented) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁
    𝒢 t R₁ R h₁ h hD σ O U l hF hOp
  have hHm' := hHm ⟨y₀, hy₀⟩ hl0
  have hHc := (Fact.out : HomotopyZeroSetCompact) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁
    𝒢 t R₁ R h₁ h hD σ O U l hF hOp hcpt2
  have hreg := fun j => (Fact.out : HomotopyDeformationAtRegularEnd) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁
    𝒢 t R₁ R h₁ h hD σ O U l hF hOp (y j) (φ j) (hyZ j) (hreg2.2 _ (hyZ j)) (hline j).1 (hline j).2
  choose E c ρ hPt hTeq using hreg
  have hSA := fun j => (Fact.out : DeformationHomotopicToSplit) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys D.toLinearPairingData hD.linearData_spec hInv
    _ _ _ _ _ _ _ _ (hPt j)
  have hxZ : ∀ j, ((1 : ℝ), ((y j, 0, φ j) : X₁ × Xb × Xs)) ∈ (D.homotopySystem 𝒢 t σ U l).zeroSet := fun j =>
    (hHZ 1 _).2 ⟨hyZ j, map_zero _, ((hline j).1.apply_eq_zero_iff (φ j)).2 ⟨1, 0, by simp⟩, (hline j).2⟩
  have hTinv : ∀ j, (((D.homotopySystem 𝒢 t σ U l).deformationOperator 1 (y j, 0, φ j)).prod (0 : _ →L[ℝ] RealCoordinateSpace 0)).IsInvertible :=
    fun j => by rw [hTeq j]; exact (hSA j).1
  have hxS : ∀ j, Function.Surjective ((D.homotopySystem 𝒢 t σ U l).linearizedEquation 1 (y j, 0, φ j)) := fun j =>
    surjective_of_isInvertible_prod_prod_zero _ ((D.homotopySystem 𝒢 t σ U l).gaugeFixing 1 (y j, 0, φ j)) (hTinv j)
  have hxd : ∀ i j g, ((y j, 0, φ j) : X₁ × Xb × Xs) = (D.homotopySystem 𝒢 t σ U l).action 1 g (y i, 0, φ i) →
      i = j := fun i j g hg => by
    have h3 := congrArg Prod.fst hg
    have e : (D.homotopySystem 𝒢 t σ U l).action 1 g (y i, 0, φ i) =
        (𝒢₁.action t₁ (D.groupProjection g) (y i), (0 : Xb) + D.baseTranslation g, D.fiberAction g (φ i)) := hD.action_eq g _
    rw [e] at h3
    exact hyd i j (D.groupProjection g) h3
  have hxall := exists_eq_action_of_mem_zeroSet_homotopySystem hD h₁.isAdmissible hHg.isAdmissible hHZ hχ hyall hline
  have hCH := ((Fact.out : SignedZeroCountEqSumSigns) _ _ _ _ G (D.homotopySystem 𝒢 t σ U l) (fun _ => R t) hHg 1).2 q
    (fun j => (y j, 0, φ j)) (fun j => ⟨hxZ j, hxS j⟩) hxd hxall
  have hC2 := (Fact.out : SignedZeroCountEqSumSigns) X₁ Y₁ L₁ L₁' G₁ (𝒢₁.linearPerturbationAt t₁ σ O) (fun _ => R₁ t₁) h2 1
  have hC2s := hC2.2 q y (fun j => ⟨hyZ j, hreg2.2 _ (hyZ j)⟩) hyd hyall
  have hPR : ∀ j, IsFiniteRankLimit (((𝒢₁.linearPerturbationAt t₁ σ O).deformationOperator 1 (y j)).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0) - R₁ t₁) := fun j =>
    (h2.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub 1 (y j) (hyZ j).1).2
  have hU : ∀ j, ((1 : ℝ), y j) ∈ U := fun j => hOp.zeroSet_subset (hyZ j)
  have hSB : ∀ i j, _ := fun i j => (Fact.out : SplitOperatorRelativeSign) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys D.toLinearPairingData hD.linearData_spec hInv
    ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 (y i)) ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 (y j)) (𝒢₁.gaugeFixing t₁ (y i)) (𝒢₁.gaugeFixing t₁ (y j))
    (D.fiberOperator (y i, 0) + l 1 (y i, 0)) (D.fiberOperator (y j, 0) + l 1 (y j, 0)) (φ i) (φ j) (hline i).1 (hline j).1
    (hPt i).isInvertible_prod (hPt j).isInvertible_prod
    (isFiniteRankLimit_sub_of_prod_zero (by have := isFiniteRankLimit_sub (hPR j) (hPR i); rwa [sub_sub_sub_cancel_right] at this))
    (by
      have e : D.fiberOperator (y j, 0) + l 1 (y j, 0) - (D.fiberOperator (y i, 0) + l 1 (y i, 0)) =
          (D.fiberOperator (y j, 0) - D.fiberOperator (y i, 0)) + (l 1 (y j, 0) - l 1 (y i, 0)) := by abel
      rw [e]
      exact isFiniteRankLimit_add ((hD.isFiniteIndex_fiberOperator (y j, 0)).2.2.2.1 (y i, 0))
        (isFiniteRankLimit_sub (hOp.comm_complexStructure_and_isFiniteRankLimit 1 (y j, 0) (hU j)).2.1 (hOp.comm_complexStructure_and_isFiniteRankLimit 1 (y i, 0) (hU i)).2.1))
  obtain ⟨κ, hκ, hrel⟩ := exists_sign_relativeSign_eq_mul_relativeSign q (R t) (R₁ t₁)
    (fun j => ((D.homotopySystem 𝒢 t σ U l).deformationOperator 1 (y j, 0, φ j)).prod (0 : _ →L[ℝ] RealCoordinateSpace 0))
    (fun j => D.toLinearPairingData.splitDeformationOperator ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 (y j)) (𝒢₁.gaugeFixing t₁ (y j))
      (D.fiberOperator (y j, 0) + l 1 (y j, 0)) (φ j))
    (fun j => ((𝒢₁.linearPerturbationAt t₁ σ O).deformationOperator 1 (y j)).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0))
    (fun j => (hHg.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub 1 _ (hxZ j).1).1) (fun j => (h2.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub 1 (y j) (hyZ j).1).1)
    hTinv (fun j => (hSB j j).1) (fun j => (hC2.1 (y j) 1 (hyZ j) (hreg2.2 _ (hyZ j))).1)
    (fun j => (hHg.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub 1 _ (hxZ j).1).2)
    (fun j => by rw [hTeq j]; exact (hSA j).2.1)
    (fun i j => (hSB i j).2.1) hPR
    (fun j => by rw [hTeq j]; exact (hSA j).2.2)
    (fun i j => (hSB i j).2.2)
  refine ⟨κ, hκ, D.homotopySystem 𝒢 t σ U l, fun _ => R t, hHg, hHm', hHc, hCH.1, ?_⟩
  rw [hCH.2, hC2s.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hrel j

end
end ProductDecompositionDegree
end MonopoleEquations
