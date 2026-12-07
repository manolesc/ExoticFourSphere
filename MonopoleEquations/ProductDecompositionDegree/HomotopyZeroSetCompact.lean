import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroSetInvariance
open ParametrizedGaugeSystem ContinuousLinearMap

theorem action_mem_zeroSet {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {s : ℝ} {z : X} (g : G) (h : (s, z) ∈ 𝒢.zeroSet) :
    (s, 𝒢.action s g z) ∈ 𝒢.zeroSet := by
  have h2 : 𝒢.fieldEquation s z = 0 := h.2
  refine ⟨hV.act_mem_domain _ _ _ h.1, ?_⟩
  show 𝒢.fieldEquation s (𝒢.action s g z) = 0
  rw [hV.equation_act _ _ _ h.1, h2, map_zero]

end ZeroSetInvariance
open ZeroSetInvariance

theorem homotopyCompactness_holds [Fact ApproximableIsClosedIdeal] [Fact IndexStability] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact ProductInvertibleCoulombGauge]
    [Fact HomotopySystemOriented] [Fact KernelSpheresCompact] : HomotopyZeroSetCompact := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD σ O U l hF hOp hK
  obtain ⟨hHG, -, hHZ⟩ := (Fact.out : HomotopySystemOriented) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R
    hG₁ hG hD σ O U l hF hOp
  have hFzV : (𝒢₁.linearPerturbationAt t₁ σ O).IsAdmissible :=
    ((Fact.out : OperationsPreserveAdmissibility) X₁ Y₁ L₁ L₁' G₁ 𝒢₁ hG₁.isAdmissible).2.2.2.2 t₁ σ O hF.isOpen hF.action_mem
      (fun x hx => (hF.subset_domain x hx).1) hF.contDiffOn hF.equivariant hF.isFiniteRankLimit_fderiv |>.1
  have hFzW := ((Fact.out : OperationsPreserveAdmissibility) X₁ Y₁ L₁ L₁' G₁ _ hFzV).1
  have hHW := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ G _ hHG.isAdmissible).1
  obtain ⟨K, hKc, hKsub, hKmov⟩ :=
    ((Fact.out : OrbitZeroSetCompactIffCompactLift) X₁ Y₁ L₁ L₁' G₁ _ hFzW (Icc 0 1) isCompact_Icc).1.mp hK
  have hKU : ∀ p ∈ K, p ∈ U := fun p hp => hOp.zeroSet_subset (hKsub hp).1
  set T : ℝ × X₁ → Xs →L[ℝ] Ys := fun p => D.fiberOperator (p.2, 0) + l p.1 (p.2, 0) with hTd
  have hTc : ContinuousOn T K := by
    have h1 : Continuous fun p : ℝ × X₁ => D.fiberOperator (p.2, 0) :=
      hD.contDiff_fiberOperator.continuous.comp (by fun_prop : Continuous fun p : ℝ × X₁ => (p.2, (0 : Xb)))
    have h2 : ContinuousOn (fun p : ℝ × X₁ => l p.1 (p.2, 0)) K :=
      hOp.contDiffOn.continuousOn.comp (f := fun p : ℝ × X₁ => (p.1, p.2, (0 : Xb)))
        (by fun_prop : Continuous fun p : ℝ × X₁ => (p.1, p.2, (0 : Xb))).continuousOn
        (fun p hp => hKU p hp)
    exact h1.continuousOn.add h2
  have hTf : ∀ p ∈ K, IsFiniteIndex (T p) := by
    intro p hp
    have hc : IsFiniteRankLimit (l p.1 (p.2, 0)) := (hOp.comm_complexStructure_and_isFiniteRankLimit p.1 (p.2, 0) (hKU p hp)).2.1
    have hco : IsCompactOperator (l p.1 (p.2, 0)) :=
      ((Fact.out : ApproximableIsClosedIdeal) Xs Ys Ys).2.2.2.2.2.2.2.1 _ hc
    exact ((Fact.out : IndexStability) Xs Ys _ (hD.isFiniteIndex_fiberOperator (p.2, 0)).1).2.1 _ hco |>.1
  have hKS := (Fact.out : KernelSpheresCompact) Xs Ys (ℝ × X₁) K T D.spinorInner D.profileZero hKc hTc hTf hD.linearData_spec.inner_pos_of_ne_zero.1
  set KS := {z : (ℝ × X₁) × Xs | z.1 ∈ K ∧ T z.1 z.2 = 0 ∧ D.spinorInner z.2 z.2 = D.profileZero} with hKSd
  have hK'c : IsCompact ((fun z : (ℝ × X₁) × Xs => (z.1.1, (z.1.2, (0 : Xb), z.2))) '' KS) :=
    hKS.image (by fun_prop)
  refine ((Fact.out : OrbitZeroSetCompactIffCompactLift) _ _ _ _ G _ hHW (Icc 0 1) isCompact_Icc).1.mpr ⟨_, hK'c, ?_, ?_⟩
  · rintro _ ⟨⟨⟨s, y⟩, x⟩, ⟨hsK, hT, hip⟩, rfl⟩
    refine ⟨(hHZ s (y, 0, x)).2 ⟨(hKsub hsK).1, map_zero _, hT, hip⟩, (hKsub hsK).2⟩
  · rintro ⟨s, y, b, x⟩ hz
    obtain ⟨hy, -, -, -⟩ := (hHZ s (y, b, x)).1 hz.1
    obtain ⟨g₁, hg₁⟩ := hKmov (s, y) ⟨hy, hz.2⟩
    obtain ⟨g, rfl⟩ := hD.groupProjection_surjective g₁
    have hz' := action_mem_zeroSet _ hHG.isAdmissible g hz.1
    have hact : (D.homotopySystem 𝒢 t σ U l).action s g (y, b, x) =
        (𝒢₁.action t₁ (D.groupProjection g) y, b + D.baseTranslation g, D.fiberAction g x) := hD.action_eq g (y, b, x)
    rw [hact] at hz'
    obtain ⟨hy', hb', -, -⟩ := (hHZ s _).1 hz'
    have hyO : 𝒢₁.action t₁ (D.groupProjection g) y ∈ O := hy'.1.2
    obtain ⟨-, χ, -, hχ⟩ := (Fact.out : ProductInvertibleCoulombGauge) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R
      hG₁ hG hD ⟨_, (hF.subset_domain _ hyO).2, (hF.subset_domain _ hyO).1⟩
    have hbb := hχ _ hb'
    have hz'' := action_mem_zeroSet _ hHG.isAdmissible (𝒢.expMap ((0 : L₁), -χ (b + D.baseTranslation g))) hz'
    have hact2 : (D.homotopySystem 𝒢 t σ U l).action s (𝒢.expMap ((0 : L₁), -χ (b + D.baseTranslation g)))
        (𝒢₁.action t₁ (D.groupProjection g) y, b + D.baseTranslation g, D.fiberAction g x) =
        (𝒢₁.action t₁ (D.groupProjection g) y, 0, D.fiberAction (𝒢.expMap ((0 : L₁), -χ (b + D.baseTranslation g))) (D.fiberAction g x)) := by
      obtain ⟨hq, hβ⟩ := hD.projection_expMap (0 : L₁) (-χ (b + D.baseTranslation g))
      show 𝒢.action t _ _ = _
      rw [hD.action_eq, hq, hβ, hG₁.isAdmissible.exp_zero, hG₁.isAdmissible.act_one, map_neg, ← hbb, add_neg_cancel]
    rw [hact2] at hz''
    obtain ⟨-, -, hx'', hip''⟩ := (hHZ s _).1 hz''
    refine ⟨𝒢.expMap ((0 : L₁), -χ (b + D.baseTranslation g)) * g, ?_⟩
    show (s, (D.homotopySystem 𝒢 t σ U l).action s (𝒢.expMap ((0 : L₁), -χ (b + D.baseTranslation g)) * g) (y, b, x)) ∈ _
    rw [hHG.isAdmissible.act_mul, hact, hact2]
    exact ⟨((s, _), _), ⟨hg₁, hx'', hip''⟩, rfl⟩

instance instFactHomotopyZeroSetCompact
    [Fact ApproximableIsClosedIdeal] [Fact IndexStability] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact ProductInvertibleCoulombGauge]
    [Fact HomotopySystemOriented] [Fact KernelSpheresCompact] : Fact HomotopyZeroSetCompact := ⟨homotopyCompactness_holds⟩
end MonopoleEquations
