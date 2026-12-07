import MonopoleEquations.ProductDecompositionDegree.HomotopyPerturbationTerm
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace HomotopySystemPerturbation
open ParametrizedGaugeSystem ContinuousLinearMap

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


section
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
theorem finiteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance
theorem isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := subset_closure finiteRank_zero
variable [Fact ApproximableIsClosedIdeal]
theorem isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'
theorem isFiniteRankLimit_smul (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K h
theorem isFiniteRankLimit_comp {K : F →L[ℝ] H} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F H).2.2.2.2.2.1 K S h
theorem isFiniteRankLimit_prod {K : E →L[ℝ] F} {K' : E →L[ℝ] H} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F H).2.2.2.2.2.2.1 K K' h h'
end

theorem isOpen_setOf_mem_operatorDomain (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) : IsOpen {p : ℝ × X₁ × Xb | (p.1, p.2.1) ∈ U} :=
  hOp.isOpenInvariant.1.preimage (by fun_prop)

theorem contDiffOn_perturbationTerm (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X₁ × Xb × Xs => perturbationTerm (Yb := Yb) σ l z.1 z.2) (D.homotopySystem 𝒢 t σ U l).domain := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × X₁ × Xb × Xs => σ z.2.1) (D.homotopySystem 𝒢 t σ U l).domain :=
    hF.contDiffOn.comp (f := fun z : ℝ × X₁ × Xb × Xs => z.2.1) (by fun_prop) (fun z hz => mem_of_mem_operatorDomain hOp hz.1)
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × X₁ × Xb × Xs => l z.1 (z.2.1, z.2.2.1)) (D.homotopySystem 𝒢 t σ U l).domain :=
    hOp.contDiffOn.comp (f := fun z : ℝ × X₁ × Xb × Xs => (z.1, z.2.1, z.2.2.1)) (by fun_prop) (fun z hz => hz.1)
  have h3 := h2.clm_apply (g := fun z : ℝ × X₁ × Xb × Xs => z.2.2.2) (by fun_prop)
  exact ((contDiffOn_fst.smul h1).prodMk (contDiffOn_const.prodMk h3)).prodMk contDiffOn_const

theorem perturbationTerm_action_eq_equationAction (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l)
    {s : ℝ} {z : X₁ × Xb × Xs} (g : G) (h : (s, z) ∈ (D.homotopySystem 𝒢 t σ U l).domain) :
    perturbationTerm σ l s (𝒢.action t g z) = 𝒢.equationAction g (perturbationTerm σ l s z) := by
  have hU := h.1
  have hl := DFunLike.congr_fun ((hOp.comm_complexStructure_and_isFiniteRankLimit s (z.1, z.2.1) hU).2.2.2 g) z.2.2
  simp only [ContinuousLinearMap.comp_apply] at hl
  rw [hD.equationAction_eq, hD.action_eq]
  simp only [perturbationTerm]
  rw [hF.equivariant z.1 (D.groupProjection g) (mem_of_mem_operatorDomain hOp hU), map_smul, hl]

theorem isFiniteRankLimit_fderiv_perturbationTerm [Fact ApproximableIsClosedIdeal] (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l)
    {s : ℝ} {z : X₁ × Xb × Xs} (h : (s, z) ∈ (D.homotopySystem 𝒢 t σ U l).domain) :
    IsFiniteRankLimit (fderiv ℝ (perturbationTerm (Yb := Yb) σ l s) z) := by
  have hU := h.1
  have hyO := mem_of_mem_operatorDomain hOp hU
  have hσ : HasFDerivAt σ (fderiv ℝ σ z.1) z.1 :=
    ((hF.contDiffOn.contDiffAt (hF.isOpen.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt
  have hlj : ContDiffAt ℝ ∞ (fun p : ℝ × X₁ × Xb => l p.1 p.2) (s, z.1, z.2.1) :=
    hOp.contDiffOn.contDiffAt ((isOpen_setOf_mem_operatorDomain hOp).mem_nhds hU)
  have hl : DifferentiableAt ℝ (l s) (z.1, z.2.1) :=
    (hlj.differentiableAt (by simp)).comp (z.1, z.2.1) (f := fun w : X₁ × Xb => (s, w)) (by fun_prop)
  set P : (X₁ × Xb × Xs) →L[ℝ] (X₁ × Xb) :=
    (fst ℝ X₁ (Xb × Xs)).prod (fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)) with hPd
  set Q : (X₁ × Xb × Xs) →L[ℝ] Xs := snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs) with hQd
  have hP : HasFDerivAt (fun z : X₁ × Xb × Xs => (z.1, z.2.1)) P z := P.hasFDerivAt
  have hQ : HasFDerivAt (fun z : X₁ × Xb × Xs => z.2.2) Q z := Q.hasFDerivAt
  have h1 : HasFDerivAt (fun z : X₁ × Xb × Xs => s • σ z.1)
      (s • (fderiv ℝ σ z.1 ∘L fst ℝ X₁ (Xb × Xs))) z :=
    (hσ.comp z hasFDerivAt_fst).const_smul s
  have h3 := (hl.hasFDerivAt.comp z hP).clm_apply hQ
  have hall : HasFDerivAt (perturbationTerm (Yb := Yb) σ l s)
      (((s • (fderiv ℝ σ z.1 ∘L fst ℝ X₁ (Xb × Xs))).prod
        ((0 : (X₁ × Xb × Xs) →L[ℝ] Yb).prod ((l s (z.1, z.2.1)).comp Q +
          (fderiv ℝ (l s) (z.1, z.2.1) ∘L P).flip z.2.2))).prod 0) z :=
    (h1.prodMk ((hasFDerivAt_const 0 z).prodMk h3)).prodMk (hasFDerivAt_const 0 z)
  rw [hall.fderiv]
  have hfl : (fderiv ℝ (l s) (z.1, z.2.1) ∘L P).flip z.2.2 =
      fderiv ℝ (fun w' => l s w' z.2.2) (z.1, z.2.1) ∘L P := by
    rw [(hl.hasFDerivAt.clm_apply (hasFDerivAt_const z.2.2 (z.1, z.2.1))).fderiv]
    ext v <;> simp
  obtain ⟨-, hcl, hcd, -⟩ := hOp.comm_complexStructure_and_isFiniteRankLimit s (z.1, z.2.1) hU
  rw [hfl]
  exact isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_smul s (isFiniteRankLimit_comp _ (hF.isFiniteRankLimit_fderiv _ hyO)))
    (isFiniteRankLimit_prod isFiniteRankLimit_zero (isFiniteRankLimit_add (isFiniteRankLimit_comp Q hcl) (isFiniteRankLimit_comp P (hcd z.2.2))))) isFiniteRankLimit_zero

end HomotopySystemPerturbation
end MonopoleEquations
