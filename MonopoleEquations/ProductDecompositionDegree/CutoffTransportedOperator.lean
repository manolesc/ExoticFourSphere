import MonopoleEquations.ProductDecompositionDegree.TransportedOperatorSmoothness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TransportedOperator
open ContinuousLinearMap

variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [Group G₁] [Group G]
  [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Xs]
  [CompleteSpace Ys]

variable {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {e : L₁ × Lb → G} (H : NonlinearDataHypotheses D 𝒢₁ t₁ e)
  {y₀ : X₁} {N : Set (ℝ × X₁)} {ξ : ℝ × X₁ → L₁} {sl : ℝ × X₁ → X₁} (hS : GaugeSlice 𝒢₁ t₁ y₀ N ξ sl)
  {l₀ : Xs →L[ℝ] Ys} (hl₀ : l₀ ∘L D.complexStructure = D.targetComplexStructure ∘L l₀) (χP : Xb →L[ℝ] Lb)
  (hχP : ∀ b, D.codifferential (b - D.functionDifferential (χP b)) = 0) {χc : ℝ × X₁ → ℝ} {Uc : Set (ℝ × X₁)} (hUc : IsOpen Uc)
  (hχsm : ContDiffOn ℝ ∞ χc Uc)
  (hloc : ∀ z ∈ Uc, (∃ g, (z.1, 𝒢₁.action t₁ g z.2) ∈ N) ∨ ∀ᶠ z' in 𝓝 z, χc z' = 0)
include H hS hl₀ hχP hUc hχsm hloc

omit [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Ys] in
lemma contDiffOn_cutoff_smul_transportedOperator : ContDiffOn ℝ ∞ (fun p : ℝ × X₁ × Xb => χc (p.1, p.2.1) • transportedOperator D 𝒢₁ t₁ y₀ N l₀ p.1 p.2)
    {p | (p.1, p.2.1) ∈ Uc} := by
  intro p hp
  change (p.1, p.2.1) ∈ Uc at hp
  apply ContDiffAt.contDiffWithinAt
  have hproj : ContDiff ℝ ∞ (fun p : ℝ × X₁ × Xb => (p.1, p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  rcases hloc _ hp with ⟨g₁, hg⟩ | h0
  · obtain ⟨g, rfl⟩ := H.groupProjection_surjective g₁
    refine ContDiffAt.congr_of_eventuallyEq (f := fun p' : ℝ × X₁ × Xb => χc (p'.1, p'.2.1) •
      (D.fiberEquationAction g⁻¹ ∘L localTransportedOperator D e l₀ (localFormArgument D 𝒢₁ t₁ ξ χP g p') ∘L D.fiberAction g)) ?_ (cutoff_smul_transportedOperator_eventuallyEq H hS hl₀ χP hχP χc hg)
    exact ((hχsm.contDiffAt (hUc.mem_nhds hp)).comp p hproj.contDiffAt).smul
      ((contDiffAt_const (c := (D.fiberEquationAction g⁻¹ : Ys →L[ℝ] Ys))).clm_comp
        (((contDiff_localTransportedOperator H l₀).comp_contDiffAt p (contDiffAt_localFormArgument H hS χP hg)).clm_comp
          (contDiffAt_const (c := (D.fiberAction g : Xs →L[ℝ] Xs)))))
  · apply (contDiffAt_const (c := (0 : Xs →L[ℝ] Ys))).congr_of_eventuallyEq
    filter_upwards [(hproj.continuous.tendsto p).eventually h0] with p' hp'
    simp [hp']

lemma isFiniteRankLimit_fderiv_cutoff_smul_transported_apply (hI : ApproximableIsClosedIdeal) (hf : IsFiniteRank l₀) (s : ℝ) (w : X₁ × Xb) (x : Xs) (hp : (s, w.1) ∈ Uc) :
    IsFiniteRankLimit (fderiv ℝ (fun w' => (χc (s, w'.1) • transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w') x) w) := by
  have hin : ContDiff ℝ ∞ (fun w' : X₁ × Xb => (s, w')) := contDiff_const.prodMk contDiff_id
  rcases hloc _ hp with ⟨g₁, hg⟩ | h0
  · obtain ⟨g, rfl⟩ := H.groupProjection_surjective g₁
    have hk : ContDiffAt ℝ ∞ (fun w' => localFormArgument D 𝒢₁ t₁ ξ χP g (s, w')) w :=
      (contDiffAt_localFormArgument (p := (s, w)) H hS χP hg).comp w hin.contDiffAt
    have hχ : ContDiffAt ℝ ∞ (fun w' : X₁ × Xb => χc (s, w'.1)) w :=
      (hχsm.contDiffAt (hUc.mem_nhds hp)).comp w (contDiff_const.prodMk (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : X₁ × Xb → X₁))).contDiffAt
    have hF : HasFDerivAt (fun w' => D.fiberEquationAction g⁻¹ (localTransportedOperator D e l₀ (localFormArgument D 𝒢₁ t₁ ξ χP g (s, w')) (D.fiberAction g x)))
        ((D.fiberEquationAction g⁻¹ : Ys →L[ℝ] Ys) ∘L (fderiv ℝ (fun η => localTransportedOperator D e l₀ η (D.fiberAction g x))
          (localFormArgument D 𝒢₁ t₁ ξ χP g (s, w)) ∘L fderiv ℝ (fun w' => localFormArgument D 𝒢₁ t₁ ξ χP g (s, w')) w)) w :=
      (D.fiberEquationAction g⁻¹).hasFDerivAt.comp w ((((contDiff_localTransportedOperator H l₀).clm_apply contDiff_const).differentiable
        (by simp) _).hasFDerivAt.comp w (hk.differentiableAt (by simp)).hasFDerivAt)
    have hprod := (hχ.differentiableAt (by simp)).hasFDerivAt.smul hF
    have heq : (fun w' => (χc (s, w'.1) • transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w') x) =ᶠ[𝓝 w]
        (fun w' : X₁ × Xb => χc (s, w'.1)) • fun w' => D.fiberEquationAction g⁻¹ (localTransportedOperator D e l₀ (localFormArgument D 𝒢₁ t₁ ξ χP g (s, w')) (D.fiberAction g x)) := by
      filter_upwards [(hin.continuous.tendsto w).eventually (cutoff_smul_transportedOperator_eventuallyEq H hS hl₀ χP hχP χc (p := (s, w)) hg)]
        with w' hw'
      have := DFunLike.congr_fun hw' x
      simpa using this
    rw [heq.fderiv_eq, hprod.fderiv]
    exact isFiniteRankLimit_add hI _ _ (isFiniteRankLimit_smul hI _ _ (isFiniteRankLimit_clm_comp hI _ _ (isFiniteRankLimit_comp_clm hI _ _ (isFiniteRankLimit_fderiv_localTransportedOperator_apply H hI hf _ _))))
      (isFiniteRankLimit_smulRight hI _ _)
  · have heq : (fun w' => (χc (s, w'.1) • transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w') x) =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [((contDiff_const.prodMk (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : X₁ × Xb → X₁))).continuous.tendsto w).eventually h0]
        with w' hw'
      simp [hw']
    rw [heq.fderiv_eq, fderiv_const_apply]
    exact isFiniteRankLimit_zero

end TransportedOperator
end MonopoleEquations
