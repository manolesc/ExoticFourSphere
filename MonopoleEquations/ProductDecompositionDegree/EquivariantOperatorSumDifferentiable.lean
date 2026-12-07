import MonopoleEquations.ProductDecompositionDegree.EquivariantOperatorSumFiniteRankLimit
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace EquivariantOperatorFamilySum
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys] [Group G₁] [Group G]

lemma differentiableAt_apply_of_isEquivariantOperatorFamily (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (σ : X₁ → Y₁) (O : Set X₁) (U : Set (ℝ × X₁)) (l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys)
    (h : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) (s : ℝ) (w : X₁ × Xb) (hw : (s, w.1) ∈ U) (x : Xs) :
    DifferentiableAt ℝ (fun w' => l s w' x) w := by
  have hopen : IsOpen {p : ℝ × X₁ × Xb | (p.1, p.2.1) ∈ U} :=
    h.isOpenInvariant.1.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × X₁ × Xb => l p.1 p.2) (s, w) :=
    h.contDiffOn.contDiffAt (hopen.mem_nhds hw)
  have h2 : DifferentiableAt ℝ (fun w' : X₁ × Xb => l s w') w :=
    ((h1.differentiableAt (by simp)).comp w
      ((differentiableAt_const s).prodMk differentiableAt_id) :)
  exact h2.clm_apply (differentiableAt_const x)

lemma isEquivariantOperatorFamily_sum (hC : ApproximableIsClosedIdeal) (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁)
    (t₁ : ℝ) (σ : X₁ → Y₁) (O : Set X₁) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) {n : ℕ} (U : Fin n → Set (ℝ × X₁))
    (l : Fin n → ℝ → X₁ × Xb → Xs →L[ℝ] Ys) (h : ∀ j, D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O (U j) (l j)) :
    D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O ((univ ×ˢ O) ∩ ⋂ j, U j) (fun s w => ∑ j, l j s w) := by
  have hU : ∀ {p : ℝ × X₁}, p ∈ (univ ×ˢ O) ∩ ⋂ j, U j → ∀ j, p ∈ U j := fun hp j =>
    mem_iInter.1 hp.2 j
  refine ⟨⟨(isOpen_univ.prod hF.isOpen).inter (isOpen_iInter_of_finite fun j => (h j).isOpenInvariant.1), ?_⟩,
    inter_subset_left, ?_, ?_, ?_⟩
  · intro t x g hx
    refine ⟨⟨trivial, hF.action_mem _ _ hx.1.2⟩, mem_iInter.2 fun j => (h j).isOpenInvariant.2 t x g (hU hx j)⟩
  · intro z hz
    exact ⟨hz.1, mem_iInter.2 fun j => (h j).zeroSet_subset hz⟩
  · apply ContDiffOn.sum
    intro j _
    exact (h j).contDiffOn.mono fun p hp => hU hp j
  · intro s w hw
    have hp := fun j => (h j).comm_complexStructure_and_isFiniteRankLimit s w (hU hw j)
    refine ⟨?_, isFiniteRankLimit_sum hC _ _ fun j _ => (hp j).2.1, ?_, ?_⟩
    · ext x
      simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (hp j).1 x
    · intro x
      have hd : HasFDerivAt (fun w' => ∑ j, l j s w' x) (∑ j, fderiv ℝ (fun w' => l j s w' x) w) w :=
        HasFDerivAt.fun_sum fun j _ => (differentiableAt_apply_of_isEquivariantOperatorFamily D 𝒢₁ t₁ σ O _ _ (h j) s w (hU hw j) x).hasFDerivAt
      have : (fun w' => (∑ j, l j s w') x) = fun w' => ∑ j, l j s w' x := by
        funext w'; simp only [_root_.sum_apply]
      rw [this, hd.fderiv]
      exact isFiniteRankLimit_sum hC _ _ fun j _ => (hp j).2.2.1 x
    · intro g
      ext x
      simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun ((hp j).2.2.2 g) x

end EquivariantOperatorFamilySum
end MonopoleEquations
