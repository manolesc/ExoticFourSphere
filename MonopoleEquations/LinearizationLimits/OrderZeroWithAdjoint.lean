import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrderZeroSectionOperators

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem orthogonalSumMk_fst (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
theorem orthogonalSumMk_snd (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl
theorem orthogonalSumMk_add (u u' : W) (v v' : W') : orthogonalSumMk u v + orthogonalSumMk u' v' = orthogonalSumMk (u + u') (v + v') := rfl
theorem orthogonalSumMk_zero : orthogonalSumMk (0 : W) (0 : W') = 0 := rfl
theorem orthogonalSumProd_apply {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W) (g : A →L[ℝ] W')
    (z : A) : orthogonalSumProd f g z = orthogonalSumMk (f z) (g z) := rfl
theorem orthogonalSum_fst_zero : (0 : OrthogonalSum W W').fst = 0 := rfl
theorem orthogonalSum_snd_zero : (0 : OrthogonalSum W W').snd = 0 := rfl
theorem norm_orthogonalSumMk_zero_right (u : W) : ‖orthogonalSumMk u (0 : W')‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]; simp [orthogonalSumMk_fst, orthogonalSumMk_snd]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem orthogonalSum_apply (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (z : OrthogonalSum W W') :
    κ.orthogonalSum κ' a b x z = orthogonalSumMk (κ a b x z.fst) (κ' a b x z.snd) := rfl

theorem isOrthogonalCocycle_of_orthogonalSum_left {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (h : (κ.orthogonalSum κ').IsOrthogonalCocycle) : κ.IsOrthogonalCocycle := by
  have key : ∀ a b x, κ a b x =
      (orthogonalSumFst W W') ∘L (κ.orthogonalSum κ' a b x) ∘L (orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0) := by
    intro a b x; ext v
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, orthogonalSumProd_apply, orthogonalSum_apply]
    rfl
  refine ⟨fun a b => ?_, fun a b x hx v => ?_, fun a x hx => ?_, fun a b c x hx => ?_⟩
  · have e : κ a b = fun x =>
        (orthogonalSumFst W W') ∘L (κ.orthogonalSum κ' a b x) ∘L (orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0) := funext (key a b)
    rw [e]
    exact contDiffOn_const.clm_comp ((h.contDiffOn a b).clm_comp contDiffOn_const)
  · have := h.norm_apply_eq a b x hx (orthogonalSumMk v 0)
    rwa [orthogonalSum_apply, orthogonalSumMk_fst, orthogonalSumMk_snd, map_zero, norm_orthogonalSumMk_zero_right, norm_orthogonalSumMk_zero_right] at this
  · ext v
    have := congrArg (fun L : OrthogonalSum W W' →L[ℝ] OrthogonalSum W W' => (L (orthogonalSumMk v 0)).fst) (h.apply_self_eq_one a x hx)
    simpa [orthogonalSum_apply, orthogonalSumMk_fst] using this
  · ext v
    have := congrArg (fun L : OrthogonalSum W W' →L[ℝ] OrthogonalSum W W' => (L (orthogonalSumMk v 0)).fst) (h.mul_comp_eq a b c x hx)
    simpa [orthogonalSum_apply, orthogonalSumMk_fst, orthogonalSumMk_snd] using this

variable [MeasurableSpace X]
def IsOrderZeroWithAdjoint (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections) :
    Prop := ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral G σ → ZerothInnerEqIntegral G σ' →
  InnerProductScale.IsOrderZeroWithAdjoint σ σ' K Ks
def IsOrderZeroWithAdjointSameScale (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (K Ks : κ.smoothSections →ₗ[ℝ] κ.smoothSections) : Prop :=
  ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → ZerothInnerEqIntegral G σ → InnerProductScale.IsOrderZeroWithAdjoint σ σ K Ks
def HasCoordinateL2Scale (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) : Prop := ∃ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ ∧ ZerothInnerEqIntegral G σ

variable {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] {G : OrthonormalFrameMetric 𝒜}
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem IsOrderZeroWithAdjoint.isOrderZeroWithAdjointSameScale {K Ks : κ.smoothSections →ₗ[ℝ] κ.smoothSections} (h : IsOrderZeroWithAdjoint G K Ks) : IsOrderZeroWithAdjointSameScale G K Ks :=
  fun σ h1 h2 => h σ σ h1 h1 h2 h2

theorem IsOrderZeroWithAdjoint.comp_sameScale (hO : OrderZeroOperatorCalculus) {K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections}
    {R Rs : κ'.smoothSections →ₗ[ℝ] κ'.smoothSections} (h1 : IsOrderZeroWithAdjoint G K Ks) (h2 : IsOrderZeroWithAdjointSameScale G R Rs) : IsOrderZeroWithAdjoint G (R ∘ₗ K) (Ks ∘ₗ Rs) :=
  fun σ σ' c c' l l' => (hO _ σ _ σ' K Ks (h1 σ σ' c c' l l')).2.2.2.2.2 _ σ' R Rs (h2 σ' c' l')

theorem IsOrderZeroWithAdjoint.comp (hO : OrderZeroOperatorCalculus) (hs : HasCoordinateL2Scale G κ'') {K : κ.smoothSections →ₗ[ℝ] κ''.smoothSections} {Ks : κ''.smoothSections →ₗ[ℝ] κ.smoothSections}
    {R : κ''.smoothSections →ₗ[ℝ] κ'.smoothSections} {Rs : κ'.smoothSections →ₗ[ℝ] κ''.smoothSections} (h1 : IsOrderZeroWithAdjoint G K Ks) (h2 : IsOrderZeroWithAdjoint G R Rs) :
    IsOrderZeroWithAdjoint G (R ∘ₗ K) (Ks ∘ₗ Rs) := fun σ σ' c c' l l' => by
  obtain ⟨τ, hc, hl⟩ := hs
  exact (hO _ σ _ τ K Ks (h1 σ τ c hc l hl)).2.2.2.2.2 _ σ' R Rs (h2 τ σ' hc c' hl l')

theorem IsOrderZeroWithAdjoint.add (hO : OrderZeroOperatorCalculus) {K K' : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {Ks Ks' : κ'.smoothSections →ₗ[ℝ] κ.smoothSections}
    (h1 : IsOrderZeroWithAdjoint G K Ks) (h2 : IsOrderZeroWithAdjoint G K' Ks') : IsOrderZeroWithAdjoint G (K + K') (Ks + Ks') := fun σ σ' c c' l l' =>
  ((hO _ σ _ σ' K Ks (h1 σ σ' c c' l l')).2.2.2.2.1 K' Ks' (h2 σ σ' c c' l l')).1

theorem IsOrderZeroWithAdjoint.sub (hO : OrderZeroOperatorCalculus) {K K' : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {Ks Ks' : κ'.smoothSections →ₗ[ℝ] κ.smoothSections}
    (h1 : IsOrderZeroWithAdjoint G K Ks) (h2 : IsOrderZeroWithAdjoint G K' Ks') : IsOrderZeroWithAdjoint G (K - K') (Ks - Ks') := fun σ σ' c c' l l' =>
  ((hO _ σ _ σ' K Ks (h1 σ σ' c c' l l')).2.2.2.2.1 K' Ks' (h2 σ σ' c c' l l')).2

theorem IsOrderZeroWithAdjoint.zero (hO : OrderZeroOperatorCalculus) (hD : ∃ (K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections), IsOrderZeroWithAdjoint G K Ks) :
    IsOrderZeroWithAdjoint G (0 : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) 0 := fun σ σ' c c' l l' => by
  obtain ⟨K, Ks, h⟩ := hD
  exact (hO _ σ _ σ' K Ks (h σ σ' c c' l l')).2.1

end
end OrderZeroSectionOperators
end MonopoleEquations
