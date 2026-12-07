import MonopoleEquations.ConnectionsAndCurvature.OrthogonalCocycles
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CocycleBundleSections
open _root_.MonopoleEquations.Frame QuaternionicConnectionTensor
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}

theorem isSmoothSection_zero : κ.IsSmoothSection 0 :=
  ⟨fun _ => contDiffOn_const, fun _ _ _ _ => by simp⟩

theorem isSmoothSection_add {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    κ.IsSmoothSection fun a x => u a x + v a x :=
  ⟨fun a => (hu.1 a).add (hv.1 a), fun a b x hx => by
    show u a x + v a x = κ a b x (u b _ + v b _)
    rw [hu.2 a b x hx, hv.2 a b x hx, map_add]⟩

theorem isSmoothSection_sub {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    κ.IsSmoothSection fun a x => u a x - v a x :=
  ⟨fun a => (hu.1 a).sub (hv.1 a), fun a b x hx => by
    show u a x - v a x = κ a b x (u b _ - v b _)
    rw [hu.2 a b x hx, hv.2 a b x hx, map_sub]⟩

theorem isSmoothSection_neg {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) : κ.IsSmoothSection fun a x => -u a x :=
  ⟨fun a => (hu.1 a).neg, fun a b x hx => by
    show -u a x = κ a b x (-u b _)
    rw [hu.2 a b x hx, map_neg]⟩

theorem isSmoothSection_smul {f : 𝒜.LocalFamily ℝ} {u : 𝒜.LocalFamily W} (hf : 𝒜.IsCompatible f) (hfs : 𝒜.IsSmooth f)
    (hu : κ.IsSmoothSection u) : κ.IsSmoothSection fun a x => f a x • u a x :=
  ⟨fun a => (hfs a).smul (hu.1 a), fun a b x hx => by
    show f a x • u a x = κ a b x (f b _ • u b _)
    rw [hu.2 a b x hx, hf a b x hx, map_smul]⟩

theorem isSmoothSection_congr (hA : 𝒜.IsAdmissible) {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (h : 𝒜.EqOnTargets v u) :
    κ.IsSmoothSection v :=
  ⟨fun a => (hu.1 a).congr (h a), fun a b x hx => by
    rw [h a (hA.overlap_subset a b hx), h b (hA.overlap_subset b a (hA.transition_mem_overlap a b x hx))]
    exact hu.2 a b x hx⟩

theorem isSmoothSection_indicatorTarget (hA : 𝒜.IsAdmissible) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) : κ.IsSmoothSection (𝒜.indicatorTarget u) :=
  isSmoothSection_congr hA hu fun _ _ hx => Set.indicator_of_mem hx _

theorem isSmoothSection_map_of_isConstantBundleMap {L : W →L[ℝ] W'} {u : 𝒜.LocalFamily W} (hL : κ.IsConstantBundleMap κ' L) (hu : κ.IsSmoothSection u) :
    κ'.IsSmoothSection fun a x => L (u a x) :=
  ⟨fun a => L.contDiff.comp_contDiffOn (hu.1 a), fun a b x hx => by
    show L (u a x) = κ' a b x (L (u b _))
    rw [hu.2 a b x hx]
    exact (congrArg (fun T : W →L[ℝ] W' => T (u b (𝒜.transition a b x))) (hL a b x hx)).symm⟩

theorem isConstantBundleMap_cotangentTensor (hI : LocalIsometryNaturality) (G : OrthonormalFrameMetric 𝒜) {L : W →L[ℝ] W'} (hL : κ.IsConstantBundleMap κ' L) :
    (κ.cotangentTensor G).IsConstantBundleMap (κ'.cotangentTensor G) (pullbackTensorMap 1 L) := fun a b x hx => by
  show pullbackTensorMap (G.transitionRotation a b x) (κ' a b x) ∘L pullbackTensorMap 1 L = pullbackTensorMap 1 L ∘L pullbackTensorMap (G.transitionRotation a b x) (κ a b x)
  rw [(hI.cotangentTensorMap_comp _ _ _ _).1, (hI.cotangentTensorMap_comp _ _ _ _).1, hL a b x hx]
  congr 1

theorem isSmoothSection_orthogonalSum {u : 𝒜.LocalFamily W} {v : 𝒜.LocalFamily W'} (hu : κ.IsSmoothSection u) (hv : κ'.IsSmoothSection v) :
    (κ.orthogonalSum κ').IsSmoothSection fun a x => WithLp.toLp 2 (u a x, v a x) :=
  ⟨fun a => (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.contDiff.comp_contDiffOn
      ((hu.1 a).prodMk (hv.1 a)), fun a b x hx => by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · show u a x = κ a b x (u b _)
      exact hu.2 a b x hx
    · show v a x = κ' a b x (v b _)
      exact hv.2 a b x hx⟩

theorem isConstantBundleMap_orthogonalSumFst : (κ.orthogonalSum κ').IsConstantBundleMap κ (orthogonalSumFst W W') := fun _ _ _ _ => by ext1 v; rfl
theorem isConstantBundleMap_orthogonalSumSnd : (κ.orthogonalSum κ').IsConstantBundleMap κ' (orthogonalSumSnd W W') := fun _ _ _ _ => by ext1 v; rfl

theorem isContinuous_inner_and_isSmooth_inner (hκ : κ.IsOrthogonalCocycle) {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    𝒜.IsContinuous (fun a x => ⟪u a x, v a x⟫) ∧ 𝒜.IsSmooth fun a x => ⟪u a x, v a x⟫ :=
  ⟨⟨fun a b x hx => by
      show ⟪u a x, v a x⟫ = ⟪u b _, v b _⟫
      rw [hu.2 a b x hx, hv.2 a b x hx, inner_apply_apply_of_isOrthogonalCocycle hκ a b x hx],
    fun a => (hu.1 a).continuousOn.inner (hv.1 a).continuousOn⟩,
   fun a => (hu.1 a).inner ℝ (hv.1 a)⟩

theorem isContinuous_norm_and_sq_and_isSmooth_sq (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    𝒜.IsContinuous (fun a x => ‖u a x‖) ∧ 𝒜.IsContinuous (fun a x => ‖u a x‖ ^ 2) ∧
      𝒜.IsSmooth fun a x => ‖u a x‖ ^ 2 := by
  have hf : 𝒜.IsCompatible fun a x => ‖u a x‖ := fun a b x hx => by
    show ‖u a x‖ = ‖u b _‖
    rw [hu.2 a b x hx, hκ.norm_apply_eq a b x hx]
  refine ⟨⟨hf, fun a => (hu.1 a).continuousOn.norm⟩, ⟨fun a b x hx => ?_,
    fun a => (hu.1 a).continuousOn.norm.pow 2⟩, fun a => (hu.1 a).norm_sq ℝ⟩
  show ‖u a x‖ ^ 2 = ‖u b _‖ ^ 2
  rw [show ‖u a x‖ = ‖u b _‖ from hf a b x hx]

theorem trivial_isSmoothSection_iff {f : 𝒜.LocalFamily W} : (TransitionCocycle.trivial 𝒜 W).IsSmoothSection f ↔ 𝒜.IsSmooth f ∧ 𝒜.IsCompatible f := Iff.rfl

end CocycleBundleSections
end MonopoleEquations
