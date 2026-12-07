import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FoldChartGluing

section
variable {W W' W₂ W₂' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  [NormedAddCommGroup W₂'] [InnerProductSpace ℝ W₂']

theorem orthogonalSum_ext {z z' : OrthogonalSum W W'} (h1 : z.fst = z'.fst) (h2 : z.snd = z'.snd) : z = z' :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem contDiffOn_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace}
    {f : RealFourSpace → A →L[ℝ] W} {g : RealFourSpace → A →L[ℝ] W'} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => orthogonalSumProd (f x) (g x)) U := by
  simp only [QuaternionicConnectionTensor.orthogonalSumProd_eq_add_comp (f _) (g _)]
  exact (contDiffOn_const.clm_comp hf).add (contDiffOn_const.clm_comp hg)

theorem firstOrderOperator_orthogonalSum (e : Frame) (Γ : Connection W) (Γ₂ : Connection W₂) (γ : Fin 4 → W →L[ℝ] W')
    (γ₂ : Fin 4 → W₂ →L[ℝ] W₂') {u : RealFourSpace → OrthogonalSum W W₂} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) :
    covariantFirstOrderOperator e (Γ.orthogonalSum Γ₂) (fun i => orthogonalSumProd (γ i ∘L orthogonalSumFst W W₂) (γ₂ i ∘L orthogonalSumSnd W W₂)) u x =
      WithLp.toLp 2 (covariantFirstOrderOperator e Γ γ (fun y => (u y).fst) x, covariantFirstOrderOperator e Γ₂ γ₂ (fun y => (u y).snd) x) := by
  have h1 : ∀ i, e.directionalDeriv i (fun y => (u y).fst) x = (e.directionalDeriv i u x).fst := fun i =>
    Frame.directionalDeriv_continuousLinearMap (orthogonalSumFst W W₂) hu i
  have h2 : ∀ i, e.directionalDeriv i (fun y => (u y).snd) x = (e.directionalDeriv i u x).snd := fun i =>
    Frame.directionalDeriv_continuousLinearMap (orthogonalSumSnd W W₂) hu i
  apply orthogonalSum_ext
  · rw [← orthogonalSumFst_apply, covariantFirstOrderOperator, map_sum]
    show _ = covariantFirstOrderOperator e Γ γ (fun y => (u y).fst) x
    simp only [covariantFirstOrderOperator, covariantDerivAlong, h1]
    rfl
  · rw [← orthogonalSumSnd_apply, covariantFirstOrderOperator, map_sum]
    show _ = covariantFirstOrderOperator e Γ₂ γ₂ (fun y => (u y).snd) x
    simp only [covariantFirstOrderOperator, covariantDerivAlong, h2]
    rfl

theorem neg_firstOrderOperator_inl_eq_covariantDeriv [Fact CodiffSelfDualIdentities] (e : Frame) (Γ : Connection W) (Γ₂ : Connection W₂) (γ₂ : Fin 4 → W₂ →L[ℝ] W₂')
    {f : RealFourSpace → W} {u : RealFourSpace → OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) W₂} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x)
    (hu : u =ᶠ[𝓝 x] fun y => WithLp.toLp 2 (WithLp.toLp 2 (f y, 0), 0)) :
    -covariantFirstOrderOperator e ((Γ.orthogonalSum (Γ.selfDualTensor e)).orthogonalSum Γ₂) (fun i => orthogonalSumProd (codiffSelfDualSymbolAdjoint W i ∘L orthogonalSumFst _ _) (γ₂ i ∘L orthogonalSumSnd _ _)) u x =
      WithLp.toLp 2 (covariantDeriv e Γ f x, 0) := by
  have hd : DifferentiableAt ℝ
      (fun y => (WithLp.toLp 2 (WithLp.toLp 2 (f y, 0), 0) : OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) W₂)) x :=
    (orthogonalSumProd (orthogonalSumProd (ContinuousLinearMap.id ℝ W) (0 : W →L[ℝ] SelfDualTensor W)) (0 : W →L[ℝ] W₂)).differentiableAt.comp x hf
  rw [(firstOrderOperator_congr hu _).eq_of_nhds, firstOrderOperator_orthogonalSum _ _ _ _ _ hd]
  have h := ((Fact.out (p := CodiffSelfDualIdentities)).neg_firstOrderOperator_adjoint_eq e Γ f (fun _ => 0) x hf (differentiableAt_const _)).1
  have h0 : divergence e (Γ.cotangentTensor e) (fun _ => selfDualToTwoTensor W 0) x = 0 := by
    simp [divergence, covariantDerivAlong]
  rw [h0, smul_zero, sub_zero] at h
  apply orthogonalSum_ext
  · exact h
  · show -covariantFirstOrderOperator e Γ₂ γ₂ (fun _ => 0) x = 0
    simp [covariantFirstOrderOperator, covariantDerivAlong]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem exists_contDiffOn_zeroOrderDeformation [Fact GaugeConnectionIdentities] (hP : P.IsQuaternionicUnitary) (t : GaugeFactor r s → ℝ) :
    ∃ L : V → (OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V →L[ℝ] OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V),
      (∀ Φ u, L Φ u = P.zerothOrderDeformation t Φ u) ∧
      ∀ (Φ : RealFourSpace → V) (U : Set RealFourSpace), ContDiffOn ℝ ∞ Φ U → ContDiffOn ℝ ∞ (fun x => L (Φ x)) U := by
  obtain ⟨-, -, h1, ⟨β0, h0, -⟩, -, β2, h2, -⟩ :=
    (Fact.out (p := GaugeConnectionIdentities)).isParallelBilinear_maps Frame.flat ∅ (0 : GaugePotential r s) hP
  obtain ⟨β1, h1, -⟩ := h1 t
  refine ⟨fun Φ => orthogonalSumProd (orthogonalSumProd ((-β0) Φ ∘L orthogonalSumSnd _ _) ((-(2 : ℝ) • β1) Φ ∘L orthogonalSumSnd _ _))
    (β2.flip Φ ∘L orthogonalSumFst _ _), fun Φ u => ?_, fun Φ U hΦ => ?_⟩
  · unfold QuaternionicRepresentation.zerothOrderDeformation
    rw [← h0, ← h1, ← h2]
    rfl
  · exact contDiffOn_orthogonalSumProd (contDiffOn_orthogonalSumProd (((-β0).contDiff.comp_contDiffOn hΦ).clm_comp contDiffOn_const)
      (((-(2 : ℝ) • β1).contDiff.comp_contDiffOn hΦ).clm_comp contDiffOn_const))
      ((β2.flip.contDiff.comp_contDiffOn hΦ).clm_comp contDiffOn_const)

theorem inner_zeroOrderDeformation_inl (t : GaugeFactor r s → ℝ) (Φ : V) (u : OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (ξ : InfinitesimalGaugeAlgebra r s) :
    ⟪P.zerothOrderDeformation t Φ u, WithLp.toLp 2 (WithLp.toLp 2 (ξ, 0), 0)⟫ =
      ⟪u, WithLp.toLp 2 (0, -P.infinitesimalAction ξ Φ)⟫ := by
  have hξ : ξ = ∑ α, ξ α • InfinitesimalGaugeAlgebra.basisVector α := by
    ext β; simp [InfinitesimalGaugeAlgebra.basisVector, Pi.single_apply, -Fintype.sum_sum_type]
  have : ⟪P.infinitesimalActionDual Φ u.snd, ξ⟫ = ⟪u.snd, P.infinitesimalAction ξ Φ⟫ := by
    conv_rhs => rw [hξ]
    simp only [map_sum, map_smul, sum_apply, smul_apply, inner_sum, inner_smul_right,
      PiLp.inner_apply, QuaternionicRepresentation.infinitesimalActionDual]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [real_inner_comm]
  simp only [QuaternionicRepresentation.zerothOrderDeformation, WithLp.prod_inner_apply, inner_zero_right, add_zero, zero_add,
    inner_neg_left, inner_neg_right, this]
  rfl

theorem exists_contDiffOn_bracket_action (P : QuaternionicRepresentation r s V) :
    ∃ L : SelfDualTensor (InfinitesimalGaugeAlgebra r s) → V → (InfinitesimalGaugeAlgebra r s →L[ℝ] OrthogonalSum (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) V),
      (∀ w v ξ, (∀ a, (L w v ξ).fst a = InfinitesimalGaugeAlgebra.bracket ξ (w a)) ∧ (L w v ξ).snd = P.infinitesimalAction ξ v) ∧
      ∀ (w : RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (v : RealFourSpace → V) (U : Set RealFourSpace), ContDiffOn ℝ ∞ w U → ContDiffOn ℝ ∞ v U →
        ContDiffOn ℝ ∞ (fun x => L (w x) (v x)) U :=
  ⟨fun w v => orthogonalSumProd (piLpCLM fun a => InfinitesimalGaugeAlgebra.bracket.flip (w a)) (P.infinitesimalAction.flip v), fun _ _ _ => ⟨fun _ => rfl, rfl⟩,
    fun _ _ _ hw hv => contDiffOn_orthogonalSumProd (contDiffOn_piLpCLM fun a =>
      InfinitesimalGaugeAlgebra.bracket.flip.contDiff.comp_contDiffOn (contDiffOn_piLp_iff.1 hw a))
      (P.infinitesimalAction.flip.contDiff.comp_contDiffOn hv)⟩
end

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W₁ W₂ W₃ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]
  [NormedAddCommGroup W₃] [InnerProductSpace ℝ W₃] [FiniteDimensional ℝ W₃]

theorem exists_sections_splitting_orthogonalSum [Fact LocalOperatorsExist] {κ₁ : TransitionCocycle 𝒜 W₁} {κ₂ : TransitionCocycle 𝒜 W₂} {κ₃ : TransitionCocycle 𝒜 W₃} (h₁ : κ₁.IsOrthogonalCocycle)
    (hY : (κ₂.orthogonalSum κ₃).IsOrthogonalCocycle) (hZ : ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).IsOrthogonalCocycle) :
    ∃ (pL : ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections →ₗ[ℝ] κ₁.smoothSections) (pY : ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections →ₗ[ℝ] (κ₂.orthogonalSum κ₃).smoothSections)
      (iL : κ₁.smoothSections →ₗ[ℝ] ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections) (iY : (κ₂.orthogonalSum κ₃).smoothSections →ₗ[ℝ] ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections),
      IsZerothOrderDiffOp pL ∧ IsZerothOrderDiffOp pY ∧ IsZerothOrderDiffOp iL ∧ IsZerothOrderDiffOp iY ∧
      (∀ ξ a, ∀ x ∈ 𝒜.chartTarget a, (iL ξ).1 a x = WithLp.toLp 2 (WithLp.toLp 2 (ξ.1 a x, 0), 0)) ∧
      (∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst ∧
        (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd)) ∧
      (∀ w, iL (pL w) + iY (pY w) = w) ∧ (∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0) ∧
      ∀ y, pY (iY y) = y ∧ pL (iY y) = 0 := by
  have M := Fact.out (p := LocalOperatorsExist) X 𝒜
  obtain ⟨pL, hpL⟩ := (M _ _ hZ _ _ h₁).2.2.2.1 (orthogonalSumFst W₁ W₂ ∘L orthogonalSumFst _ W₃)
    fun a b x _ => by ext w; rfl
  obtain ⟨pY, hpY⟩ := (M _ _ hZ _ _ hY).2.2.2.1 (orthogonalSumProd (orthogonalSumSnd W₁ W₂ ∘L orthogonalSumFst _ W₃) (orthogonalSumSnd _ W₃))
    fun a b x _ => by ext w : 1; rfl
  obtain ⟨iL, hiL⟩ := (M _ _ h₁ _ _ hZ).2.2.2.1 (orthogonalSumProd (orthogonalSumProd (ContinuousLinearMap.id ℝ W₁) 0) 0)
    fun a b x _ => by
      ext w : 1
      exact orthogonalSum_ext (orthogonalSum_ext rfl (map_zero (κ₂ a b x))) (map_zero (κ₃ a b x))
  obtain ⟨iY, hiY⟩ := (M _ _ hY _ _ hZ).2.2.2.1 (orthogonalSumProd (orthogonalSumProd 0 (orthogonalSumFst W₂ W₃)) (orthogonalSumSnd W₂ W₃))
    fun a b x _ => by
      ext w : 1
      exact orthogonalSum_ext (orthogonalSum_ext (map_zero (κ₁ a b x)) rfl) rfl
  have e1 := (M _ _ h₁ _ _ h₁).1
  have eY := (M _ _ hY _ _ h₁).1
  have eZ := (M _ _ hZ _ _ h₁).1
  refine ⟨pL, pY, iL, iY, ⟨_, fun _ => contDiffOn_const, hpL⟩, ⟨_, fun _ => contDiffOn_const, hpY⟩,
    ⟨_, fun _ => contDiffOn_const, hiL⟩, ⟨_, fun _ => contDiffOn_const, hiY⟩, hiL,
    fun w a x hx => ⟨hpL w a x hx, hpY w a x hx⟩, fun w => eZ _ _ fun a x hx => ?_,
    fun ξ => ⟨e1 _ _ fun a x hx => ?_, eY _ _ fun a x hx => ?_⟩,
    fun y => ⟨eY _ _ fun a x hx => ?_, e1 _ _ fun a x hx => ?_⟩⟩
  · show (iL (pL w)).1 a x + (iY (pY w)).1 a x = _
    rw [hiL _ a x hx, hiY _ a x hx, hpL _ a x hx, hpY _ a x hx]
    exact orthogonalSum_ext (orthogonalSum_ext (add_zero _) (zero_add _)) (zero_add _)
  · rw [hpL _ a x hx, hiL _ a x hx]; rfl
  · rw [hpY _ a x hx, hiL _ a x hx]; rfl
  · rw [hpY _ a x hx, hiY _ a x hx]; rfl
  · rw [hpL _ a x hx, hiY _ a x hx]; rfl

end FoldChartGluing
end MonopoleEquations
