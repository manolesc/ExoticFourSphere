import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace MetricConnectionSmoothSections
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem isContinuous_and_isSmooth_scalarCurvature [Fact NaturalUnderLocalIsometry] (G : OrthonormalFrameMetric 𝒜) : 𝒜.IsContinuous G.scalarCurvature ∧ 𝒜.IsSmooth G.scalarCurvature := by
  have hsm : 𝒜.IsSmooth G.scalarCurvature := fun a => (G.frame_isSmoothOn a).contDiffOn_scalarCurvature
  exact ⟨⟨fun a b x hx => ((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq (G.frame_isLocalIsometry a b) x hx).2,
    fun a => (hsm a).continuousOn⟩, hsm⟩

theorem isMetricConnection_trivial_zero (G : OrthonormalFrameMetric 𝒜) : (TransitionCocycle.trivial 𝒜 W).IsMetricConnection G 0 := by
  refine ⟨fun a => Connection.isMetricOn_zero, fun a b => ?_⟩
  have ht : TransitionCocycle.trivial 𝒜 W a b = fun _ => 1 := rfl
  refine ⟨contDiffOn_const, fun x hx i => ?_⟩
  simp [ht, Connection.pullback]

theorem isParallel_add {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {κ₁ κ₂ : RealFourSpace → (W →L[ℝ] W')}
    (hU : IsOpen U) (h₁ : IsParallel e U Γ Γ' κ₁) (h₂ : IsParallel e U Γ Γ' κ₂) :
    IsParallel e U Γ Γ' (fun x => κ₁ x + κ₂ x) := by
  refine ⟨h₁.contDiffOn.add h₂.contDiffOn, fun x hx i => ?_⟩
  have d1 := (h₁.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have d2 := (h₂.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [Frame.directionalDeriv_add d1 d2, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ← h₁.frameDeriv_add_comp_eq_comp x hx i, ← h₂.frameDeriv_add_comp_eq_comp x hx i]
  abel

theorem pullback_orthogonalSum (Γ : Connection W) (Γ' : Connection W') (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) :
    (Γ.orthogonalSum Γ').pullback ψ O = (Γ.pullback ψ O).orthogonalSum (Γ'.pullback ψ O) := by
  funext x i
  ext w : 1
  apply WithLp.ofLp_injective
  ext <;> simp [Connection.pullback, Connection.orthogonalSum, orthogonalSumProd, WithLp.ofLp_sum, Prod.fst_sum, Prod.snd_sum]

theorem isMetricConnection_orthogonalSum [Fact ParallelMapProperties] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {Γ : Fin 𝒜.numCharts → Connection W}
    {κ' : TransitionCocycle 𝒜 W'} {Γ' : Fin 𝒜.numCharts → Connection W'} (hκ : κ.IsMetricConnection G Γ) (hκ' : κ'.IsMetricConnection G Γ') :
    (κ.orthogonalSum κ').IsMetricConnection G fun a => (Γ a).orthogonalSum (Γ' a) := by
  have P := (Fact.out : ParallelMapProperties)
  refine ⟨fun a => (hκ.isMetricOn a).orthogonalSum (hκ'.isMetricOn a), fun a b => ?_⟩
  have hU : IsOpen (𝒜.overlap a b) := (G.frame_isLocalIsometry a b).source_smoothOn.isOpen
  rw [pullback_orthogonalSum]
  have s1 := P.isParallel_orthogonalSum_maps (G.frame a) (𝒜.overlap a b) ((Γ b).pullback (𝒜.transition a b) (G.transitionRotation a b))
    ((Γ' b).pullback (𝒜.transition a b) (G.transitionRotation a b))
  have s2 := P.isParallel_orthogonalSum_maps (G.frame a) (𝒜.overlap a b) (Γ a) (Γ' a)
  have c1 := P.isParallel_comp hU (P.isParallel_comp hU s1.1 (hκ.isParallel_pullback a b)) s2.2.2.1
  have c2 := P.isParallel_comp hU (P.isParallel_comp hU s1.2.1 (hκ'.isParallel_pullback a b)) s2.2.2.2
  have := isParallel_add hU c1 c2
  convert this using 1
  funext x
  show orthogonalSumProd _ _ = _
  rw [QuaternionicConnectionTensor.orthogonalSumProd_eq_add_comp]
  rfl

theorem isConstantBundleMap_principalSymbol_adjoint [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜)
    {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)}
    (hadj : ∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫) (hγ : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) :
    (κ'.cotangentTensor G).IsConstantBundleMap κ (principalSymbol γs) := by
  intro a b x hx
  have C := (Fact.out (p := HasSmoothSectionCalculus)) G κ κ'
  have C' := (Fact.out (p := HasSmoothSectionCalculus)) G κ' κ
  ext w
  apply ext_inner_right ℝ
  intro z
  obtain ⟨z0, rfl⟩ : ∃ z0, κ a b x z0 = z := ⟨κ b a (𝒜.transition a b x) z, by
    have := congrArg (fun L => L z) (C.apply_mul_apply_transition_eq_one hκ a b x hx).1
    simpa using this⟩
  have key : ∀ j, κ' a b x (γ j z0) = ∑ i, G.transitionRotation a b x (EuclideanSpace.single i 1) j • γ i (κ a b x z0) := by
    intro j
    have h := congrArg (fun L => L (WithLp.toLp 2 (Pi.single j z0) : CotangentTensor W)) (hγ a b x hx)
    simpa [TransitionCocycle.cotangentTensor, Pi.single_apply, apply_ite, Finset.sum_ite_eq'] using h
  rw [ContinuousLinearMap.comp_apply, C.inner_apply_apply_eq hκ a b x hx, ContinuousLinearMap.comp_apply]
  have hadj' : ∀ i v w, ⟪γs i w, v⟫ = ⟪w, γ i v⟫ := fun i v w => by
    rw [real_inner_comm, ← hadj, real_inner_comm]
  simp only [principalSymbol_apply, sum_inner, hadj']
  simp only [TransitionCocycle.cotangentTensor, cotangentTensorMap_apply, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C'.inner_apply_apply_eq hκ' a b x hx (w j) (γ j z0), key, inner_sum]
  simp only [real_inner_smul_right]

end MetricConnectionSmoothSections
end MonopoleEquations
