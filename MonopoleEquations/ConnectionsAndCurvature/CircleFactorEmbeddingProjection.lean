import MonopoleEquations.ConnectionsAndCurvature.CircleFactorFieldStrength
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleFactorFlatness
variable {r s : ℕ}

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem cotangentTensorMap_comp_comm (O : RealFourSpace →L[ℝ] RealFourSpace) {κ : W →L[ℝ] W} {κ' : W' →L[ℝ] W'} {L : W →L[ℝ] W'}
    (h : ∀ v, κ' (L v) = L (κ v)) : pullbackTensorMap O κ' ∘L pullbackTensorMap 1 L = pullbackTensorMap 1 L ∘L pullbackTensorMap O κ := by
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_
  simp only [ContinuousLinearMap.comp_apply, cotangentTensorMap_one_apply]
  rw [cotangentTensorMap_apply, cotangentTensorMap_apply, map_sum]
  simp only [cotangentTensorMap_one_apply, map_smul, h]
end

def circleFactorEmbedding (b : Fin s) : CotangentTensor ℝ →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  pullbackTensorMap 1 (ContinuousLinearMap.toSpanSingleton ℝ (InfinitesimalGaugeAlgebra.basisVector (.inr b)))

def circleFactorProjection (b : Fin s) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor ℝ := pullbackTensorMap 1 (piLpProj ℝ (.inr b : GaugeAlgebraBasisIndex r s))

theorem circleFactorEmbedding_apply (b : Fin s) (v : CotangentTensor ℝ) (i : Fin 4) (β : GaugeAlgebraBasisIndex r s) :
    circleFactorEmbedding b v i β = v i * (if β = .inr b then 1 else 0) := by
  simp [circleFactorEmbedding, cotangentTensorMap_one_apply, InfinitesimalGaugeAlgebra.basisVector, PiLp.single_apply]

theorem circleFactorProjection_apply (b : Fin s) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (i : Fin 4) : circleFactorProjection b w i = w i (.inr b) := by
  simp [circleFactorProjection, cotangentTensorMap_one_apply]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isConstantBundleMap_circleFactorEmbedding (M : CompatibleMetric B) (b : Fin s) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsConstantBundleMap (B.adjointCocycle.cotangentTensor M.frameGeometry) (circleFactorEmbedding b) := by
  intro a a' x hx
  have hk : SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x ∈ unitary (GaugeAmbientAlgebra r s) := ReducibleConnectionCharge.snd_snd_mem_unitary (B.liftedTransition_mem_unitary a a' x hx)
  simp only [TransitionCocycle.cotangentTensor, TransitionCocycle.trivial, LiftedPrincipalBundle.adjointCocycle, circleFactorEmbedding]
  refine cotangentTensorMap_comp_comm _ fun v => ?_
  simp [ReducibleConnectionCharge.adjointAction_basisVector_inr hk]

theorem isConstantBundleMap_circleFactorProjection (M : CompatibleMetric B) (b : Fin s) :
    (B.adjointCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) (circleFactorProjection b) := by
  intro a a' x hx
  have hk : SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x ∈ unitary (GaugeAmbientAlgebra r s) := ReducibleConnectionCharge.snd_snd_mem_unitary (B.liftedTransition_mem_unitary a a' x hx)
  simp only [TransitionCocycle.cotangentTensor, TransitionCocycle.trivial, LiftedPrincipalBundle.adjointCocycle, circleFactorProjection]
  refine cotangentTensorMap_comp_comm _ fun v => ?_
  simp [InfinitesimalGaugeAlgebra.adjointAction_inr, ((mem_unitary_iff _).1 hk).2 b]

theorem isSmoothSection_finset_sum [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) {ι : Type} (t : Finset ι)
    {f : ι → 𝒜.LocalFamily W} (hf : ∀ i, κ.IsSmoothSection (f i)) : κ.IsSmoothSection fun a x => ∑ i ∈ t, f i a x := by
  classical
  have hA := (Fact.out (p := HasSmoothSectionCalculus)) G κ κ
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hA.isSmoothSection_zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact hA.isSmoothSection_add (hf i) ih

theorem exists_isConnection_fieldStrength_inr_eq_zero [Fact SphereClosedFormsExact] [Fact HasSmoothSectionCalculus] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities]
    (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (S : Set (Fin s)) (hP : P.IsQuaternionicUnitary)
    (hT : Nonempty (InversionChartPair X)) (hA : M.IsConnection A) :
    ∃ A₁, M.IsConnection A₁ ∧ (∀ a x i α, (∀ b ∈ S, α ≠ .inr b) → A₁ a x i α = A a x i α) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, ∀ b ∈ S, fieldStrength (M.frame a) (A₁ a) x i j (.inr b) = 0 := by
  classical
  have hcl : ∀ b : Fin s, M.frameGeometry.IsClosedTwoForm
      (fun a x => ReducibleConnectionCharge.innerTwoForm 1 (fieldStrength (M.frame a) (A a) x) (InfinitesimalGaugeAlgebra.basisVector (.inr b))) := fun b => by
    have hη : B.adjointCocycle.IsSmoothSection (fun _ _ => InfinitesimalGaugeAlgebra.basisVector (.inr b)) :=
      ⟨fun _ => contDiffOn_const, fun a a' x hx =>
        (ReducibleConnectionCharge.adjointAction_basisVector_inr (ReducibleConnectionCharge.snd_snd_mem_unitary (B.liftedTransition_mem_unitary a a' x hx)) b).symm⟩
    have hpar : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (fun _ => InfinitesimalGaugeAlgebra.basisVector (.inr b)) x = 0 :=
      fun a x _ => by
        refine PiLp.ext fun i => ?_
        simp [covariantDerivAlong, adjointConnection, ReducibleConnectionCharge.bracket_basisVector_inr]
    exact ReducibleConnectionCharge.isClosedTwoForm_innerTwoForm_of_parallel M hP hA hη hpar 1
  have hex := fun b => ((Fact.out (p := SphereClosedFormsExact)) M.frameGeometry hT).1 _ (hcl b)
  choose α hα hdα using hex
  have hC := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) (B.adjointCocycle.cotangentTensor M.frameGeometry)
  have hC' := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) (B.adjointCocycle.cotangentTensor M.frameGeometry)
  let u : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s)) := fun a x => ∑ b, if b ∈ S then -circleFactorEmbedding b (α b a x) else 0
  have hu : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection u := by
    refine isSmoothSection_finset_sum M.frameGeometry _ Finset.univ fun b => ?_
    by_cases hb : b ∈ S
    · simp only [hb, if_true]
      exact hC'.isSmoothSection_neg (hC.isSmoothSection_map (isConstantBundleMap_circleFactorEmbedding M b) (hα b))
    · simp only [hb, if_false]
      exact hC'.isSmoothSection_zero
  have hops := (Fact.out (p := HasSmoothOperations)) M (fun _ => 0) hP
  have hA₁ : M.IsConnection fun a x => A a x + u a x := hops.isConnection_add_of_isSmoothSection hA hu
  have happ : ∀ a x i β, u a x i β =
      ∑ b, if b ∈ S then -(α b a x i * (if β = .inr b then 1 else 0)) else 0 := by
    intro a x i β
    simp only [u, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ S <;> simp [hb, circleFactorEmbedding_apply]
  refine ⟨fun a x => A a x + u a x, hA₁, fun a x i β hβ => ?_, fun a x hx i j b hb => ?_⟩
  · simp only [PiLp.add_apply, happ]
    rw [Finset.sum_eq_zero, add_zero]
    intro c _
    by_cases h1 : c ∈ S
    · have : β ≠ .inr c := hβ c h1
      simp [h1, this]
    · simp [h1]
  · have hdA : DifferentiableAt ℝ (A a) x := (M.frame_isSmoothOn a).differentiableAt (hA.smooth a) hx
    have hdA₁ : DifferentiableAt ℝ (fun y => A a y + u a y) x :=
      (M.frame_isSmoothOn a).differentiableAt (hA₁.smooth a) hx
    have hdαb : DifferentiableAt ℝ (α b a) x := (M.frame_isSmoothOn a).differentiableAt ((hα b).1 a) hx
    have hc : componentOneForm b (fun y => A a y + u a y) = fun y => componentOneForm b (A a) y - α b a y := by
      funext y; ext k
      simp only [componentOneForm, PiLp.add_apply, PiLp.sub_apply, happ]
      rw [Finset.sum_eq_single b]
      · simp [hb]; ring
      · intro c _ hcb; by_cases h1 : c ∈ S <;> simp [h1, Ne.symm hcb]
      · simp
    rw [fieldStrength_inr_eq_frameExteriorDeriv hdA₁, hc, frameExteriorDeriv_sub (differentiableAt_componentOneForm hdA b) hdαb, ← fieldStrength_inr_eq_frameExteriorDeriv hdA, ← antisymmetrize_covariantDeriv_eq_frameExteriorDeriv hdαb]
    have h2 : antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α b a) x) =
        ReducibleConnectionCharge.innerTwoForm 1 (fieldStrength (M.frame a) (A a) x) (InfinitesimalGaugeAlgebra.basisVector (.inr b)) := hdα b a x hx
    rw [h2]
    simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.inner_single_right]

end
end CircleFactorFlatness
end MonopoleEquations
