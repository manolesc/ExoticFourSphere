import MonopoleEquations.ConnectionsAndCurvature.ReducibleConnectionChargeVanishing
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ReducibleConnectionCharge
variable {r s : ℕ}

theorem star_real_smul (c : ℝ) (g : GaugeAmbientAlgebra r s) : star (c • g) = c • star g := by
  rw [← QuaternionStarNorm.starContinuousLinearMap_apply, map_smul, QuaternionStarNorm.starContinuousLinearMap_apply]

theorem adjointAction_basisVector_inr {k : GaugeAmbientAlgebra r s} (hk : k ∈ unitary (GaugeAmbientAlgebra r s)) (b : Fin s) :
    InfinitesimalGaugeAlgebra.adjointAction k (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = InfinitesimalGaugeAlgebra.basisVector (.inr b) := by
  ext (⟨a, m⟩ | b')
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]; simp [InfinitesimalGaugeAlgebra.basisVector]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr, ((mem_unitary_iff k).1 hk).2 b']; simp

theorem bracket_basisVector_inr (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = 0 := by
  ext (⟨a, m⟩ | b')
  · rw [InfinitesimalGaugeAlgebra.bracket_inl]; fin_cases m <;> simp [InfinitesimalGaugeAlgebra.basisVector, cross_apply]
  · rw [InfinitesimalGaugeAlgebra.bracket_inr]; rfl

theorem covariantDerivAlong_ofGaugeAlgebra_eq_zero {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {x : RealFourSpace} (hd : DifferentiableAt ℝ g x)
    (hu : ∀ᶠ y in 𝓝 x, g y ∈ unitary (GaugeAmbientAlgebra r s)) (hA : gaugeTransform e g A x = A x) (i : Fin 4) :
    covariantDerivAlong e (adjointConnection A) i (fun y => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g y)) x = 0 := by
  have h1 : e.directionalDeriv i (fun y => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g y)) x = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x) := Frame.directionalDeriv_continuousLinearMap _ hd i
  simp only [covariantDerivAlong, adjointConnection]
  rw [h1, directionalDeriv_eq_of_gaugeTransform_eq hd hu hA i]
  have hs : star (g x - InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g x))) = g x - InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g x)) := by
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, star_sub, star_real_smul, star_sub, star_star]; module
  have hA' : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) := InfinitesimalGaugeAlgebra.star_toGaugeAlgebra _
  have key : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * g x) +
      InfinitesimalGaugeAlgebra.bracket (A x i) (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g x)) =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((g x - InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g x))) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * (g x - InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g x)))) := by
    rw [GaugeAlgebraBracketFormulas.bracket_def, ← map_add]; congr 1; noncomm_ring
  rw [key]
  apply ofGaugeAlgebra_eq_zero_of_star_eq
  rw [star_sub, star_mul, star_mul, hs, hA']; noncomm_ring

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem topologicalCharge_inr_eq_zero [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] (M : CompatibleMetric B)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary) (hT : Nonempty (InversionChartPair X)) (hA : M.IsConnection A)
    (b : Fin s) : M.topologicalCharge (.inr b) A = 0 := by
  have hη : B.adjointCocycle.IsSmoothSection (fun _ _ => InfinitesimalGaugeAlgebra.basisVector (.inr b)) :=
    ⟨fun _ => contDiffOn_const, fun a a' x hx => (adjointAction_basisVector_inr (snd_snd_mem_unitary (B.liftedTransition_mem_unitary a a' x hx)) b).symm⟩
  have hpar : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (fun _ => InfinitesimalGaugeAlgebra.basisVector (.inr b)) x = 0 :=
    fun a x _ => by
      refine PiLp.ext fun i => ?_
      simp [covariantDerivAlong, adjointConnection, bracket_basisVector_inr]
  exact topologicalCharge_eq_zero_of_isClosedTwoForm M hP hT (.inr b) (isClosedTwoForm_innerTwoForm_of_parallel M hP hA hη hpar 1) (fun a x _ => topologicalChargeDensity_inr_eq _ b)

theorem parallelSection_inl_eq_zero_and_inr_const [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact ParallelSectionProperties]
    [Fact ClutchedBundleHasRoundMetric] (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary) (hT : Nonempty (InversionChartPair X))
    (hA : M.IsConnection A) (ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)) (hξ : B.adjointCocycle.IsSmoothSection ξ)
    (hpar : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (ξ a) x = 0) :
    (∀ f : Fin r, M.topologicalCharge (.inl f) A ≠ 0 → ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, ξ a x (.inl (f, m)) = 0) ∧
    ∀ b : Fin s, ∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ξ a x (.inr b) = c := by
  obtain ⟨T⟩ := hT
  haveI : ConnectedSpace X := ((Fact.out (p := ClutchedBundleHasRoundMetric)) P T (fun _ => 1) hP
    ⟨contDiffOn_const, fun _ _ => one_mem _⟩).2.2.1
  have hvAd : B.adjointCocycle.IsOrthogonalCocycle := ((Fact.out (p := HasAssociatedBundleCocycles)) B.adjointCocycle hP : B.HasOrthogonalAssociatedCocycles B.adjointCocycle).adjointCocycle_isOrthogonalCocycle
  have hcAd : B.adjointCocycle.IsMetricConnection M.frameGeometry (fun a => adjointConnection (A a)) :=
    ((Fact.out (p := HasSmoothOperations)) M (fun _ => 0) hP).adjointConnection_isMetricConnection hA
  have hPS := (Fact.out (p := ParallelSectionProperties)) M.frameGeometry B.adjointCocycle (fun a => adjointConnection (A a)) hvAd hcAd
  have h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, covariantDerivAlong (M.frame a) (adjointConnection (A a)) i (ξ a) x = 0 := fun a x hx i => by
    have := congrArg (fun w : CotangentTensor (InfinitesimalGaugeAlgebra r s) => w i) (hpar a x hx)
    simpa using this
  refine ⟨fun f hf a x hx m => ?_, fun b => ?_⟩
  · let t : GaugeFactor r s → ℝ := fun φ => if φ = .inl f then 1 else 0
    let η : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s) := fun a x => InfinitesimalGaugeAlgebra.couplingScale t (ξ a x)
    have hHom : B.adjointCocycle.IsConstantBundleMap B.adjointCocycle (InfinitesimalGaugeAlgebra.couplingScale t) := by
      intro a b x _
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.adjointCocycle, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
    have hηs : B.adjointCocycle.IsSmoothSection η := ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_map hHom hξ
    have hηp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (η a) x = 0 := fun a x hx => by
      refine PiLp.ext fun i => ?_
      have hd : DifferentiableAt ℝ (ξ a) x := (M.frame_isSmoothOn a).differentiableAt (hξ.1 a) hx
      have h1 := h0 a x hx i
      simp only [covariantDerivAlong, adjointConnection] at h1
      show covariantDerivAlong (M.frame a) (adjointConnection (A a)) i (fun y => InfinitesimalGaugeAlgebra.couplingScale t (ξ a y)) x = 0
      simp only [covariantDerivAlong, adjointConnection]
      rw [Frame.directionalDeriv_continuousLinearMap _ hd, ← InfinitesimalGaugeAlgebra.couplingScale_bracket, ← map_add, h1, map_zero]
    obtain ⟨⟨c, hc⟩, hcurv⟩ := hPS.2 η hηs hηp
    have hsupp : ∀ a x, ∀ α : GaugeAlgebraBasisIndex r s, α.factor ≠ .inl f → η a x α = 0 := fun a x α h => by
      simp [η, InfinitesimalGaugeAlgebra.couplingScale_apply, t, h]
    have hval : ξ a x (.inl (f, m)) = η a x (.inl (f, m)) := by
      simp [η, InfinitesimalGaugeAlgebra.couplingScale_apply, t, GaugeAlgebraBasisIndex.factor]
    have hnorm : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∑ k, η a x (.inl (f, k)) ^ 2 = c ^ 2 := fun a x hx => by
      rw [← hc a x hx, ← real_inner_self_eq_norm_sq, inner_eq_sum_of_factor_support _ _ f (hsupp a x)]
      simp [sq]
    by_cases hc0 : c = 0
    · rw [hval]
      have h1 := hnorm a x hx
      rw [hc0, zero_pow two_ne_zero] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).1 h1 m (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    · exfalso
      apply hf
      have hbr : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, InfinitesimalGaugeAlgebra.bracket (fieldStrength (M.frame a) (A a) x i j) (η a x) = 0 :=
        fun a x hx i j => by
          have h1 : curvature (M.frame a) (adjointConnection (A a)) x i j (η a x) = 0 := hcurv a x hx i j
          rw [((Fact.out (p := GaugeConnectionIdentities)).adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)).2.2.1 x hx i j] at h1
          exact h1
      exact topologicalCharge_eq_zero_of_isClosedTwoForm M hP ⟨T⟩ (.inl f) (isClosedTwoForm_innerTwoForm_of_parallel M hP hA hηs hηp c⁻¹)
        (fun a x hx => topologicalChargeDensity_inl_eq _ _ f hc0 (hsupp a x) (hnorm a x hx) (hbr a x hx))
  · have hvT : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle :=
      ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
    have hcT : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.1
    have hparallel := (Fact.out (p := ParallelSectionProperties)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) 0 hvT hcT
    refine hparallel.1 (fun a x => ξ a x (.inr b)) ?_ ?_ ?_
    · intro a a' x hx
      have h1 := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v (.inr b)) (hξ.2 a a' x hx)
      simp only [LiftedPrincipalBundle.adjointCocycle] at h1
      simp only
      rw [h1, InfinitesimalGaugeAlgebra.adjointAction_inr, ((mem_unitary_iff (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)).1 (snd_snd_mem_unitary (B.liftedTransition_mem_unitary a a' x hx))).2 b]
      simp
    · intro a
      exact (contDiffOn_piLp_iff.1 (hξ.1 a)) (.inr b)
    · intro a x hx i
      have hd : DifferentiableAt ℝ (ξ a) x := (M.frame_isSmoothOn a).differentiableAt (hξ.1 a) hx
      have h1 := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v (.inr b)) (h0 a x hx i)
      simp only [covariantDerivAlong, adjointConnection, PiLp.add_apply, InfinitesimalGaugeAlgebra.bracket_inr, add_zero] at h1
      show (M.frame a).directionalDeriv i (fun y => ξ a y (.inr b)) x = 0
      rw [← Frame.directionalDeriv_piLp_apply hd]
      simpa using h1

end
end ReducibleConnectionCharge
end MonopoleEquations
