import MonopoleEquations.ConnectionsAndCurvature.ParallelEndomorphisms
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FactorProjectionParallel
variable {r s : ℕ}

theorem adjointAction_inv_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    InfinitesimalGaugeAlgebra.adjointAction g * InfinitesimalGaugeAlgebra.adjointAction (star g) = 1 ∧ InfinitesimalGaugeAlgebra.adjointAction (star g) * InfinitesimalGaugeAlgebra.adjointAction g = 1 := by
  rw [← InfinitesimalGaugeAlgebra.adjointAction_mul, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, Unitary.star_mul_self_of_mem hg,
    InfinitesimalGaugeAlgebra.adjointAction_one]
  exact ⟨rfl, rfl⟩

theorem gaugePart_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hk ⊢
  exact ⟨congrArg (fun k : SpinGaugeMonoid r s => k.2.2) hk.1, congrArg (fun k : SpinGaugeMonoid r s => k.2.2) hk.2⟩

section
variable (f : Fin r) {T : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} (h2 : T * T = T) (hc : T * factorProjection (s := s) f = factorProjection (s := s) f * T)
  (hsa : ∀ ξ η, ⟪T ξ, η⟫ = ⟪ξ, T η⟫)
include h2 hc hsa

theorem isProjection_mul_factorProjection : (T * factorProjection (s := s) f) * (T * factorProjection (s := s) f) = T * factorProjection (s := s) f ∧
    (∀ ξ η, ⟪(T * factorProjection (s := s) f) ξ, η⟫ = ⟪ξ, (T * factorProjection (s := s) f) η⟫) ∧ factorProjection (s := s) f * (T * factorProjection (s := s) f) = T * factorProjection (s := s) f := by
  have e1 : factorProjection (s := s) f * (T * factorProjection (s := s) f) = T * factorProjection (s := s) f := by
    rw [← mul_assoc, ← hc, mul_assoc, factorProjection_mul_self]
  refine ⟨?_, fun ξ η => ?_, e1⟩
  · rw [mul_assoc, e1, ← mul_assoc, h2]
  · show ⟪T (factorProjection (s := s) f ξ), η⟫ = ⟪ξ, T (factorProjection (s := s) f η)⟫
    rw [hsa, inner_factorProjection_left]
    exact congrArg _ (ContinuousLinearMap.ext_iff.1 hc η).symm

theorem isProjection_factorProjection_sub_mul : (factorProjection (s := s) f - T * factorProjection (s := s) f) * (factorProjection (s := s) f - T * factorProjection (s := s) f) = factorProjection (s := s) f - T * factorProjection (s := s) f ∧
    (∀ ξ η, ⟪(factorProjection (s := s) f - T * factorProjection (s := s) f) ξ, η⟫ = ⟪ξ, (factorProjection (s := s) f - T * factorProjection (s := s) f) η⟫) ∧
      factorProjection (s := s) f * (factorProjection (s := s) f - T * factorProjection (s := s) f) = factorProjection (s := s) f - T * factorProjection (s := s) f := by
  obtain ⟨r1, r2, r3⟩ := isProjection_mul_factorProjection f h2 hc hsa
  have e2 : T * factorProjection (s := s) f * factorProjection (s := s) f = T * factorProjection (s := s) f := by rw [mul_assoc, factorProjection_mul_self]
  refine ⟨?_, fun ξ η => ?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, factorProjection_mul_self, r3, e2, r1]; abel
  · simp only [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right]
    rw [inner_factorProjection_left, r2]
  · rw [mul_sub, factorProjection_mul_self, r3]
end

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem trivial_isOrthogonalCocycle (𝒜 : FiniteAtlas X) : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle :=
  ⟨fun _ _ => contDiffOn_const, fun _ _ _ _ _ => by simp [TransitionCocycle.trivial], fun _ _ _ => rfl,
    fun _ _ _ _ _ => by simp [TransitionCocycle.trivial]⟩

theorem trivial_isMetricConnection_zero (G : OrthonormalFrameMetric 𝒜) : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection G fun _ => 0 :=
  ⟨fun _ => ⟨contDiffOn_const, fun _ _ _ _ _ => by simp⟩,
    fun _ _ => ⟨contDiffOn_const, fun _ _ _ => by unfold TransitionCocycle.trivial; simp [Connection.pullback]⟩⟩

theorem isCompatible_endTrace_of_comm {τ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)}
    (h : ∀ a b, ∀ x ∈ 𝒜.overlap a b, τ a x ∘L B.adjointCocycle a b x = B.adjointCocycle a b x ∘L τ b (𝒜.transition a b x)) :
    𝒜.IsCompatible fun a x => endTrace (τ a x) := by
  intro a b x hx
  obtain ⟨h1, h2⟩ := adjointAction_inv_of_mem_unitary (gaugePart_mem_unitary (B.liftedTransition_mem_unitary a b x hx))
  exact endTrace_eq_of_conj h1 h2 (h a b x hx)

theorem mul_factorProjection_intertwines_adjointCocycle {π : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)}
    (h : ∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L B.adjointCocycle a b x = B.adjointCocycle a b x ∘L π b (𝒜.transition a b x))
    (f : Fin r) : ∀ a b, ∀ x ∈ 𝒜.overlap a b,
      π a x * factorProjection f * B.adjointCocycle a b x = B.adjointCocycle a b x * (π b (𝒜.transition a b x) * factorProjection f) := by
  intro a b x hx
  have hs := factorProjection_comm_adjointAction f (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)
  show π a x * factorProjection f * InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) =
    InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) * (π b (𝒜.transition a b x) * factorProjection f)
  rw [mul_assoc, hs, ← mul_assoc, ← mul_assoc]
  exact congrArg (· * factorProjection f) (h a b x hx)

theorem factorProjection_sub_mul_intertwines_adjointCocycle {π : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)}
    (h : ∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L B.adjointCocycle a b x = B.adjointCocycle a b x ∘L π b (𝒜.transition a b x))
    (f : Fin r) : ∀ a b, ∀ x ∈ 𝒜.overlap a b,
      (factorProjection f - π a x * factorProjection f) * B.adjointCocycle a b x = B.adjointCocycle a b x * (factorProjection f - π b (𝒜.transition a b x) * factorProjection f) := by
  intro a b x hx
  have hs := factorProjection_comm_adjointAction f (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)
  rw [sub_mul, mul_sub, mul_factorProjection_intertwines_adjointCocycle h f a b x hx]
  exact congrArg (· - _) hs

theorem false_of_parallel_rank_one_factor_projection [Fact LineSubbundleHasUnitSection] [Fact SphereStabilizerStructure] (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary)
    (hT : Nonempty (InversionChartPair X)) (hA : M.IsConnection A) (hκ : B.adjointCocycle.IsOrthogonalCocycle) (f : Fin r)
    (hlev : M.topologicalCharge (.inl f) A ≠ 0) (τ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s))
    (hcomp : ∀ a b, ∀ x ∈ 𝒜.overlap a b, τ a x ∘L B.adjointCocycle a b x = B.adjointCocycle a b x ∘L τ b (𝒜.transition a b x))
    (hpar : ∀ a, IsParallel (M.frame a) (𝒜.chartTarget a) (adjointConnection (A a)) (adjointConnection (A a)) (τ a))
    (hp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, τ a x * τ a x = τ a x ∧ (∀ ξ η, ⟪τ a x ξ, η⟫ = ⟪ξ, τ a x η⟫) ∧
      factorProjection f * τ a x = τ a x)
    (h1 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, endTrace (τ a x) = 1) {a0 : Fin 𝒜.numCharts} {x0 : RealFourSpace} (hx0 : x0 ∈ 𝒜.chartTarget a0) :
    False := by
  have hrk : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ v : InfinitesimalGaugeAlgebra r s, ‖v‖ = 1 ∧ ∀ w, τ a x w = ⟪v, w⟫ • v :=
    fun a x hx => exists_unit_apply_eq_inner_smul_of_endTrace_eq_one (hp a x hx).1 (hp a x hx).2.1 (h1 a x hx)
  have hLT : LineSubbundleHasUnitSection := @Fact.out LineSubbundleHasUnitSection _
  have hSt : SphereStabilizerStructure := @Fact.out SphereStabilizerStructure _
  obtain ⟨ξ, hsec, hξ⟩ := hLT B.adjointCocycle τ hT hκ (fun a => (hpar a).contDiffOn) hcomp hrk
  have hcov : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (ξ a) x = 0 := fun a =>
    covariantDeriv_eq_zero_of_unit_spans_parallel_line (𝒜.chart a).open_target (hpar a) (hsec.1 a) (fun x hx => (hξ a x hx).1)
      (fun x hx => (hξ a x hx).2)
  have hz := ((hSt M hP hT hA).2.1 ξ hsec hcov).1 f hlev a0 x0 hx0
  have hfix : ξ a0 x0 = τ a0 x0 (ξ a0 x0) := by
    rw [(hξ a0 x0 hx0).2, real_inner_self_eq_norm_sq, (hξ a0 x0 hx0).1]; simp
  have h0 : ξ a0 x0 = 0 := by
    have e1 : τ a0 x0 (ξ a0 x0) = factorProjection f (τ a0 x0 (ξ a0 x0)) :=
      (ContinuousLinearMap.ext_iff.1 (hp a0 x0 hx0).2.2 (ξ a0 x0)).symm
    rw [hfix, e1, ← hfix]
    exact factorProjection_eq_zero f _ hz
  have := (hξ a0 x0 hx0).1
  rw [h0, norm_zero] at this
  exact zero_ne_one this

end FactorProjectionParallel
open FactorProjectionParallel

theorem parallelProjectionTrivialOnNonzeroLevel_holds [Fact LineSubbundleHasUnitSection] [Fact ParallelSectionProperties] [Fact SphereStabilizerStructure] [Fact ClutchedBundleHasRoundMetric]
    [Fact HasAssociatedBundleCocycles] : ParallelProjectionTrivialOnNonzeroLevel := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M A hP hT hA π hcomp hpar hproj f hlev
  have hBA : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hRM : ClutchedBundleHasRoundMetric := @Fact.out ClutchedBundleHasRoundMetric _
  have hPS : ParallelSectionProperties := @Fact.out ParallelSectionProperties _
  have hκ : B.adjointCocycle.IsOrthogonalCocycle := (hBA B.adjointCocycle hP).adjointCocycle_isOrthogonalCocycle
  have hconn : ConnectedSpace X := (hRM P hT.some (fun _ => 1) hP
    ⟨contDiffOn_const, fun _ _ => one_mem _⟩).2.2.1
  set p : X := (hT.some.chart 0).symm 0
  set a0 := 𝒜.chartIndex p
  have hx0 : 𝒜.chart a0 p ∈ 𝒜.chartTarget a0 := (𝒜.chart a0).map_source (𝒜.exists_mem_chart_source p).choose_spec
  set x0 := 𝒜.chart a0 p
  set ρ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) := fun a x => π a x * factorProjection f with hρdef
  have hcs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x * factorProjection f = factorProjection f * π a x := fun a x hx =>
    (hproj a x hx).2.2 (FactorProjectionParallel.factorIndicator f)
  have hρalg := fun a x (hx : x ∈ 𝒜.chartTarget a) =>
    isProjection_mul_factorProjection f (hproj a x hx).1 (hcs a x hx) (hproj a x hx).2.1
  have hρalg' := fun a x (hx : x ∈ 𝒜.chartTarget a) =>
    isProjection_factorProjection_sub_mul f (hproj a x hx).1 (hcs a x hx) (hproj a x hx).2.1
  have hρpar : ∀ a, IsParallel (M.frame a) (𝒜.chartTarget a) (adjointConnection (A a)) (adjointConnection (A a)) (ρ a) := fun a =>
    isParallel_mul_factorProjection (𝒜.chart a).open_target (hpar a) f
  have hρpar' : ∀ a, IsParallel (M.frame a) (𝒜.chartTarget a) (adjointConnection (A a)) (adjointConnection (A a))
      (fun x => factorProjection f - ρ a x) := fun a =>
    isParallel_sub (𝒜.chart a).open_target (isParallel_factorProjection f) (hρpar a)
  obtain ⟨c, hc⟩ := (hPS M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (fun _ => 0) (trivial_isOrthogonalCocycle 𝒜) (trivial_isMetricConnection_zero M.frameGeometry)).1
    (fun a x => endTrace (ρ a x)) (isCompatible_endTrace_of_comm (mul_factorProjection_intertwines_adjointCocycle hcomp f))
    (fun a => traceCLM.contDiff.comp_contDiffOn (hρpar a).contDiffOn)
    (fun a x hx i => by
      rw [Frame.directionalDeriv_congr (endTrace_eventuallyEq_of_idempotent (𝒜.chart a).open_target (hρpar a).contDiffOn.continuousOn
        (fun y hy => (hρalg a y hy).1) hx) i, Frame.directionalDeriv_const])
  have hc' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, endTrace (factorProjection f - ρ a x) = 3 - c := fun a x hx => by
    rw [endTrace_sub, endTrace_factorProjection, hc a x hx]
  obtain ⟨n1, hn1⟩ : ∃ n : ℕ, endTrace (ρ a0 x0) = n := ⟨_, endTrace_eq_finrank_range_of_idempotent (hρalg a0 x0 hx0).1⟩
  obtain ⟨n2, hn2⟩ : ∃ n : ℕ, endTrace (factorProjection f - ρ a0 x0) = n := ⟨_, endTrace_eq_finrank_range_of_idempotent (hρalg' a0 x0 hx0).1⟩
  have hcn1 : c = n1 := by rw [← hc a0 x0 hx0, hn1]
  have hsum : n1 + n2 = 3 := by
    have : (n1 : ℝ) + n2 = 3 := by rw [← hn2, hc' a0 x0 hx0, hcn1]; ring
    exact_mod_cast this
  have hcases : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 ∨ n1 = 3 := by omega
  rcases hcases with h | h | h | h
  · left
    intro a x hx m
    have h0 : ρ a x = 0 := eq_zero_of_idempotent_of_endTrace_eq_zero (hρalg a x hx).1 (by rw [hc a x hx, hcn1, h]; simp)
    calc π a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) = ρ a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) := by
          rw [hρdef]; show _ = π a x (factorProjection f _); rw [factorProjection_basisVector_inl]
      _ = 0 := by rw [h0]; rfl
  · exact (false_of_parallel_rank_one_factor_projection M hP hT hA hκ f hlev ρ (mul_factorProjection_intertwines_adjointCocycle hcomp f) hρpar
      (fun a x hx => hρalg a x hx) (fun a x hx => by rw [hc a x hx, hcn1, h]; simp) hx0).elim
  · exact (false_of_parallel_rank_one_factor_projection M hP hT hA hκ f hlev (fun a x => factorProjection f - ρ a x) (factorProjection_sub_mul_intertwines_adjointCocycle hcomp f) hρpar'
      (fun a x hx => hρalg' a x hx) (fun a x hx => by rw [hc' a x hx, hcn1, h]; norm_num)
      hx0).elim
  · right
    intro a x hx m
    have h0 : factorProjection f - ρ a x = 0 :=
      eq_zero_of_idempotent_of_endTrace_eq_zero (hρalg' a x hx).1 (by rw [hc' a x hx, hcn1, h]; norm_num)
    have h3 : ρ a x = factorProjection f := (sub_eq_zero.1 h0).symm
    calc π a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) = ρ a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) := by
          rw [hρdef]; show _ = π a x (factorProjection f _); rw [factorProjection_basisVector_inl]
      _ = InfinitesimalGaugeAlgebra.basisVector (.inl (f, m)) := by rw [h3, factorProjection_basisVector_inl]

instance instFactParallelProjectionTrivialOnNonzeroLevel
    [Fact LineSubbundleHasUnitSection] [Fact ParallelSectionProperties] [Fact SphereStabilizerStructure] [Fact ClutchedBundleHasRoundMetric] [Fact HasAssociatedBundleCocycles] :
    Fact ParallelProjectionTrivialOnNonzeroLevel := ⟨parallelProjectionTrivialOnNonzeroLevel_holds⟩

end MonopoleEquations
