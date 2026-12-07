import MonopoleEquations.APrioriEstimates.SignCentralElements
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations.NearOrbitStabilizer
open MonopoleEquations

theorem exists_eq_const_of_directionalDeriv_eq_zero {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X] [Fact ParallelSectionProperties] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (f : 𝒜.LocalFamily ℝ) (h1 : 𝒜.IsCompatible f) (h2 : 𝒜.IsSmooth f)
    (h3 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (G.frame a).directionalDeriv i (f a) x = 0) : ∃ C, ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = C := by
  have hCA := (@Fact.out HasSmoothSectionCalculus _) G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hCn := (@Fact.out HasMetricConnectionCalculus _) G
  exact ((@Fact.out ParallelSectionProperties _) G (TransitionCocycle.trivial 𝒜 ℝ) 0 hCA.trivial_isOrthogonalCocycle (hCn.2.1 (W := ℝ))).1
    f h1 h2 h3

end MonopoleEquations.NearOrbitStabilizer

namespace MonopoleEquations
open NearOrbitStabilizer

theorem irreducibleNearSeed_holds [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FirstRepBasePointOrbitMapBijective] [Fact BifundamentalDoubletFirstRepKernel] [Fact UnitaryCentreAndAdjointKernel] [Fact LeftRightMulIsDoubleCover]
    [Fact ParallelSectionProperties] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] : IrreducibleNearSeed := by
  intro δ₀ n ht X _ _ _ _ _ _ _ 𝒜 B S Ω hS hX c hc hex
  obtain ⟨a0, x0, hx0, hd0⟩ := hex
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hAtl : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  refine ⟨fun ξ hξ hinf => ?_, fun g hg hA hΦ => ?_⟩
  · have hcomp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (S.metric.frame a) (adjointConnection (c.potential a)) (ξ a) x = 0 ∧
        bifundamentalDoubletFirstRep.infinitesimalAction (ξ a x) (c.matterField a x) = 0 := by
      intro a x hx
      have h := hinf a x hx
      have h1 := congrArg (fun w => (WithLp.ofLp w).1) h
      have h2 := congrArg (fun w => (WithLp.ofLp w).2) h
      simp [QuaternionicRepresentation.infinitesimalGaugeAction] at h1 h2
      exact ⟨h1, h2⟩
    have h0 : ξ a0 x0 = 0 := eq_zero_of_infinitesimalAction_eq_zero_of_dist_lt ht hd0 (hcomp a0 x0 hx0.1).2
    have hval : B.adjointCocycle.IsOrthogonalCocycle := (show B.HasOrthogonalAssociatedCocycles B.adjointCocycle from (@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hV).adjointCocycle_isOrthogonalCocycle
    have hconn : B.adjointCocycle.IsMetricConnection S.metric.frameGeometry (fun a => adjointConnection (c.potential a)) :=
      (show S.metric.HasSmoothGaugeOperations firstRepCouplings from (@Fact.out HasSmoothOperations _) S.metric firstRepCouplings hV).adjointConnection_isMetricConnection hc.isConnection
    obtain ⟨⟨C, hC⟩, -⟩ := ((@Fact.out ParallelSectionProperties _) S.metric.frameGeometry B.adjointCocycle (fun a => adjointConnection (c.potential a)) hval hconn).2
      ξ hξ.1 (fun a x hx => (hcomp a x hx).1)
    have hC0 : C = 0 := by rw [← hC a0 x0 hx0.1, h0, norm_zero]
    funext a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · have := hC a x hx
      rw [hC0] at this
      exact norm_eq_zero.1 this
    · exact hξ.2 a x hx
  · obtain ⟨e₁, e₂, h₁, h₂, hz⟩ := NearOrbitStabilizer.exists_sign_eq_of_act_eq_self ht hd0 (hg.mem_unitary a0 x0 hx0.1) (hΦ a0 hx0.1).symm
    have hre : ∀ L : GaugeAmbientAlgebra 2 2 →L[ℝ] ℝ, (∀ k ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ h, L (star k * h * k) = L h) →
        (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (S.metric.frame a).directionalDeriv i (fun y => L (g a y)) x = 0) →
        ∀ a, ∀ x ∈ 𝒜.chartTarget a, L (g a x) = L (g a0 x0) := by
      intro L hL hd
      have hfun : 𝒜.IsCompatible (fun a x => L (g a x)) := by
        intro a b x hx
        have hK : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra 2 2) := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
        have e := hg.mul_gaugePart_eq a b x hx
        have e2 : g b (𝒜.transition a b x) = star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) * g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x := by
          rw [mul_assoc, e, ← mul_assoc, Unitary.star_mul_self_of_mem hK, one_mul]
        show L (g a x) = L (g b (𝒜.transition a b x))
        rw [e2, hL _ hK]
      have hsm : 𝒜.IsSmooth (fun a x => L (g a x)) := fun a => L.contDiff.comp_contDiffOn (hg.smooth a)
      obtain ⟨C, hC⟩ := exists_eq_const_of_directionalDeriv_eq_zero S.metric.frameGeometry (fun a x => L (g a x)) hfun hsm hd
      intro a x hx
      rw [hC a x hx, hC a0 x0 hx0.1]
    have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i,
        (∀ j, (S.metric.frame a).directionalDeriv i (fun y => quaternionRe j (g a y)) x = 0) ∧
          ∀ b, (S.metric.frame a).directionalDeriv i (fun y => circleRe b (g a y)) x = 0 :=
      fun a x hx i => directionalDeriv_re_eq_zero_of_gaugeTransform_eq (hAtl.isOpen_chartTarget a) (hg.smooth a) (hg.mem_unitary a) hx (hA a hx).symm i
    have hsg : ∀ j, IsSign (![e₁, e₂] j) := fun j => by fin_cases j <;> simpa
    intro a x hx
    have hu := (mem_unitary_iff _).1 (hg.mem_unitary a x hx)
    have hgx : g a x = centralElement ![e₁, e₂] ![(e₁ : ℂ), e₁] := by
      refine Prod.ext (funext fun j => ?_) (funext fun b => ?_)
      · have h := hre (quaternionRe j) (fun k hk h => (re_star_mul_mul_eq_of_mem_unitary hk h).1 j) (fun a x hx i => (hd a x hx i).1 j) a x hx
        rw [hz] at h
        simp only [quaternionRe_apply, centralElement] at h
        rw [Quaternion.re_coe] at h
        simpa [centralElement] using quaternion_eq_of_norm_eq_one_of_re_eq (hu.1 j) (hsg j) h
      · have h := hre (circleRe b) (fun k hk h => (re_star_mul_mul_eq_of_mem_unitary hk h).2 b) (fun a x hx i => (hd a x hx i).2 b) a x hx
        rw [hz] at h
        have hb : ((![(e₁ : ℂ), e₁] : Fin 2 → ℂ) b) = (e₁ : ℂ) := by fin_cases b <;> rfl
        simp only [circleRe_apply, centralElement, hb, Complex.ofReal_re] at h
        simpa [centralElement, hb] using complex_eq_of_norm_eq_one_of_re_eq (hu.2 b) h₁ h
    rw [hgx]
    exact isIneffectiveCentral_centralElement_of_isSign h₁ h₂

instance instFactIrreducibleNearSeed
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FirstRepBasePointOrbitMapBijective] [Fact BifundamentalDoubletFirstRepKernel] [Fact UnitaryCentreAndAdjointKernel] [Fact LeftRightMulIsDoubleCover]
    [Fact ParallelSectionProperties] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] :
    Fact IrreducibleNearSeed := ⟨irreducibleNearSeed_holds⟩

end MonopoleEquations
