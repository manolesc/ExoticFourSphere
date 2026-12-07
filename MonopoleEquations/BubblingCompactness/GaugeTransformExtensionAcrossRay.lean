import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.PuncturedBallJetExtension
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeJetBoundOffRay

open PuncturedBallJetExtension

theorem exists_bound_iteratedFDeriv_off_negRay [Fact GaugeTransformBoundIff] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {r s : ℕ} {e : Frame} {U : Set RealFourSpace}
    {q : RealFourSpace} {A A' : GaugePotential r s} {t : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hA' : ContDiffOn ℝ ∞ A' U) (ht : IsSmoothUnitaryOn t (U \ negRay q))
    (heq : EqOn A' (gaugeTransform e t A) (U \ negRay q)) :
    ∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C, ∀ y ∈ ball x ρ \ negRay q, ‖iteratedFDeriv ℝ k t y‖ ≤ C := by
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 he.isOpen x hx
  refine ⟨ε / 2, by positivity, fun k => ?_⟩
  have hVo : IsOpen (ball x (ε / 2) \ negRay q) :=
    isOpen_ball.sdiff (ExtensionAcrossLine.isClosed_negRay q)
  have hcl : closedBall x (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub
  have hVcl : ball x (ε / 2) \ negRay q ⊆ closedBall x (ε / 2) := fun y hy =>
    ball_subset_closedBall hy.1
  have hVU : ball x (ε / 2) \ negRay q ⊆ U \ negRay q := fun y hy => ⟨hcl (hVcl hy), hy.2⟩
  have hFr : UniformlyBoundedFrames ⊤ (fun _ : Unit => ball x (ε / 2) \ negRay q) (fun _ => e) :=
    uniformlyBoundedFrames_const_of_subset_isCompact he.isOpen he (isCompact_closedBall _ _) hcl hVo hVcl
  have hUB : ∀ B : GaugePotential r s, ContDiffOn ℝ ∞ B U →
      UniformContDiffBound ⊤ (fun _ : Unit => ball x (ε / 2) \ negRay q) k (fun _ => B) := fun B hB =>
    ((Fact.out : UniformContDiffBoundComp) Unit RealFourSpace ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ⊤ (fun _ => ball x (ε / 2) \ negRay q) k
      (fun _ _ => (0 : ℝ))).2.2 U (closedBall x (ε / 2)) B he.isOpen (isCompact_closedBall _ _)
      hcl hB (eventually_top.2 fun _ => ⟨hVo, hVcl⟩)
  have hUg : UniformContDiffBound ⊤ (fun _ : Unit => ball x (ε / 2) \ negRay q) k (fun _ => gaugeTransform e t A) :=
    ((Fact.out : UniformContDiffBoundClosure) Unit RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ⊤
      (fun _ => ball x (ε / 2) \ negRay q)).1 k _ _ (hUB A' hA')
      (eventually_top.2 fun _ y hy => (heq (hVU hy)).symm)
  obtain ⟨C, hC⟩ := ((Fact.out : GaugeTransformBoundIff) r s Unit ⊤ (fun _ => ball x (ε / 2) \ negRay q)
    (fun _ => e) (fun _ => A) (fun _ => t) k hFr
    (eventually_top.2 fun _ => ⟨ht.contDiffOn.mono hVU, fun y hy => ht.mem_unitary y (hVU hy)⟩)
    (hUB A hA)).1 hUg
  exact ⟨C, fun y hy => (eventually_top.1 hC ()).2.2 k (Nat.le_succ k) y hy⟩

end GaugeJetBoundOffRay

open PuncturedBallJetExtension GaugeJetBoundOffRay in
theorem gaugeTransformExtendsAcrossRay [Fact SmoothExtensionAcrossRay] [Fact GaugeTransformBoundIff] [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure]
    [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] : GaugeTransformExtendsAcrossRay := by
  intro r s e U q A A' t he hA hA' ht heq
  have hUo := he.isOpen
  have hOo : IsOpen (U \ negRay q) := hUo.sdiff (ExtensionAcrossLine.isClosed_negRay q)
  obtain ⟨g, hgs, hge⟩ := (Fact.out : SmoothExtensionAcrossRay) (GaugeAmbientAlgebra r s) U q t hUo ht.contDiffOn
    (exists_bound_iteratedFDeriv_off_negRay he hA hA' ht heq)
  have hgU : IsSmoothUnitaryOn g U := ⟨hgs, forall_mem_of_forall_mem_diff_negRay q hUo ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1.isClosed
    hgs.continuousOn fun x hx => by rw [hge hx]; exact ht.mem_unitary x hx⟩
  refine ⟨g, hgU, hge, ?_⟩
  refine eqOn_of_eqOn_diff_negRay q hUo hA'.continuousOn
    ((Fact.out : CurvatureGaugeCovariant) r s e U A g he hA hgU).1.continuousOn fun y hy => ?_
  rw [heq hy]
  exact gaugeTransform_apply_congr e A (Filter.eventually_of_mem (hOo.mem_nhds hy) fun z hz => (hge hz).symm)

instance instFactGaugeTransformExtendsAcrossRay
    [Fact SmoothExtensionAcrossRay] [Fact GaugeTransformBoundIff] [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure] [Fact CurvatureGaugeCovariant]
    [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact GaugeTransformExtendsAcrossRay := ⟨gaugeTransformExtendsAcrossRay⟩

end MonopoleEquations
