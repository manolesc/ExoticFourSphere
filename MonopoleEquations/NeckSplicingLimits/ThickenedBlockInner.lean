import MonopoleEquations.NeckSplicingLimits.ThickenedAdjointPairing
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedAdjointPairing
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

lemma deformationOperatorGlobalProperties_of_fact [h : Fact DeformationOperatorGlobalProperties] : DeformationOperatorGlobalProperties := h.out
lemma wordValuesAreSections_of_fact [h : Fact WordValuesAreSections] : WordValuesAreSections := h.out
lemma hasAssociatedBundleCocycles_of_fact [h : Fact HasAssociatedBundleCocycles] : HasAssociatedBundleCocycles := h.out

lemma inner_orthogonalSumMk_left {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (p : W) (q : W') (w : OrthogonalSum W W') : ⟪orthogonalSumMk p q, w⟫ = ⟪p, w.fst⟫ + ⟪q, w.snd⟫ := rfl

lemma integral_sum_const_mul [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {N : ℕ} (γ : Fin N → ℝ) (g : Fin N → 𝒜.LocalFamily ℝ)
    (hg : ∀ i, 𝒜.IsContinuous (g i)) : G.integral (fun a x => ∑ i, γ i * g i a x) = ∑ i, γ i * G.integral (g i) := by
  rw [(integralPropertiesHold G).integral_finset_sum (f := fun i a x => γ i * g i a x) Finset.univ fun i _ => isContinuous_const_mul _ (hg i)]
  exact Finset.sum_congr rfl fun i _ => (integralPropertiesHold G).integral_const_mul (γ i) (g i)

theorem blockInner_self_eq_l2NormSq_add_sq [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hv : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (d : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (hd : d.1 ∈ B.negativeFieldCocycle.smoothSections) (hD : 𝒜.EqOnTargets d.1 (M.localDeformationOperator c.potential u))
    (h1 : ∀ i, d.2.1 i = -p.spinorWordProjection M c u i) (h2 : ∀ i, d.2.2 i = -p.formWordProjection M c u i) :
    M.spinorBlockInner d d + M.formBlockInner d d = M.l2NormSq (M.localDeformationOperator c.potential u) + ∑ i, (p.spinorWordProjection M c u i ^ 2 + p.formWordProjection M c u i ^ 2) := by
  have hG := integralPropertiesHold M.frameGeometry
  have hDG := deformationOperatorGlobalProperties_of_fact r s V X P 𝒜 B M hv
  have hM : B.negativeActionCocycle.IsOrthogonalCocycle := (hasAssociatedBundleCocycles_of_fact (B := B) B.negativeActionCocycle hv).negativeActionCocycle_isOrthogonalCocycle
  have hTg : B.cotangentAdjointCocycle.IsOrthogonalCocycle := hDG.2.2.1
  have hd1 : B.negativeFieldCocycle.IsSmoothSection d.1 := hd.1
  have hf : B.negativeActionCocycle.IsSmoothSection fun a x => (d.1 a x).fst := isSmoothSection_fst_of_orthogonalSum M.frameGeometry hd1
  have hs : B.cotangentAdjointCocycle.IsSmoothSection fun a x => (d.1 a x).snd := isSmoothSection_snd M.frameGeometry hd1
  have e1 : M.l2Inner (fun a x => (d.1 a x).fst) (fun a x => (d.1 a x).fst) +
      M.l2Inner (fun a x => (d.1 a x).snd) (fun a x => (d.1 a x).snd) = M.l2NormSq (M.localDeformationOperator c.potential u) := by
    unfold CompatibleMetric.l2Inner CompatibleMetric.l2NormSq
    rw [← hG.integral_add (isContinuous_inner_of_isSmoothSection M.frameGeometry hM hf hf) (isContinuous_inner_of_isSmoothSection M.frameGeometry hTg hs hs)]
    apply hG.integral_congr
    intro a x hx
    dsimp only
    rw [← hD a hx, ← real_inner_self_eq_norm_sq]; rfl
  have e2 : ∀ (γ : StandardInnerSpace p.numWords) (q : Fin p.numWords → ℝ), (∀ i, γ i = -q i) → ⟪γ, γ⟫ = ∑ i, q i ^ 2 := by
    intro γ q h
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]; simp [sq]
  unfold CompatibleMetric.spinorBlockInner CompatibleMetric.formBlockInner
  rw [e2 _ _ h1, e2 _ _ h2, Finset.sum_add_distrib, ← e1]; ring

end ThickenedAdjointPairing
end MonopoleEquations
