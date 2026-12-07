import MonopoleEquations.ConnectionsAndCurvature.MergeAlongFactors
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestriction

variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P' 𝒜}

theorem isSolution_iff_restrict (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (M : CompatibleMetric B) (M' : CompatibleMetric B')
    (hres : IsRestriction σ B B') (he : M'.frame = M.frame) (t : GaugeFactor r s → ℝ) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c) (hfix : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ι (ρ (c.matterField a x)) = c.matterField a x) :
    (M.IsSolution t η c ↔
      M'.IsSolution (t ∘ GaugeFactor.inclusion σ) (fun a x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (η a x)) (c.restrict σ ρ) ∧
        ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m b, b ∉ Set.range σ →
          selfDualFieldStrength (M.frame a) (c.potential a) x m (.inr b) = η a x m (.inr b)) := by
  have hAd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, DifferentiableAt ℝ (c.potential a) x := fun a x hx =>
    ((hc.isConnection.smooth a).contDiffAt ((isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
  have hΦd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, DifferentiableAt ℝ (fun y => ρ (c.matterField a y)) x := fun a x hx =>
    ((ρ.contDiff.comp_contDiffOn (hc.isSmoothSection.1 a)).contDiffAt ((isOpen_chartTarget a).mem_nhds hx)).differentiableAt
      (by simp)
  have hD : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) x =
      ι (P'.chiralOperator (M'.frame a) (GaugePotential.restrict σ (c.potential a)) (fun y => ρ (c.matterField a y)) x) := fun a x hx => by
    rw [he]; exact chiralOperator_eq_inclusion hP hP' h _ _ (isOpen_chartTarget a) hx (hΦd a x hx) (hfix a)
  have hF : ∀ a, ∀ x ∈ 𝒜.chartTarget a, selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (P.curvatureResidual t (M.frame a) (c.potential a) (c.matterField a) x) =
      P'.curvatureResidual (t ∘ GaugeFactor.inclusion σ) (M'.frame a) (GaugePotential.restrict σ (c.potential a)) (fun y => ρ (c.matterField a y)) x :=
    fun a x hx => by rw [he]; exact restrict_curvatureResidual hP hP' h t _ (hAd a x hx) (hfix a x hx)
  have hout : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m b, b ∉ Set.range σ →
      P.curvatureResidual t (M.frame a) (c.potential a) (c.matterField a) x m (.inr b) = selfDualFieldStrength (M.frame a) (c.potential a) x m (.inr b) := by
    intro a x hx m b hb
    unfold QuaternionicRepresentation.curvatureResidual
    rw [← hfix a x hx, PiLp.sub_apply, PiLp.sub_apply, scaledMomentMap_inclusion_of_not_mem_range hP hP' h t _ m hb, sub_zero]
  have hcomp : ∀ (Z : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (m : Fin 3) (α' : GaugeAlgebraBasisIndex r s'),
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) Z m α' = Z m (Sum.map id σ α') := fun Z m α' => by
    rw [selfDualTensorMap_one_apply, infinitesimalGaugeAlgebra_restrict_apply]
  constructor
  · intro hS
    refine ⟨⟨isSmoothConfiguration_restrict hP hP' h M M' hres he hc, fun a => ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_⟩⟩,
      fun a x hx m b hb => ?_⟩
    · exact (isSmoothConfiguration_restrict hP hP' h M M' hres he hc).isConnection.smooth a
    · exact (isSmoothConfiguration_restrict hP hP' h M M' hres he hc).isSmoothSection.1 a
    · show P'.curvatureResidual (t ∘ GaugeFactor.inclusion σ) (M'.frame a) (GaugePotential.restrict σ (c.potential a)) (fun y => ρ (c.matterField a y)) x = _
      rw [← hF a x hx, (hS.isSolutionOn a).curvatureResidual_eq x hx]
    · show P'.chiralOperator (M'.frame a) (GaugePotential.restrict σ (c.potential a)) (fun y => ρ (c.matterField a y)) x = 0
      apply inclusion_injective h
      rw [map_zero, ← hD a x hx, (hS.isSolutionOn a).chiralOperator_eq_zero x hx]
    · rw [← hout a x hx m b hb, (hS.isSolutionOn a).curvatureResidual_eq x hx]
  · rintro ⟨hS, hex⟩
    refine ⟨hc, fun a => ⟨hc.isConnection.smooth a, hc.isSmoothSection.1 a, fun x hx => ?_, fun x hx => ?_⟩⟩
    · have h2 := (hS.isSolutionOn a).curvatureResidual_eq x hx
      change P'.curvatureResidual (t ∘ GaugeFactor.inclusion σ) (M'.frame a) (GaugePotential.restrict σ (c.potential a)) (fun y => ρ (c.matterField a y)) x =
        selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (η a x) at h2
      refine PiLp.ext fun m => ?_
      ext α
      rcases exists_sumMap_eq_or_inr_not_mem_range (σ := σ) α with ⟨α', rfl⟩ | ⟨b, rfl, hb⟩
      · rw [← hcomp, ← hcomp, hF a x hx, h2]
      · rw [hout a x hx m b hb, hex a x hx m b hb]
    · have h2 := (hS.isSolutionOn a).chiralOperator_eq_zero x hx
      change P'.chiralOperator (M'.frame a) (GaugePotential.restrict σ (c.potential a)) (fun y => ρ (c.matterField a y)) x = 0 at h2
      rw [hD a x hx, h2, map_zero]

end FactorRestriction
end MonopoleEquations
