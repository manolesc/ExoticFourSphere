import MonopoleEquations.ThickenedFiniteIndexSystems.ReferenceOperatorConjugation
import MonopoleEquations.ThickenedFiniteIndexSystems.ReferenceOperatorDerivative
import MonopoleEquations.ThickenedFiniteIndexSystems.ReferenceOperatorRelativeSign
open scoped Topology ContDiff
open Set
noncomputable section
namespace MonopoleEquations
open CompactPerturbationInvertibility

theorem thickenedReferenceOperatorProperties_of_signIsLocallyConstantHom [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] [Fact ThickeningIsAdmissible]
    [Fact OrthonormalFrameProperties] [Fact OrbitDirectionsEquivariant] : ThickenedReferenceOperatorProperties := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR t x φ hmem hfr
  have hΩ : (t, x) ∈ 𝒢.domain := hΘ.domain_subset hmem
  have hFE := (Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hEV := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hOT := (Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 h𝒢
  have hfx := hFE.2.1 t x φ hmem hfr
  have hQ := hfx.2.2.1
  obtain ⟨hRi, hC⟩ := hR.isInvertible_and_isFiniteRankLimit_sub t x hΩ
  have hO : 𝒢.domain ∈ 𝓝 (t, x) := h𝒢.isOpen_domain.mem_nhds hΩ
  have hOO : Θ.domain ∈ 𝓝 (t, x) := hΘ.isOpen_domain.mem_nhds hmem
  have hslice : DifferentiableAt ℝ (fun y : X => (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  have hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x :=
    ((h𝒢.contDiffOn_equation.contDiffAt hO).differentiableAt (by simp)).comp x hslice
  have hev : DifferentiableAt ℝ (fun y => Θ.perturbation t y) x :=
    ((hΘ.contDiffOn_perturbation.contDiffAt hOO).differentiableAt (by simp)).comp x hslice
  have hPd : DifferentiableAt ℝ (fun y => Θ.kernelOperator t y) x :=
    ((hΘ.contDiffOn_kernelOperator.contDiffAt hOO).differentiableAt (by simp)).comp x hslice
  refine ⟨isInvertible_referenceOperator Θ hRi hQ, fun ξ => ?_, fun k hk => ?_, fun g => ?_,
    continuousWithinAt_referenceOperator Θ 𝒢 R hR.continuousOn hΘ.domain_subset hΘ.contDiffOn_kernelOperator.continuousOn hFE.2.2.1.continuous t x φ hmem,
    fun hTi A hA => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hΘ.isFiniteRankLimit_perturbation_and_fderiv t x ξ hmem
    exact isFiniteRankLimit_deformationOperator_sub_referenceOperator Θ 𝒢 (R t) t x φ ξ hF hev hPd hC h1 h2 h3
  · obtain ⟨hfk, hco⟩ := hfx.2.2.2.2.1 k hk
    exact relativeSign_referenceOperator_comp_unitary Θ (R t) t x φ hk hco (isInvertible_referenceOperator Θ hRi (hFE.2.1 t x (φ ∘L k) hmem hfk).2.2.1)
  · obtain ⟨hfg, hcog⟩ := hfx.2.2.2.1 g
    have hmem' := hΘ.action_mem_domain t x g hmem
    have hQg := (hFE.2.1 t (𝒢.action t g x) _ hmem' hfg).2.2.1
    have hCg := (hR.isInvertible_and_isFiniteRankLimit_sub t (𝒢.action t g x) (hΘ.domain_subset hmem')).2
    have hT := ((hOT.2.2.2.2 t x hΩ).2 g).2
    refine relativeSign_referenceOperator_action_eq_one Θ 𝒢 (R t) t x φ g hRi hC hCg hT (hR.relativeSign_conjugate_eq_one t x g hΩ) hQg ?_ ?_
    · intro η
      have e := hΘ.kernelOperator_equivariant t x g ((Θ.extensionAction g).symm η) hmem
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      exact e.symm
    · intro η
      have e := congrArg (fun f : Λ →L[ℝ] RealCoordinateSpace r => f ((Θ.extensionAction g).symm η)) hcog
      simpa using e.symm
  · exact relativeSign_referenceOperator_eq_mul_ite_det_pos Θ 𝒢 (R t) t x φ hRi hC hTi (hEV.2.2.2 t x hmem).2 hQ (hΘ.isFiniteRankLimit_perturbation_and_fderiv t x 0 hmem).1 A hA

instance instFactThickenedReferenceOperatorProperties
    [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] [Fact ThickeningIsAdmissible]
    [Fact OrthonormalFrameProperties] [Fact OrbitDirectionsEquivariant] : Fact ThickenedReferenceOperatorProperties := ⟨thickenedReferenceOperatorProperties_of_signIsLocallyConstantHom⟩

end MonopoleEquations
