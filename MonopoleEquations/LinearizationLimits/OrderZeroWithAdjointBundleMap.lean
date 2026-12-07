import MonopoleEquations.LinearizationLimits.OrderZeroWithAdjoint
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrderZeroSectionOperators

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem exists_isOrderZeroWithAdjoint_of_bundleMap (hD : BundleMapOrderZeroWithAdjoint) {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (G : OrthonormalFrameMetric 𝒜) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    (L : 𝒜.LocalFamily (W →L[ℝ] W')) (hL : 𝒜.IsSmooth L) (hS : ∀ u, κ.IsSmoothSection u → κ'.IsSmoothSection fun a x => L a x (u a x)) :
    ∃ (K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections),
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = L a x (u.1 a x)) ∧ IsOrderZeroWithAdjoint G K Ks := by
  obtain ⟨K, Ks, h1, -, h3⟩ := hD X 𝒜 G W W' κ κ' hκ hκ' L hL hS
  exact ⟨K, Ks, h1, h3⟩

set_option maxHeartbeats 1600000 in
theorem exists_isOrderZeroWithAdjoint_inverse_comp (hD : BundleMapOrderZeroWithAdjoint) (hO : OrderZeroOperatorCalculus) (hDG : DeformationOperatorGlobalProperties) (hDA : DeformationOperatorLocalCalculus) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    (m : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (hA : M.IsConnection A)
    {Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections} {Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} {T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections}
    (hops : M.RealizesOperatorsAndResolvent m A Dp Dm T) (hT : IsOrderZeroWithAdjointSameScale M.frameGeometry T T) (hTD : IsOrderZeroWithAdjoint M.frameGeometry (T ∘ₗ Dm) (Dp ∘ₗ T))
    (hsm : HasCoordinateL2Scale M.frameGeometry B.negativeFieldCocycle) (hXV : B.configCocycle.IsOrthogonalCocycle)
    (v : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hv : v ∈ B.positiveFieldCocycle.smoothSections)
    (Kin : B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) (Kins : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (hKin : IsOrderZeroWithAdjoint M.frameGeometry Kin Kins)
    (f : 𝒜.LocalFamily (ConfigurationFibre r s V) → 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (hf : ∀ u : B.configCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, f u.1 a x =
      (Kin u).1 a x - P.compositeOperatorDirectionalDeriv (M.frame a) (A a) (fun y => (u.1 a y).fst) (v a) x) :
    ∃ (K : B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) (Ks : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections),
      (∀ u, (K u).1 = M.shiftedCompositeOperatorInverse m A (f u.1)) ∧ IsOrderZeroWithAdjoint M.frameGeometry K Ks := by
  obtain ⟨hWpV, hWnegV, -, hcpm, -, -, hXI, -, hAc⟩ := hDG r s V X P 𝒜 B M hP
  obtain ⟨-, -, -, -, ⟨-, -, Cpc, Cmc, -, hC⟩, -⟩ := hDA r s V P (fun _ => 0) hP
  have hvS : B.positiveFieldCocycle.IsSmoothSection v := hv.1
  have hχ : B.negativeFieldCocycle.IsSmoothSection (M.localDeformationOperator A v) := (hAc A hA).2.2.1 v hvS
  obtain ⟨Cp, Cps, hCp, hCpO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hXV hWnegV
    (fun a x => (Cpc.flip (v a x)).comp (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V))
    (fun a => ((Cpc.flip.contDiff.comp_contDiffOn (hvS.1 a)).clm_comp contDiffOn_const))
    (fun u hu => by
      have e : (fun a x => (Cpc.flip (v a x)).comp (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (u a x)) =
          fun a x => P.deformationOperatorPerturbation ((fun a x => (u a x).fst) a x) (v a x) := by
        funext a x; simp [(hC _).1]; rfl
      rw [e]; exact (hcpm (fun a x => (u a x).fst) ((hXI u).1 hu).1).1 v hvS)
  obtain ⟨Cm, Cms, hCm, hCmO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hXV hWpV
    (fun a x => (Cmc.flip (M.localDeformationOperator A v a x)).comp (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V))
    (fun a => ((Cmc.flip.contDiff.comp_contDiffOn (hχ.1 a)).clm_comp contDiffOn_const))
    (fun u hu => by
      have e : (fun a x => (Cmc.flip (M.localDeformationOperator A v a x)).comp (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (u a x)) =
          fun a x => P.adjointOperatorPerturbation ((fun a x => (u a x).fst) a x) (M.localDeformationOperator A v a x) := by
        funext a x; simp [(hC _).2]; rfl
      have h1 := (hcpm (fun a x => (u a x).fst) ((hXI u).1 hu).1).2
      have h2 := h1 (M.localDeformationOperator A v) hχ
      rw [e]; exact h2)
  refine ⟨T ∘ₗ (Kin - Cm) - (T ∘ₗ Dm) ∘ₗ Cp, (Kins - Cms) ∘ₗ T - Cps ∘ₗ (Dp ∘ₗ T), fun u => ?_,
    ((hKin.sub hO hCmO).comp_sameScale hO hT).sub hO (hCpO.comp hO hsm hTD)⟩
  have e : (T ∘ₗ (Kin - Cm) - (T ∘ₗ Dm) ∘ₗ Cp) u = T (Kin u - Cm u - Dm (Cp u)) := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [e]
  refine (hops.resolvent_eq _ _ fun a x hx => ?_).symm
  have hCpu : (Cp u).1 a = fun y => P.deformationOperatorPerturbation ((u.1 a y).fst) (v a y) := by
    funext y
    by_cases hy : y ∈ 𝒜.chartTarget a
    · rw [hCp u a y hy]; simp [(hC _).1]; rfl
    · rw [(Cp u).2.2 a y hy, u.2.2 a y hy, orthogonalSum_fst_zero, ← (hC _).1, map_zero]; rfl
  have hdm := hops.adjoint_eqOn (Cp u) a hx
  simp only [Submodule.coe_sub, Pi.sub_apply]
  rw [hf u a x hx, hdm, hCm u a x hx]
  simp only [CompatibleMetric.localDeformationAdjoint, hCpu, QuaternionicRepresentation.compositeOperatorDirectionalDeriv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, (hC _).2, CompatibleMetric.localDeformationOperator]
  rw [sub_sub, add_comm]; rfl

end
end OrderZeroSectionOperators
end MonopoleEquations
