import MonopoleEquations.ConnectionsAndCurvature.TransitionFieldStrengthPullback
import MonopoleEquations.ConnectionsAndCurvature.FieldStrengthGaugeTransform
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionFieldEquations
variable {r s : ℕ}

theorem fieldStrength_congr_of_eventuallyEq {e : Frame} {A A₂ : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] A₂) :
    fieldStrength e A x = fieldStrength e A₂ x := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  show e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) -
      ∑ k, e.structureCoeff i j k x • A x k = e.directionalDeriv i (fun y => A₂ y j) x - e.directionalDeriv j (fun y => A₂ y i) x +
      InfinitesimalGaugeAlgebra.bracket (A₂ x i) (A₂ x j) - ∑ k, e.structureCoeff i j k x • A₂ x k
  have hj : (fun y => A y j) =ᶠ[𝓝 x] (fun y => A₂ y j) := h.mono fun y hy => by simp only [hy]
  have hi : (fun y => A y i) =ᶠ[𝓝 x] (fun y => A₂ y i) := h.mono fun y hy => by simp only [hy]
  rw [Frame.directionalDeriv_congr hj i, Frame.directionalDeriv_congr hi j, h.eq_of_nhds]

theorem contDiffOn_gaugePart {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (hT : IsTransition e U e' U' ψ k) : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart k) U :=
  (contDiff_snd.comp contDiff_snd).comp_contDiffOn hT.contDiffOn

theorem topologicalChargeDensity_eq_selfDual_sub_antiSelfDual (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) : topologicalChargeDensity f F =
    ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (selfDualComponents _ F a α) ^ 2 else 0) -
      ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (antiSelfDualComponents _ F a α) ^ 2 else 0) := by
  simp only [topologicalChargeDensity, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp

theorem fieldStrength_eq_cotangentTensorMap_of_isTransition [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} (hT : IsTransition e U e' U' ψ k) (hA' : ContDiffOn ℝ ∞ A' U')
    (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) {x : RealFourSpace} (hx : x ∈ U) :
    fieldStrength e A x = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x))) (fieldStrength e' A' (ψ x)) := by
  have hI := hT.isLocalIsometry
  have hO := (Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI
  have hB : ContDiffOn ℝ ∞ (pullbackPotential A' ψ (SpinGaugeMonoid.frameChange k)) U :=
    contDiffOn_cotangentTensorMap hO contDiffOn_const |>.clm_apply (hA'.comp hI.contDiffOn hI.mapsTo)
  have hev : A =ᶠ[𝓝 x] transitionPotential e ψ k A' :=
    Filter.eventually_of_mem (hI.source_smoothOn.isOpen.mem_nhds hx) hA
  have hgu : ∀ y ∈ U, SpinGaugeMonoid.gaugePart k y ∈ unitary (GaugeAmbientAlgebra r s) := fun y hy => (norm_components_of_mem_unitary (hT.mem_unitary y hy)).2.2
  rw [fieldStrength_congr_of_eventuallyEq hev]
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  rw [transitionPotential, fieldStrength_gaugeTransform hI.source_smoothOn (contDiffOn_gaugePart hT) hgu hB hx i j, fieldStrength_pullbackPotential hI hO hA' hx]
  simp [cotangentTensorMap_apply, map_sum, map_smul]

end TransitionFieldEquations
end MonopoleEquations
