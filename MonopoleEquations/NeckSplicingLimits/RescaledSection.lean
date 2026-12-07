import MonopoleEquations.NeckSplicingLimits.RescaledVolumeComparison
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaledLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem rescalingMap_eq (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) :
    rescalingMap e z lam pq = fun y => z + lam • frameLeftRightMulConj e z pq y := rfl

theorem contDiff_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : ContDiff ℝ ∞ (rescalingMap e z lam pq) := by
  rw [rescalingMap_eq]; exact contDiff_const.add ((frameLeftRightMulConj e z pq).contDiff.const_smul lam)

theorem isSmoothOn_flat (U : Set RealFourSpace) (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

def rescaledSection (P : QuaternionicRepresentation r s V) (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s) (χ : RealFourSpace → V) :
    RealFourSpace → V := fun y => lam ^ 2 • P.groupAction (g y) (P.quaternionMul pq.2 (χ (rescalingMap e z lam pq y)))

theorem rescaledSection_eq (P : QuaternionicRepresentation r s V) (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s)
    (χ : RealFourSpace → V) : rescaledSection P e z lam pq g χ =
      fun x => P.groupAction (g x) (P.quaternionMul pq.2 ((lam ^ 2 • χ) (rescalingMap e z lam pq x))) := by
  funext x; simp only [rescaledSection, Pi.smul_apply, map_smul]

theorem chiralOperatorAdjoint_rescaledSection_eq_smul [Fact RescalingNaturality] {P : QuaternionicRepresentation r s V} [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) {e : Frame}
    {U O : Set RealFourSpace} {A : GaugePotential r s} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s} {χ h : RealFourSpace → V}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hχ : ContDiffOn ℝ ∞ χ U)
    (hadj : ∀ x ∈ U, P.chiralOperatorAdjoint e A χ x = h x) (hinv : (e z).IsInvertible) (hlam : 0 < lam)
    (hpq : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1) (hO : IsOpen O) (hm : MapsTo (rescalingMap e z lam pq) O U)
    (hg : IsSmoothUnitaryOn g O) :
    (frameLeftRightMulConj e z pq).IsInvertible ∧ |(frameLeftRightMulConj e z pq).det| * e.volumeDensity z = 1 ∧ ∀ y ∈ O,
      (rescaledFrame e z lam pq).volumeDensity y = |(frameLeftRightMulConj e z pq).det| * e.volumeDensity (rescalingMap e z lam pq y) ∧
      P.chiralOperatorAdjoint (rescaledFrame e z lam pq) (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq)) (rescaledSection P e z lam pq g χ) y =
        lam ^ 3 • P.positiveAction (pq.1, pq.2, g y) (h (rescalingMap e z lam pq y)) := by
  have hR := (Fact.out : RescalingNaturality) r s V P (fun _ => 0) hP e U O A z lam pq g he hA hinv hlam hpq.1 hpq.2
    hO hm hg
  obtain ⟨-, -, hLi, hdet, hpt⟩ := hR
  refine ⟨hLi, hdet, fun y hy => ?_⟩
  obtain ⟨-, hvol, -, -, -, -, hadjχ, -⟩ := hpt y hy
  refine ⟨hvol, ?_⟩
  have hU : IsOpen U := he.isOpen
  have hψ : rescalingMap e z lam pq y ∈ U := hm hy
  have hχ2 : ContDiffOn ℝ ∞ (lam ^ 2 • χ) U := hχ.const_smul (lam ^ 2)
  have hd : DifferentiableAt ℝ χ (rescalingMap e z lam pq y) :=
    (hχ.contDiffAt (hU.mem_nhds hψ)).differentiableAt (by simp)
  rw [rescaledSection_eq, hadjχ _ hχ2, chiralOperatorAdjoint_smul P e A χ _ hd, hadj _ hψ, map_smul, smul_smul]
  congr 1; ring

end BubbleRescaledLimit
end MonopoleEquations
