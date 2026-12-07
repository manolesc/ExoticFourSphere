import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.SmoothLocalConvergence
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

variable {ι : Type} {l : Ultrafilter ι}

theorem fieldGaugeTransform_smooth_affine_mul_kernel [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {U : Set RealFourSpace} (hU : IsOpen U) {c : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c U) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) :
    ContDiffOn ℝ ∞ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) U ∧
    (∀ x ∈ U, ∀ c' : RealFourSpace → FieldSpace, fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c' x - fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c x = fieldSymmetryAction (1, 1, g x) (c' x - c x)) ∧
    (∀ g', IsSmoothUnitaryOn g' U → EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * g x) c) U) ∧
    (∀ γ ∈ ineffectiveKernel, EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => γ) c) c U) := by
  have hC := (Fact.out : CoverCoordinateDeckProperties)
  have he : branchedCoverMetric.orthonormalFrame.IsSmoothOn U := ⟨hU, hC.1.contDiffOn.mono (subset_univ _), fun x _ => hC.1.isInvertible x (mem_univ _)⟩
  have hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => (fun (_ : RealFourSpace) (_ : MatterSpace) => (0 : EquationSpace)) p.1 p.2) (U ×ˢ univ) :=
    contDiffOn_const
  have := ((Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame U (fun _ _ => 0) c he hN hc (fun x _ g _ v => by simp)).2.2.2.2.2 g hg
  exact ⟨this.1, fun x hx c' => (this.2.2.1 x hx).2.2 c', this.2.2.2.1, fun γ hγ => (this.2.2.2.2.1 γ hγ).2⟩

def inhomogeneousGaugeAction : CotangentTensor (InfinitesimalGaugeAlgebra 2 2) →L[ℝ] FieldSpace := orthogonalSumProd (-ContinuousLinearMap.id ℝ _) 0
def rightLogDeriv (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra 2 2) :=
  WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x (branchedCoverMetric.orthonormalFrame.basisVector i x) * star (g x))

theorem fieldGaugeTransform_zero (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : fieldGaugeTransform branchedCoverMetric.orthonormalFrame g (fun _ => (0 : FieldSpace)) x = inhomogeneousGaugeAction (rightLogDeriv g x) := by
  simp [fieldGaugeTransform, gaugeTransform, potentialPart, inhomogeneousGaugeAction, rightLogDeriv, orthogonalSumProd, Frame.directionalDeriv]
  rfl

theorem fieldGaugeTransform_eq_inhomogeneous_add_action [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {U : Set RealFourSpace} (hU : IsOpen U) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U)
    (c' : RealFourSpace → FieldSpace) : ∀ x ∈ U, fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c' x = inhomogeneousGaugeAction (rightLogDeriv g x) + fieldSymmetryAction (1, 1, g x) (c' x) := by
  intro x hx
  have := (fieldGaugeTransform_smooth_affine_mul_kernel hU (contDiffOn_const (c := (0 : FieldSpace))) hg).2.1 x hx c'
  rw [fieldGaugeTransform_zero, sub_zero, sub_eq_iff_eq_add] at this
  rw [this, add_comm]

theorem fieldGaugeTransform_const [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {q : GaugeAmbientAlgebra 2 2} (hq : q ∈ unitary (GaugeAmbientAlgebra 2 2)) (c' : RealFourSpace → FieldSpace)
    (x : RealFourSpace) : fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => q) c' x = fieldSymmetryAction (1, 1, q) (c' x) := by
  have hu : IsSmoothUnitaryOn (fun _ : RealFourSpace => q) univ := ⟨contDiffOn_const, fun _ _ => hq⟩
  rw [fieldGaugeTransform_eq_inhomogeneous_add_action isOpen_univ hu c' x (mem_univ _)]
  have : rightLogDeriv (fun _ => q) x = 0 := by
    simp [rightLogDeriv]
    rfl
  rw [this, map_zero, zero_add]

theorem tendstoSmoothLocally_fieldGaugeTransform [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {U : Set RealFourSpace} (hU : IsOpen U)
    {g : ι → RealFourSpace → GaugeAmbientAlgebra 2 2} {g0 : RealFourSpace → GaugeAmbientAlgebra 2 2} {c : ι → RealFourSpace → FieldSpace} {c0 : RealFourSpace → FieldSpace}
    (hg : TendstoSmoothLocally (l : Filter ι) U g g0) (hc : TendstoSmoothLocally (l : Filter ι) U c c0)
    (hgu : ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (g n) U) (hg0 : IsSmoothUnitaryOn g0 U) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => fieldGaugeTransform branchedCoverMetric.orthonormalFrame (g n) (c n)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g0 c0) := by
  have hC := (Fact.out : CoverCoordinateDeckProperties)
  have hvec : ∀ i : Fin 4, TendstoSmoothLocally (l : Filter ι) U (fun _ x => branchedCoverMetric.orthonormalFrame.basisVector i x) (fun x => branchedCoverMetric.orthonormalFrame.basisVector i x) :=
    fun i => tendstoSmoothLocally_const hU ((hC.1.contDiffOn.mono (subset_univ _)).clm_apply contDiffOn_const)
  have hD := SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_fderiv hg
  have hst : TendstoSmoothLocally (l : Filter ι) U (fun n x => starCLM (g n x)) (fun x => starCLM (g0 x)) := hg.continuousLinearMap starCLM
  have hYi : ∀ i : Fin 4, TendstoSmoothLocally (l : Filter ι) U (fun n x => rightLogDeriv (g n) x i) (fun x => rightLogDeriv g0 x i) := by
    intro i
    have h1 := (hvec i).bilinear (ContinuousLinearMap.apply ℝ (GaugeAmbientAlgebra 2 2)) hD
    have h2 := h1.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) hst
    have h3 := h2.continuousLinearMap (InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)
    exact h3.congr_of_forall_eq (fun n x => by simp [rightLogDeriv, starA_eq_star]) (fun x => by simp [rightLogDeriv, starA_eq_star])
  have hY : TendstoSmoothLocally (l : Filter ι) U (fun n => rightLogDeriv (g n)) (rightLogDeriv g0) := TendstoSmoothLocally.piLp hU hYi
  have hM := hY.continuousLinearMap inhomogeneousGaugeAction
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX, -⟩ :=
    (Fact.out : FrameChangeActionProperties)
  have hφ : ContDiff ℝ ∞ (fun a : GaugeAmbientAlgebra 2 2 => fieldSymmetryAction ((1, 1, a) : SpinGaugeMonoid 2 2)) :=
    hX.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hA := hg.comp_contDiffOn isOpen_univ hφ.contDiffOn (mapsTo_univ _ _)
  have hAc := hA.bilinear (ContinuousLinearMap.id ℝ (FieldSpace →L[ℝ] FieldSpace)) hc
  have hS := hM.add hAc
  refine tendstoSmoothLocally_congr hS ?_ ?_
  · filter_upwards [hgu] with n hn x hx
    simp only [ContinuousLinearMap.id_apply]
    exact (fieldGaugeTransform_eq_inhomogeneous_add_action hU hn (c n) x hx).symm
  · intro x hx
    simp only [ContinuousLinearMap.id_apply]
    exact (fieldGaugeTransform_eq_inhomogeneous_add_action hU hg0 c0 x hx).symm

end ScrewMotionCocycle
end MonopoleEquations
