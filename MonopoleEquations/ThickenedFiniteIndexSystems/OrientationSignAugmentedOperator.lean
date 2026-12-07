import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasis
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasisExistence
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignFiniteRankLimit
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignAdmissibleProjection
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationSignContinuity
open ContinuousLinearMap KernelComplementBasis

open Filter
variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  {r : ℕ} {G : Type} [Group G]

def compKerProjection (𝒢 : ParametrizedGaugeSystem X Y L L' G) (P : X →L[ℝ] RealCoordinateSpace r) (z : ℝ × X) : X →L[ℝ] RealCoordinateSpace r :=
  P ∘L kerProjection (𝒢.gaugeFixing z.1 z.2) (𝒢.infinitesimalAction z.1 z.2)

def projectionMatrix (𝒢 : ParametrizedGaugeSystem X Y L L' G) (P : X →L[ℝ] RealCoordinateSpace r) (w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r :=
  compKerProjection 𝒢 P w.1 ∘L w.2

def normalizedProjection (𝒢 : ParametrizedGaugeSystem X Y L L' G) (P : X →L[ℝ] RealCoordinateSpace r) (w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) : X →L[ℝ] RealCoordinateSpace r :=
  (projectionMatrix 𝒢 P w).inverse ∘L compKerProjection 𝒢 P w.1

def augmentedOperator (𝒢 : ParametrizedGaugeSystem X Y L L' G) (P : X →L[ℝ] RealCoordinateSpace r) (w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) :
    X →L[ℝ] (Y × L') × RealCoordinateSpace r :=
  (𝒢.deformationOperator w.1.1 w.1.2).prod (normalizedProjection 𝒢 P w)

lemma normalizedProjection_isAdmissible (𝒢 : ParametrizedGaugeSystem X Y L L' G) (P : X →L[ℝ] RealCoordinateSpace r) (w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X))
    (hlap : (𝒢.gaugeFixing w.1.1 w.1.2 ∘L 𝒢.infinitesimalAction w.1.1 w.1.2).IsInvertible) (hA : (projectionMatrix 𝒢 P w).IsInvertible) :
    normalizedProjection 𝒢 P w ∘L w.2 = 1 ∧ normalizedProjection 𝒢 P w ∘L 𝒢.infinitesimalAction w.1.1 w.1.2 = 0 := by
  constructor
  · have : normalizedProjection 𝒢 P w ∘L w.2 = (projectionMatrix 𝒢 P w).inverse ∘L projectionMatrix 𝒢 P w := rfl
    rw [this, hA.inverse_comp_self]; rfl
  · ext1 ξ
    simp [normalizedProjection, compKerProjection, kerProjection_apply_map_eq_zero hlap]

lemma compKerProjection_eq_of_comp_eq_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) {P : X →L[ℝ] RealCoordinateSpace r} {z : ℝ × X}
    (hP : P ∘L 𝒢.infinitesimalAction z.1 z.2 = 0) : compKerProjection 𝒢 P z = P := by
  ext1 u
  have : P (𝒢.infinitesimalAction z.1 z.2 ((𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).inverse (𝒢.gaugeFixing z.1 z.2 u))) = 0 := by
    rw [← comp_apply, hP]; rfl
  simp [compKerProjection, kerProjection_apply, this]

lemma continuousAt_compKerProjection [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (P : X →L[ℝ] RealCoordinateSpace r) {z : ℝ × X}
    (hz : z ∈ 𝒢.domain) : ContinuousAt (compKerProjection 𝒢 P) z := by
  have OT := (Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV
  have hd : ContinuousAt (fun z : ℝ × X => 𝒢.infinitesimalAction z.1 z.2) z := OT.1.continuous.continuousAt
  have hδ : ContinuousAt (fun z : ℝ × X => 𝒢.gaugeFixing z.1 z.2) z := hV.continuousOn_gaugeFixing.continuousAt (hV.isOpen_domain.mem_nhds hz)
  have hlap := hV.isInvertible_gaugeFixing_comp_infinitesimalAction z.1 z.2 hz
  have hi : ContinuousAt (fun z : ℝ × X => (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).inverse) z :=
    ContinuousAt.comp (f := fun z : ℝ × X => 𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2)
      (g := ContinuousLinearMap.inverse) (hlap.contDiffAt_map_inverse (n := 0)).continuousAt
      (hδ.clm_comp hd)
  have : compKerProjection 𝒢 P = fun z => P ∘L (1 - 𝒢.infinitesimalAction z.1 z.2 ∘L (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).inverse ∘L
      𝒢.gaugeFixing z.1 z.2) := rfl
  rw [this]
  exact continuousAt_const.clm_comp (continuousAt_const.sub (hd.clm_comp (hi.clm_comp hδ)))

lemma continuousAt_projectionMatrix_augmentedOperator [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (P : X →L[ℝ] RealCoordinateSpace r)
    {w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)} (hz : w.1 ∈ 𝒢.domain) (hA : (projectionMatrix 𝒢 P w).IsInvertible) :
    ContinuousAt (projectionMatrix 𝒢 P) w ∧ ContinuousAt (augmentedOperator 𝒢 P) w := by
  have OT := (Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV
  have hq : ContinuousAt (fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => compKerProjection 𝒢 P w.1) w :=
    (continuousAt_compKerProjection 𝒢 hV P hz).comp continuousAt_fst
  have hAc : ContinuousAt (projectionMatrix 𝒢 P) w := hq.clm_comp continuousAt_snd
  refine ⟨hAc, ?_⟩
  have hAi : ContinuousAt (fun w => (projectionMatrix 𝒢 P w).inverse) w :=
    ContinuousAt.comp (f := projectionMatrix 𝒢 P) (g := ContinuousLinearMap.inverse)
      (hA.contDiffAt_map_inverse (n := 0)).continuousAt hAc
  have hPf : ContinuousAt (normalizedProjection 𝒢 P) w := hAi.clm_comp hq
  have hT : ContinuousAt (fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => 𝒢.deformationOperator w.1.1 w.1.2) w :=
    (OT.2.2.2.1.continuousAt (hV.isOpen_domain.mem_nhds hz)).comp continuousAt_fst
  have : augmentedOperator 𝒢 P = fun w => ContinuousLinearMap.prodₗᵢ ℝ (𝒢.deformationOperator w.1.1 w.1.2, normalizedProjection 𝒢 P w) := rfl
  rw [this]
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp (hT.prodMk hPf)

end OrientationSignContinuity
end MonopoleEquations
