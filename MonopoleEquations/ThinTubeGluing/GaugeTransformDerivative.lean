import MonopoleEquations.ThinTubeGluing.IteratedFDerivBounds
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeDeviationBounds

variable {r s : ℕ}

def coframeComponentSmulRight (e : Frame) (i : Fin 4) (y : RealFourSpace) : GaugeAmbientAlgebra r s →L[ℝ] (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s) :=
  ContinuousLinearMap.smulRightL ℝ RealFourSpace (GaugeAmbientAlgebra r s) ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).comp (e.coframe y))

def componentToGaugeAlgebra (i : Fin 4) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] GaugeAmbientAlgebra r s := InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i

def potentialComponent (A : GaugePotential r s) (i : Fin 4) (y : RealFourSpace) : GaugeAmbientAlgebra r s := componentToGaugeAlgebra i (A y)

def shiftedFrameDeriv (A a : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s) (γ : GaugeAmbientAlgebra r s) (i : Fin 4) (y : RealFourSpace) : GaugeAmbientAlgebra r s :=
  ((g y - γ) * potentialComponent A i y - potentialComponent A i y * (g y - γ)) - componentToGaugeAlgebra i (a y) * g y

def gaugeTransformSub (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) : GaugePotential r s := fun y => gaugeTransform e g A y - A y

theorem isSmoothOn_of_subset {e : Frame} {U V : Set RealFourSpace} (he : e.IsSmoothOn U) (hV : IsOpen V) (hVU : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, he.contDiffOn.mono hVU, fun x hx => he.isInvertible x (hVU hx)⟩

theorem contDiffOn_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := by
  intro y hy
  have h1 := (he.isInvertible y hy).contDiffAt_map_inverse (n := ∞) (𝕜 := ℝ)
  exact (h1.comp y (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hy))).contDiffWithinAt

theorem contDiffOn_coframeComponentSmulRight {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (coframeComponentSmulRight (r := r) (s := s) e i) U :=
  (ContinuousLinearMap.smulRightL ℝ RealFourSpace (GaugeAmbientAlgebra r s)).contDiff.comp_contDiffOn
    (contDiffOn_const.clm_comp (contDiffOn_coframe he))

theorem contDiffOn_potentialComponent {A : GaugePotential r s} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (potentialComponent A i) U := (componentToGaugeAlgebra i).contDiff.comp_contDiffOn hA

theorem contDiffOn_gaugeTransformSub (hGC : CurvatureGaugeCovariant) {e : Frame} {U V : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hV : IsOpen V) (hVU : V ⊆ U) (hg : IsSmoothUnitaryOn g V) :
    ContDiffOn ℝ ∞ (gaugeTransformSub e g A) V :=
  (hGC r s e V A g (isSmoothOn_of_subset he hV hVU) (hA.mono hVU) hg).1.sub (hA.mono hVU)

theorem contDiffOn_componentToGaugeAlgebra_gaugeTransformSub (hGC : CurvatureGaugeCovariant) {e : Frame} {U V : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hV : IsOpen V) (hVU : V ⊆ U) (hg : IsSmoothUnitaryOn g V)
    (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => componentToGaugeAlgebra i (gaugeTransformSub e g A y)) V :=
  (componentToGaugeAlgebra i).contDiff.comp_contDiffOn (contDiffOn_gaugeTransformSub hGC he hA hV hVU hg)

theorem contDiffOn_sub_const {V : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g V) (γ : GaugeAmbientAlgebra r s) :
    ContDiffOn ℝ ∞ (fun y => g y - γ) V := hg.contDiffOn.sub contDiffOn_const

theorem contDiffOn_shiftedFrameDeriv (hGC : CurvatureGaugeCovariant) {e : Frame} {U V : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hV : IsOpen V) (hVU : V ⊆ U) (hg : IsSmoothUnitaryOn g V)
    (γ : GaugeAmbientAlgebra r s) (i : Fin 4) : ContDiffOn ℝ ∞ (shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i) V := by
  have hq := (contDiffOn_potentialComponent hA i).mono hVU
  have hw := contDiffOn_sub_const hg γ
  exact ((hw.mul hq).sub (hq.mul hw)).sub ((contDiffOn_componentToGaugeAlgebra_gaugeTransformSub hGC he hA hV hVU hg i).mul hg.contDiffOn)

theorem sum_smul_single_one_eq (u : RealFourSpace) : ∑ i, u i • EuclideanSpace.single i (1 : ℝ) = u := by
  simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u

theorem fderiv_sub_const_eq_sum_shiftedFrameDeriv (hGC : CurvatureGaugeCovariant) {e : Frame} {U V : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    {γ : GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hg : IsSmoothUnitaryOn g V) (hγ : ∀ h, γ * h = h * γ) {y : RealFourSpace} (hy : y ∈ V) :
    fderiv ℝ (fun z => g z - γ) y = ∑ i, coframeComponentSmulRight e i y (shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i y) := by
  have h3 := (hGC r s e V A g (isSmoothOn_of_subset he hV hVU) (hA.mono hVU) hg).2.2.1 y hy
  have hZ : ∀ i, shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i y = e.directionalDeriv i g y := by
    intro i
    rw [h3 i]
    have hc := hγ (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y i))
    simp only [shiftedFrameDeriv, potentialComponent, componentToGaugeAlgebra, gaugeTransformSub, ContinuousLinearMap.comp_apply, piLpProj_apply, map_sub]
    simp only [sub_mul, mul_sub]
    rw [hc]; abel
  rw [fderiv_sub_const]
  ext1 v
  simp only [ContinuousLinearMap.sum_apply, coframeComponentSmulRight, hZ, Frame.directionalDeriv, Frame.basisVector, Frame.coframe]
  have hinv := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) (he.isInvertible y (hVU hy)).self_comp_inverse
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
  conv_lhs => rw [← hinv, ← sum_smul_single_one_eq ((e y).inverse v)]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => rfl

end GaugeDeviationBounds
end MonopoleEquations
