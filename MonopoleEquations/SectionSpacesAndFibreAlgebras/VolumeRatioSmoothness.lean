import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConnectionCoefficientsAlongPath
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace VolumeRatio

theorem det_eq_sum_perm (A : RealFourSpace →L[ℝ] RealFourSpace) : A.det = ∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (EuclideanSpace.single i 1) (σ i) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_apply]
  simp [LinearMap.toMatrix_apply, Units.smul_def, zsmul_eq_mul]

theorem contDiff_det : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.det) := by
  simp_rw [det_eq_sum_perm]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_prod fun i _ => ?_
  have : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A (EuclideanSpace.single i 1)) :=
    contDiff_id.clm_apply contDiff_const
  exact (contDiff_piLp 2).1 this (σ i)

theorem contDiffOn_volumeDensity {S : Set (ℝ × RealFourSpace)} {F : ℝ × RealFourSpace → Frame} {y : ℝ × RealFourSpace → RealFourSpace}
    (h : ContDiffOn ℝ ∞ (fun z => F z (y z)) S) (h0 : ∀ z ∈ S, (F z (y z)).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => (F z).volumeDensity (y z)) S := by
  have hd : ContDiffOn ℝ ∞ (fun z => (F z (y z)).det) S := contDiff_det.comp_contDiffOn h
  exact (hd.abs h0).inv fun z hz => (abs_pos.mpr (h0 z hz)).ne'

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

def volumeRatio (𝒟 : DeformationPath B) (t : ℝ) : 𝒜.LocalFamily ℝ := fun a x =>
  ((𝒟.metric t).frame a).volumeDensity x / ((𝒟.metric 0).frame a).volumeDensity x

theorem volumeRatio_pos (𝒟 : DeformationPath B) (t : ℝ) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    0 < volumeRatio 𝒟 t a x :=
  div_pos (((𝒟.metric t).frame_isSmoothOn a).volumeDensity_pos hx) (((𝒟.metric 0).frame_isSmoothOn a).volumeDensity_pos hx)

theorem contDiffOn_volumeRatio (𝒟 : DeformationPath B) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => volumeRatio 𝒟 z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => ((𝒟.metric z.1).frame a).volumeDensity z.2) (univ ×ˢ 𝒜.chartTarget a) :=
    contDiffOn_volumeDensity (F := fun z => (𝒟.metric z.1).frame a) (y := Prod.snd) (𝒟.isSmoothFamily_metric a)
      (fun z hz => ((𝒟.metric z.1).frame_isSmoothOn a).det_ne_zero hz.2)
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => ((0 : ℝ), z.2)) (univ ×ˢ 𝒜.chartTarget a) := by
    fun_prop
  have h2' : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (𝒟.metric 0).frame a z.2) (univ ×ˢ 𝒜.chartTarget a) :=
    (𝒟.isSmoothFamily_metric a).comp hg (fun z hz => ⟨mem_univ _, hz.2⟩)
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => ((𝒟.metric 0).frame a).volumeDensity z.2) (univ ×ˢ 𝒜.chartTarget a) :=
    contDiffOn_volumeDensity (F := fun _ => (𝒟.metric 0).frame a) (y := Prod.snd) h2'
      (fun z hz => ((𝒟.metric 0).frame_isSmoothOn a).det_ne_zero hz.2)
  exact h1.div h2 fun z hz => (((𝒟.metric 0).frame_isSmoothOn a).volumeDensity_pos hz.2).ne'

theorem isSmooth_volumeRatio (𝒟 : DeformationPath B) (t : ℝ) : 𝒜.IsSmooth (volumeRatio 𝒟 t) := fun a =>
  OperatorCoefficientsAlongPath.contDiffOn_slice (contDiffOn_volumeRatio 𝒟 a) t

theorem isCompatible_volumeRatio [Fact LocalIsometryNaturality] (𝒟 : DeformationPath B) (t : ℝ) : 𝒜.IsCompatible (volumeRatio 𝒟 t) := by
  intro a b x hx
  have hxa : x ∈ 𝒜.chartTarget a := hx.1
  have ht := (Fact.out : LocalIsometryNaturality).volumeDensity_eq ((𝒟.metric t).isTransition a b).isLocalIsometry x hx
  have h0 := (Fact.out : LocalIsometryNaturality).volumeDensity_eq ((𝒟.metric 0).isTransition a b).isLocalIsometry x hx
  have hp := ((𝒟.metric 0).frame_isSmoothOn a).volumeDensity_pos hxa
  simp only [volumeRatio]
  rw [ht, h0]
  have hd : |(fderiv ℝ (𝒜.transition a b) x).det| ≠ 0 := by
    intro hz; rw [h0, hz, zero_mul] at hp; exact lt_irrefl _ hp
  exact mul_div_mul_left _ _ hd

theorem isContinuous_volumeRatio [Fact LocalIsometryNaturality] (𝒟 : DeformationPath B) (t : ℝ) : 𝒜.IsContinuous (volumeRatio 𝒟 t) :=
  ⟨isCompatible_volumeRatio 𝒟 t, fun a => (isSmooth_volumeRatio 𝒟 t a).continuousOn⟩

end VolumeRatio
end MonopoleEquations
