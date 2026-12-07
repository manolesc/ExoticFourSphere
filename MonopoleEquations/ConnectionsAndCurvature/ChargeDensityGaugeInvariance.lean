import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset
variable {r s : ℕ}

theorem fieldStrength_eq_zero_of_eventuallyEq_zero {e : Frame} {A : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] 0) : fieldStrength e A x = 0 := by
  have hx : A x = 0 := h.self_of_nhds
  have hd : ∀ i j, e.directionalDeriv i (fun y => A y j) x = 0 := fun i j => by
    rw [Frame.directionalDeriv_congr (g := fun _ => (0 : InfinitesimalGaugeAlgebra r s)) (h.mono fun y hy => by simp [hy]) i]; simp
  ext i j α
  simp [fieldStrength, hd, hx]

theorem topologicalChargeDensity_zero (f : GaugeFactor r s) : topologicalChargeDensity f (0 : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) = 0 := by simp [topologicalChargeDensity]

theorem fieldStrength_apply_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  simp only [fieldStrength]
  rw [InfinitesimalGaugeAlgebra.bracket_anticomm (A x j) (A x i)]
  simp only [Frame.structureCoeff_swap e j i, neg_smul, Finset.sum_neg_distrib]
  abel

theorem topologicalChargeDensity_gaugeTransform [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    {A : GaugePotential r s} (he : e.IsSmoothOn U) (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) (hA : ContDiffOn ℝ ∞ A U) (f : GaugeFactor r s) {x : RealFourSpace}
    (hx : x ∈ U) : topologicalChargeDensity f (fieldStrength e (gaugeTransform e g A) x) = topologicalChargeDensity f (fieldStrength e A x) := by
  obtain ⟨T, hT⟩ := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg hu
  exact ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition T hA (fun y _ => by rw [hT]) x hx).2.2.2.1 f

theorem contDiffOn_gaugeTransform [Fact ConnectionTransitionCovariance] {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    {A : GaugePotential r s} (he : e.IsSmoothOn U) (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (gaugeTransform e g A) U := by
  obtain ⟨T, hT⟩ := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg hu
  rw [← hT A]; exact (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential T hA

theorem gaugeTransform_congr_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {x : RealFourSpace}
    (h : A x = A' x) : gaugeTransform e g A x = gaugeTransform e g A' x := by simp only [gaugeTransform, h]

theorem transitionPotential_congr_eventuallyEq (e : Frame) (ψ : RealFourSpace → RealFourSpace) {k k' : RealFourSpace → SpinGaugeMonoid r s} (A : GaugePotential r s) {x : RealFourSpace}
    (h : k =ᶠ[𝓝 x] k') : transitionPotential e ψ k A x = transitionPotential e ψ k' A x := by
  have hx : k x = k' x := h.self_of_nhds
  have hg : SpinGaugeMonoid.gaugePart k =ᶠ[𝓝 x] SpinGaugeMonoid.gaugePart k' := h.mono fun y hy => by simp [SpinGaugeMonoid.gaugePart, hy]
  have hO : SpinGaugeMonoid.frameChange k x = SpinGaugeMonoid.frameChange k' x := by simp [SpinGaugeMonoid.frameChange, hx]
  have hgx : SpinGaugeMonoid.gaugePart k x = SpinGaugeMonoid.gaugePart k' x := by simp [SpinGaugeMonoid.gaugePart, hx]
  simp only [transitionPotential, gaugeTransform, pullbackPotential, hO, hgx, Frame.directionalDeriv_congr hg]

theorem FrameTransition.of_mapsTo_target {e e' : Frame} {U U' U'' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (T : IsTransition e U e' U' ψ k) (h : e'.IsSmoothOn U'') (hm : Set.MapsTo ψ U U'') :
    IsTransition e U e' U'' ψ k :=
  ⟨⟨T.isLocalIsometry.source_smoothOn, h, T.isLocalIsometry.contDiffOn, hm, T.isLocalIsometry.norm_frameChange_apply, T.isLocalIsometry.fderiv_comp_frame_eq⟩, T.contDiffOn, T.mem_unitary⟩

theorem changeFrame_flat_gaugeTransform_zero {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (g : RealFourSpace → GaugeAmbientAlgebra r s)
    {x : RealFourSpace} (hx : x ∈ U) : changeFrame e Frame.flat (gaugeTransform e g 0) x = gaugeTransform Frame.flat g 0 x := by
  set L : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s :=
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra.comp (((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip (star (g x))).comp (fderiv ℝ g x))
  have hL : ∀ v, InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x v * star (g x)) = L v := fun v => rfl
  ext i α
  simp only [changeFrame, gaugeTransform, cotangentTensorMap_apply, Frame.directionalDeriv, hL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Frame.flat, Frame.basisVector]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, map_zero, zero_sub, smul_neg,
    Finset.sum_neg_distrib, ← map_smul, ← map_sum]
  have hv : ∀ v : RealFourSpace, ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := fun v => by
    simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  rw [hv, he.frame_apply_coframe hx]

theorem det_mul_det_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    (e x).det * (e.coframe x).det = 1 := by
  have h : (e x).comp (e.coframe x) = ContinuousLinearMap.id ℝ RealFourSpace := by
    ext1 v; simp [he.frame_apply_coframe hx]
  have := congrArg ContinuousLinearMap.det h
  simpa [ContinuousLinearMap.det, ContinuousLinearMap.coe_comp, LinearMap.det_comp] using this

theorem topologicalChargeDensity_mul_volumeDensity [Fact FieldStrengthChangeOfFrame] [Fact TopologicalChargeDensityFormulas] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (f : GaugeFactor r s) {x : RealFourSpace} (hx : x ∈ U) :
    topologicalChargeDensity f (fieldStrength e A x) * e.volumeDensity x =
      (if 0 < (e x).det then 1 else -1) * flatTopologicalChargeDensity f (changeFrame e Frame.flat A) x := by
  have R := (((Fact.out (p := FieldStrengthChangeOfFrame)) he (Frame.isSmoothOn_flat he.isOpen) hA).2 x hx).1
  have hh : e.coframe x ∘L Frame.flat x = e.coframe x := by ext1 v; simp [Frame.flat]
  rw [hh] at R
  have C := ((Fact.out (p := TopologicalChargeDensityFormulas)) f (fieldStrength e A x) (fieldStrength_apply_swap e A x)).2.2 (e.coframe x)
  have hd := det_mul_det_coframe he hx
  have hne := he.det_ne_zero hx
  simp only [flatTopologicalChargeDensity, R, C, Frame.volumeDensity]
  have hc : (e.coframe x).det = ((e x).det)⁻¹ := by field_simp; linarith
  rw [hc]
  split_ifs with hpos
  · rw [abs_of_pos hpos]; ring
  · have hneg : (e x).det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    rw [abs_of_neg hneg, inv_neg]; ring

theorem det_pos_iff_of_ball_subset {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {c : RealFourSpace} {R : ℝ}
    (hB : Metric.ball c R ⊆ U) {z : RealFourSpace} (hz : z ∈ Metric.ball c R) :
    (0 < (e z).det ↔ 0 < (e c).det) := by
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hcont : ContinuousOn (fun y => (e y).det) (Metric.ball c R) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (he.contDiffOn.continuousOn.mono hB)
  have hpc := (convex_ball c R).isPreconnected
  have hne : ∀ y ∈ Metric.ball c R, (e y).det ≠ 0 := fun y hy => he.det_ne_zero (hB hy)
  constructor
  · intro hp
    by_contra hn
    have hlt : (e c).det < 0 := lt_of_le_of_ne (not_lt.mp hn) (hne c hc)
    obtain ⟨w, hw, hw0⟩ := hpc.intermediate_value hc hz hcont ⟨hlt.le, hp.le⟩
    exact hne w hw hw0
  · intro hp
    by_contra hn
    have hlt : (e z).det < 0 := lt_of_le_of_ne (not_lt.mp hn) (hne z hz)
    obtain ⟨w, hw, hw0⟩ := hpc.intermediate_value hz hc hcont ⟨hlt.le, hp.le⟩
    exact hne w hw hw0

end PotentialExtensionOffFinset
end MonopoleEquations
