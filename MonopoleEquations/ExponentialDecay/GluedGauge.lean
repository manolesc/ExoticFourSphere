import MonopoleEquations.ExponentialDecay.ScaledCovariantDerivativeBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeGluing
open PlanarFieldEquations

lemma complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

lemma continuous_complexCoord : Continuous planeComplexCoord := by
  have h0 : Continuous fun x : RealFourSpace => x 0 := (EuclideanSpace.proj (0 : Fin 4)).continuous
  have h2 : Continuous fun x : RealFourSpace => x 2 := (EuclideanSpace.proj (2 : Fin 4)).continuous
  have : planeComplexCoord = fun x : RealFourSpace => (x 0 : ℂ) + (x 2 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [this]; fun_prop

lemma gaugeAction_congr_of_eventuallyEq (m : WarpedMetric) (c : ℂ → FieldSpace) {g g' : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ} (h : g =ᶠ[𝓝 z] g') :
    planarGaugeAction m g c z = planarGaugeAction m g' c z := by
  have ht : Tendsto planeComplexCoord (𝓝 (complexEmbedding z)) (𝓝 z) := by
    have := continuous_complexCoord.tendsto (complexEmbedding z); rwa [complexCoord_complexEmbedding] at this
  have h1 : (fun x => g (planeComplexCoord x)) =ᶠ[𝓝 (complexEmbedding z)] (fun x => g' (planeComplexCoord x)) := ht.eventually h
  unfold planarGaugeAction gaugeTransform Frame.directionalDeriv
  rw [h1.fderiv_eq]
  simp only [complexCoord_complexEmbedding, h.eq_of_nhds]

lemma gaugeAction_congr_metric {m m' : WarpedMetric} (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) {z : ℂ} (hσ : m.logConformalFactor z = m'.logConformalFactor z)
    (hP : m.firstFiberWarp z = m'.firstFiberWarp z) (hQ : m.secondFiberWarp z = m'.secondFiberWarp z) : planarGaugeAction m g c z = planarGaugeAction m' g c z := by
  have : m.orthonormalFrame (complexEmbedding z) = m'.orthonormalFrame (complexEmbedding z) := by
    simp only [WarpedMetric.orthonormalFrame, WarpedMetric.frameScales, complexCoord_complexEmbedding, hσ, hP, hQ]
  unfold planarGaugeAction gaugeTransform Frame.directionalDeriv Frame.basisVector
  rw [this]

lemma isSmoothUnitaryGauge_mono {U V : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (h : IsSmoothUnitaryGauge U g) (hVU : V ⊆ U) : IsSmoothUnitaryGauge V g :=
  ⟨h.contDiffOn.mono hVU, fun z hz => h.mem_unitary z (hVU hz)⟩

lemma isNegationEquivariant_mono {U V : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (h : IsNegationEquivariantOn U g) (hVU : V ⊆ U) : IsNegationEquivariantOn V g :=
  fun z hz => h z (hVU hz)

lemma warpedMetric_isSmoothPositiveOn_mono {m : WarpedMetric} {U V : Set ℂ} (h : m.IsSmoothPositiveOn U) (hV : IsOpen V) (hVU : V ⊆ U) : m.IsSmoothPositiveOn V :=
  ⟨hV, h.contDiffOn_logConformalFactor.mono hVU, h.contDiffOn_firstFiberWarp.mono hVU, h.contDiffOn_secondFiberWarp.mono hVU, fun z hz => h.fiberWarps_pos z (hVU hz)⟩

lemma tendsto_one_of_scaledDerivBoundNearOrigin {f : ℂ → GaugeAmbientAlgebra 2 2} {C : ℝ} (h : ScaledDerivBoundNearOrigin (1 / 10) 0 C fun z => f z - 1) :
    Tendsto f (𝓝[≠] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun z : ℂ => C * ‖z‖ ^ (1 / 10 : ℝ) :=
    continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))
  have hlim : Tendsto (fun z : ℂ => C * ‖z‖ ^ (1 / 10 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto 0
    simp only [norm_zero, Real.zero_rpow (by norm_num : (1 / 10 : ℝ) ≠ 0), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < 1 := by
    have : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 :=
      (continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simp))
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hz0
  have := h z hz0 hz.le
  simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using this

def gluedGauge (R : ℝ) (k gi go : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 := if ‖z‖ < R + 3 / 2 then k z * gi z else go z

lemma isOpen_ball_zero (r : ℝ) : IsOpen (ball (0 : ℂ) r) := isOpen_ball
lemma isOpen_openExterior (r : ℝ) : IsOpen (openExterior r) := isOpen_lt continuous_const continuous_norm

section
variable {R : ℝ} {k gi go : ℂ → GaugeAmbientAlgebra 2 2}

lemma gluedGauge_of_norm_lt {z : ℂ} (hz : ‖z‖ < R + 3 / 2) : gluedGauge R k gi go z = k z * gi z := by
  simp [gluedGauge, hz]

lemma gluedGauge_of_lt_norm (hR : 0 ≤ R) (hgi : IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (R + 3)) gi)
    (hkg : ∀ z ∈ closedExterior (R + 1) ∩ ball 0 (R + 3 / 2), k z = go z * star (gi z)) {z : ℂ}
    (hz : R + 1 < ‖z‖) : gluedGauge R k gi go z = go z := by
  unfold gluedGauge
  split_ifs with h
  · have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz; linarith
    have hu : gi z ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      hgi.mem_unitary z ⟨mem_puncturedPlane_iff.2 hz0, by rw [mem_ball, dist_zero_right]; linarith⟩
    rw [hkg z ⟨by simp only [closedExterior, Set.mem_setOf_eq]; linarith, by rw [mem_ball, dist_zero_right]; exact h⟩,
      mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]
  · rfl

lemma gluedGauge_eventuallyEq_of_norm_lt {z : ℂ} (hz : ‖z‖ < R + 3 / 2) : gluedGauge R k gi go =ᶠ[𝓝 z] k * gi := by
  have : ∀ᶠ x in 𝓝 z, ‖x‖ < R + 3 / 2 := (continuous_norm.tendsto z).eventually (gt_mem_nhds hz)
  exact this.mono fun x hx => gluedGauge_of_norm_lt hx

lemma gluedGauge_eventuallyEq_of_lt_norm (hR : 0 ≤ R) (hgi : IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (R + 3)) gi)
    (hkg : ∀ z ∈ closedExterior (R + 1) ∩ ball 0 (R + 3 / 2), k z = go z * star (gi z)) {z : ℂ}
    (hz : R + 1 < ‖z‖) : gluedGauge R k gi go =ᶠ[𝓝 z] go := by
  have : ∀ᶠ x in 𝓝 z, R + 1 < ‖x‖ := (continuous_norm.tendsto z).eventually (lt_mem_nhds hz)
  exact this.mono fun x hx => gluedGauge_of_lt_norm hR hgi hkg hx

lemma isSmoothUnitaryGauge_gluedGauge (hR : 0 ≤ R) (hgi : IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (R + 3)) gi) (hgo : IsSmoothUnitaryGauge (openExterior R) go)
    (hk : IsSmoothUnitaryGauge (ball 0 (R + 3 / 2)) k)
    (hkg : ∀ z ∈ closedExterior (R + 1) ∩ ball 0 (R + 3 / 2), k z = go z * star (gi z)) :
    IsSmoothUnitaryGauge puncturedPlane (gluedGauge R k gi go) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 := mem_puncturedPlane_iff.1 hz
    apply ContDiffAt.contDiffWithinAt
    rcases lt_or_ge ‖z‖ (R + 3 / 2) with h | h
    · have hb : z ∈ ball (0 : ℂ) (R + 3 / 2) := by rw [mem_ball, dist_zero_right]; exact h
      have h1 : ContDiffAt ℝ ∞ k z := hk.contDiffOn.contDiffAt ((isOpen_ball_zero _).mem_nhds hb)
      have h2 : ContDiffAt ℝ ∞ gi z := hgi.contDiffOn.contDiffAt
        ((isOpen_puncturedPlane.inter (isOpen_ball_zero _)).mem_nhds ⟨hz, by rw [mem_ball, dist_zero_right]; linarith⟩)
      exact (h1.mul h2).congr_of_eventuallyEq (gluedGauge_eventuallyEq_of_norm_lt h)
    · have hb : z ∈ openExterior R := by simp only [openExterior, Set.mem_setOf_eq]; linarith
      have h1 : ContDiffAt ℝ ∞ go z := hgo.contDiffOn.contDiffAt ((isOpen_openExterior R).mem_nhds hb)
      exact h1.congr_of_eventuallyEq (gluedGauge_eventuallyEq_of_lt_norm hR hgi hkg (by linarith))
  · have hz0 := mem_puncturedPlane_iff.1 hz
    rcases lt_or_ge ‖z‖ (R + 3 / 2) with h | h
    · rw [gluedGauge_of_norm_lt h]
      exact mul_mem (hk.mem_unitary z (by rw [mem_ball, dist_zero_right]; exact h))
        (hgi.mem_unitary z ⟨hz, by rw [mem_ball, dist_zero_right]; linarith⟩)
    · rw [gluedGauge_of_lt_norm hR hgi hkg (by linarith)]
      exact hgo.mem_unitary z (by simp only [openExterior, Set.mem_setOf_eq]; linarith)

lemma gluedGauge_mul_imaginaryUnitGauge (hR : 0 ≤ R) (hgie : IsNegationEquivariantOn (puncturedPlane ∩ ball 0 (R + 3)) gi) (hgoe : IsNegationEquivariantOn (openExterior R) go)
    (hke : IsNegationEquivariantOn (ball 0 (R + 3 / 2)) k) :
    ∀ z ∈ puncturedPlane, gluedGauge R k gi go z * imaginaryUnitGauge = imaginaryUnitGauge * gluedGauge R k gi go (-z) := by
  intro z hz
  unfold gluedGauge
  rw [norm_neg]
  split_ifs with h
  · have hb : z ∈ ball (0 : ℂ) (R + 3 / 2) := by rw [mem_ball, dist_zero_right]; exact h
    have h1 := hke z hb
    have h2 := hgie z ⟨hz, by rw [mem_ball, dist_zero_right]; linarith⟩
    rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  · exact hgoe z (by simp only [openExterior, Set.mem_setOf_eq]; linarith)
end

end GaugeGluing
end MonopoleEquations
