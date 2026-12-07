import MonopoleEquations.ThinTubeGluing.NormalSliceGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeNormalForm

theorem norm_threeHalvesPow [Fact CoverCoordinateDeckProperties] (v : ℂ) : ‖threeHalvesPow v‖ = ‖v‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have := (h6 (ofCoords v 0 0)).1; rwa [threeHalvesRadius, complexCoord_ofCoords] at this
theorem threeHalvesRadius_eq_norm_pow [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : threeHalvesRadius x = ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) := norm_threeHalvesPow _
theorem logConformalFactor_unit_mul [Fact CoverCoordinateDeckProperties] {w : ℂ} (hw : ‖w‖ = 1) (u : ℂ) : branchedCoverMetric.logConformalFactor (w * u) = branchedCoverMetric.logConformalFactor u := by
  have hn : ‖w * u‖ = ‖u‖ := by rw [norm_mul, hw, one_mul]
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h0 : (w * u = 0) ↔ (u = 0) := by simp [hw0]
  have hz : ‖threeHalvesPow (w * u)‖ = ‖threeHalvesPow u‖ := by rw [norm_threeHalvesPow, norm_threeHalvesPow, hn]
  simp only [branchedCoverMetric, radialCutoff, hz, hn, h0]
theorem frameScales_zero_unit_mul [Fact CoverCoordinateDeckProperties] {w : ℂ} (hw : ‖w‖ = 1) (u : ℂ) : branchedCoverMetric.frameScales (w * u) 0 = branchedCoverMetric.frameScales u 0 := by
  rw [frameScales_zero, frameScales_zero, logConformalFactor_unit_mul hw]
theorem ofCoords_unit_mul_mem_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {w : ℂ} (hw : ‖w‖ = 1) {u : ℂ} {δ μ : ℝ} (δ' μ' : ℝ)
    (h : ofCoords u δ μ ∈ tube ρ) : ofCoords (w * u) δ' μ' ∈ tube ρ := by
  show threeHalvesRadius _ < ρ
  rw [threeHalvesRadius_eq_norm_pow, complexCoord_ofCoords, norm_mul, hw, one_mul, ← complexCoord_ofCoords u δ μ, ← threeHalvesRadius_eq_norm_pow]; exact h
theorem ofCoords_real_mul_mem_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {u : ℂ} {δ μ : ℝ} (h : ofCoords u δ μ ∈ tube ρ) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ofCoords (↑t * u) δ μ ∈ tube ρ := by
  have := ofCoords_zero_add_smul_mem_tube h h0 h1; rwa [complexCoord_ofCoords, ofCoords_apply_one, ofCoords_apply_three, ← ofCoords_ofReal_mul] at this
theorem orthonormalFrame_isSmoothOn [Fact CoverCoordinateDeckProperties] {U : Set RealFourSpace} (hU : IsOpen U) : branchedCoverMetric.orthonormalFrame.IsSmoothOn U := by
  obtain ⟨c1, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact c1.mono hU (subset_univ _)

theorem hasDerivAt_gauge_along_ray [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {A : GaugePotential 2 2} {G : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsSmoothUnitaryOn G (tube ρ))
    (hA : ContDiffOn ℝ ∞ A (tube ρ)) (hR : IsRadialOnTube ρ (gaugeTransform branchedCoverMetric.orthonormalFrame G A)) {u : ℂ} {δ μ t : ℝ}
    (hy : ofCoords (↑t * u) δ μ ∈ tube ρ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => G (ofCoords (↑s * u) δ μ))
      ((branchedCoverMetric.frameScales (↑t * u) 0)⁻¹ • (G (ofCoords (↑t * u) δ μ) *
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (u.re • A (ofCoords (↑t * u) δ μ) 0 + u.im • A (ofCoords (↑t * u) δ μ) 2))) t := by
  set y := ofCoords (↑t * u) δ μ with hydef
  have hl : HasDerivAt (fun s : ℝ => ofCoords (↑s * u) δ μ) (complexEmbedding u) t := by
    have : (fun s : ℝ => ofCoords (↑s * u) δ μ) = fun s => ofCoords 0 δ μ + s • complexEmbedding u := funext fun s => ofCoords_ofReal_mul s u δ μ
    rw [this]; simpa using ((hasDerivAt_id t).smul_const (complexEmbedding u)).const_add (ofCoords 0 δ μ)
  have hGd : DifferentiableAt ℝ G y :=
    (hG.contDiffOn.contDiffAt ((isOpen_tube ρ).mem_nhds hy)).differentiableAt (by simp)
  have h1 := hGd.hasFDerivAt.comp_hasDerivAt t hl
  refine HasDerivAt.congr_deriv h1 ?_
  have hgc := ((Fact.out : CurvatureGaugeCovariant) 2 2 branchedCoverMetric.orthonormalFrame (tube ρ) A G (orthonormalFrame_isSmoothOn (isOpen_tube ρ)) hA hG).2.2.1 y hy
  have hd : ∀ i, fderiv ℝ G y (EuclideanSpace.single i 1) = (branchedCoverMetric.frameScales (planeComplexCoord y) i)⁻¹ • branchedCoverMetric.orthonormalFrame.directionalDeriv i G y := by
    intro i; rw [orthonormalFrame_directionalDeriv, smul_smul, inv_mul_cancel₀ (frameScales_pos _ _).ne', one_smul]; rfl
  have hrad := hR y hy
  have hrad' : u.re • gaugeTransform branchedCoverMetric.orthonormalFrame G A y 0 + u.im • gaugeTransform branchedCoverMetric.orthonormalFrame G A y 2 = 0 := by
    rw [hydef, ofCoords_apply_zero, ofCoords_apply_two, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_smul, mul_smul, ← smul_add] at hrad
    exact (smul_eq_zero.1 hrad).resolve_left ht
  have hz : u.re • InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform branchedCoverMetric.orthonormalFrame G A y 0) + u.im • InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform branchedCoverMetric.orthonormalFrame G A y 2) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, hrad', map_zero]
  rw [complexEmbedding_eq, map_add, map_smul, map_smul, hd, hd, hgc, hgc, frameScales_two, hydef, complexCoord_ofCoords]
  rw [show InfinitesimalGaugeAlgebra.toGaugeAlgebra (u.re • A y 0 + u.im • A y 2) = u.re • InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y 0) + u.im • InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y 2) by
    rw [map_add, map_smul, map_smul]]
  have e : G y * (u.re • InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y 0) + u.im • InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y 2)) =
      G y * (u.re • InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y 0) + u.im • InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y 2)) -
        (u.re • InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform branchedCoverMetric.orthonormalFrame G A y 0) + u.im • InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform branchedCoverMetric.orthonormalFrame G A y 2)) * G y := by
    rw [hz, zero_mul, sub_zero]
  rw [e]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
  module

def mulTranslateMap (w : ℂ) (a b : ℝ) (y : RealFourSpace) : RealFourSpace := ofCoords (w * planeComplexCoord y) (y 1 + a) (y 3 + b)
theorem mulTranslateMap_ofCoords (w u : ℂ) (δ μ a b : ℝ) : mulTranslateMap w a b (ofCoords u δ μ) = ofCoords (w * u) (δ + a) (μ + b) := by
  simp only [mulTranslateMap, complexCoord_ofCoords, ofCoords_apply_one, ofCoords_apply_three]
theorem mulTranslateMap_mem_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (a b : ℝ) {y : RealFourSpace} (hy : y ∈ tube ρ) :
    mulTranslateMap w a b y ∈ tube ρ :=
  ofCoords_unit_mul_mem_tube hw (y 1 + a) (y 3 + b) (show ofCoords (planeComplexCoord y) (y 1) (y 3) ∈ tube ρ by rwa [ofCoords_complexCoord])

theorem gauge_mul_star_mulTranslateMap_eq_axis [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {A : GaugePotential 2 2} {G : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsSmoothUnitaryOn G (tube ρ))
    (hA : ContDiffOn ℝ ∞ A (tube ρ)) (hR : IsRadialOnTube ρ (gaugeTransform branchedCoverMetric.orthonormalFrame G A)) {h' : GaugeAmbientAlgebra 2 2}
    (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) {α a b : ℝ} {w : ℂ} (hw : w = Complex.exp (↑α * Complex.I))
    (hrel : ∀ y ∈ tube ρ, A y 0 = InfinitesimalGaugeAlgebra.adjointAction h' (Real.cos α • A (mulTranslateMap w a b y) 0 + Real.sin α • A (mulTranslateMap w a b y) 2) ∧
      A y 2 = InfinitesimalGaugeAlgebra.adjointAction h' (-Real.sin α • A (mulTranslateMap w a b y) 0 + Real.cos α • A (mulTranslateMap w a b y) 2))
    {x : RealFourSpace} (hx : x ∈ tube ρ) :
    G x * h' * star (G (mulTranslateMap w a b x)) = G (ofCoords 0 (x 1) (x 3)) * h' * star (G (mulTranslateMap w a b (ofCoords 0 (x 1) (x 3)))) := by
  have hwn : ‖w‖ = 1 := by rw [hw, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨u, δ, μ, rfl⟩ : ∃ u δ μ, x = ofCoords u δ μ := ⟨planeComplexCoord x, x 1, x 3, (ofCoords_complexCoord x).symm⟩
  rw [ofCoords_apply_one, ofCoords_apply_three]
  have hx'' : ofCoords (w * u) (δ + a) (μ + b) ∈ tube ρ := ofCoords_unit_mul_mem_tube hwn _ _ hx
  set Ψ : ℝ → GaugeAmbientAlgebra 2 2 := fun t => G (ofCoords (↑t * u) δ μ) * h' * star (G (ofCoords (↑t * (w * u)) (δ + a) (μ + b)))
    with hΨ
  have hΨ1 : Ψ 1 = G (ofCoords u δ μ) * h' * star (G (mulTranslateMap w a b (ofCoords u δ μ))) := by
    simp only [hΨ, Complex.ofReal_one, one_mul, mulTranslateMap_ofCoords]
  have hΨ0 : Ψ 0 = G (ofCoords 0 δ μ) * h' * star (G (mulTranslateMap w a b (ofCoords 0 δ μ))) := by
    simp only [hΨ, Complex.ofReal_zero, zero_mul, mulTranslateMap_ofCoords, mul_zero]
  have hder : ∀ t, 0 < t → t ≤ 1 → HasDerivAt Ψ 0 t := by
    intro t ht0 ht1
    have hy := ofCoords_real_mul_mem_tube hx ht0.le ht1
    have hy' := ofCoords_real_mul_mem_tube hx'' ht0.le ht1
    have d1 := hasDerivAt_gauge_along_ray hG hA hR hy ht0.ne'
    have d2 := hasDerivAt_gauge_along_ray hG hA hR hy' ht0.ne'
    refine HasDerivAt.congr_deriv ((d1.mul_const h').mul d2.star) ?_
    set y := ofCoords (↑t * u) δ μ
    set y' := ofCoords (↑t * (w * u)) (δ + a) (μ + b)
    have hTy : mulTranslateMap w a b y = y' := by simp only [y, y', mulTranslateMap_ofCoords]; congr 1; ring
    have hs : branchedCoverMetric.frameScales (↑t * (w * u)) 0 = branchedCoverMetric.frameScales (↑t * u) 0 := by
      rw [show (↑t * (w * u) : ℂ) = w * (↑t * u) by ring, frameScales_zero_unit_mul hwn]
    have hD : u.re • A y 0 + u.im • A y 2 = InfinitesimalGaugeAlgebra.adjointAction h' ((w * u).re • A y' 0 + (w * u).im • A y' 2) := by
      obtain ⟨r0, r2⟩ := hrel y hy
      rw [hTy] at r0 r2
      rw [r0, r2, ← map_smul, ← map_smul, ← map_add]
      congr 1
      rw [hw]
      simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      module
    rw [hD, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hs]
    set X := InfinitesimalGaugeAlgebra.toGaugeAlgebra ((w * u).re • A y' 0 + (w * u).im • A y' 2)
    have hX : star X = -X := InfinitesimalGaugeAlgebra.star_toGaugeAlgebra _
    have hh : ∀ Z : GaugeAmbientAlgebra 2 2, star h' * (h' * Z) = Z := fun Z => by
      rw [← mul_assoc, (Unitary.mem_iff.1 hh').1, one_mul]
    have hst : star ((branchedCoverMetric.frameScales (↑t * u) 0)⁻¹) = (branchedCoverMetric.frameScales (↑t * u) 0)⁻¹ := star_trivial _
    rw [star_smul, star_mul, hX, hst]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, smul_neg, hh]
    abel
  have hray : ∀ (v : ℂ) (d m : ℝ), Continuous fun t : ℝ => ofCoords (↑t * v) d m := fun v d m => by
    have : (fun t : ℝ => ofCoords (↑t * v) d m) = fun t => ofCoords 0 d m + t • complexEmbedding v := funext fun t => ofCoords_ofReal_mul t v d m
    rw [this]; fun_prop
  have hc : ContinuousOn Ψ (Icc 0 1) := by
    have c1 : ContinuousOn (fun t : ℝ => G (ofCoords (↑t * u) δ μ)) (Icc 0 1) :=
      hG.contDiffOn.continuousOn.comp (hray u δ μ).continuousOn fun t ht => ofCoords_real_mul_mem_tube hx ht.1 ht.2
    have c2 : ContinuousOn (fun t : ℝ => G (ofCoords (↑t * (w * u)) (δ + a) (μ + b))) (Icc 0 1) :=
      hG.contDiffOn.continuousOn.comp (hray _ _ _).continuousOn fun t ht => ofCoords_real_mul_mem_tube hx'' ht.1 ht.2
    exact (c1.mul continuousOn_const).mul c2.star
  have hconst : ∀ ε ∈ Ioo (0 : ℝ) 1, Ψ ε = Ψ 1 := by
    intro ε hε
    have := constant_of_has_deriv_right_zero (hc.mono (Icc_subset_Icc hε.1.le le_rfl))
      (fun t ht => (hder t (hε.1.trans_le ht.1) ht.2.le).hasDerivWithinAt) 1 ⟨hε.2.le, le_rfl⟩
    exact this.symm
  have hlim : Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact ((hc 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).tendsto
  have hlim' : Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hconst ε hε).symm
  rw [← hΨ1, ← hΨ0]
  exact (tendsto_nhds_unique hlim hlim').symm

end TubeNormalForm
end MonopoleEquations
