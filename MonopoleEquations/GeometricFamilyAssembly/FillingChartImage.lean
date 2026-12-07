import MonopoleEquations.GeometricFamilyAssembly.ChartFrameSmoothness
open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedChartAtlas
open MonopoleEquations.BubbleGluing
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ}

theorem quotientMap_involution (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (x : 𝔞.modelSpace) (hx : 𝔞.quotientModel.tubularInvolution.involution x ≠ x) :
    𝔞.quotientFilling.quotientMap (𝔞.quotientModel.tubularInvolution.involution x) = 𝔞.quotientFilling.quotientMap x := by
  have hτ : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.tubularInvolution.involution x) ≠ 𝔞.quotientModel.tubularInvolution.involution x := by rw [𝔞.quotientModel.tubularInvolution.involution_involution]; exact fun h => hx h.symm
  exact ((𝔞.quotientFilling.quotientMap_eq_iff x _ hx hτ).2 (Or.inr rfl)).symm

theorem involution_ne_and_quotientMap_eq_of_eq_or_eq (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) {x y : 𝔞.modelSpace} (hx : 𝔞.quotientModel.tubularInvolution.involution x ≠ x)
    (h : y = x ∨ y = 𝔞.quotientModel.tubularInvolution.involution x) : 𝔞.quotientModel.tubularInvolution.involution y ≠ y ∧ 𝔞.quotientFilling.quotientMap y = 𝔞.quotientFilling.quotientMap x := by
  rcases h with rfl | rfl
  · exact ⟨hx, rfl⟩
  · refine ⟨?_, quotientMap_involution 𝔞 x hx⟩
    rw [𝔞.quotientModel.tubularInvolution.involution_involution]; exact fun h => hx h.symm

theorem involution_tube_ne (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (t : CircleProdCircle) (z : ℂ) (hz : z ≠ 0) (h1 : ‖z‖ < 1) :
    𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.tubularInvolution.tube (t, z)) ≠ 𝔞.quotientModel.tubularInvolution.tube (t, z) := by
  intro h
  obtain ⟨t0, ht0⟩ := (𝔞.quotientModel.tubularInvolution.involution_eq_self_iff _).1 h
  have := 𝔞.quotientModel.tubularInvolution.tube_injOn (⟨mem_univ _, mem_ball_self one_pos⟩ : ((t0, (0 : ℂ)) : CircleProdCircle × ℂ) ∈ univ ×ˢ ball 0 1)
    (⟨mem_univ _, mem_ball_zero_iff.2 h1⟩ : ((t, z) : CircleProdCircle × ℂ) ∈ univ ×ˢ ball 0 1) ht0
  exact hz (congrArg Prod.snd this).symm

theorem evenCoordsToComplex_negPlaneInvolution (y : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.negPlaneInvolution y) = -TubeModelGeometry.evenCoordsToComplex y := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.negPlaneInvolution]

theorem evenCoordsToComplex_angleShift (a b : ℝ) (y : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.angleShift a b y) = TubeModelGeometry.evenCoordsToComplex y := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.angleShift]

theorem abs_apply_zero_le_evenCoordsNorm (y : RealFourSpace) : |y 0| ≤ evenCoordsNorm y := Complex.abs_re_le_norm (TubeModelGeometry.evenCoordsToComplex y)
theorem abs_apply_two_le_evenCoordsNorm (y : RealFourSpace) : |y 2| ≤ evenCoordsNorm y := Complex.abs_im_le_norm (TubeModelGeometry.evenCoordsToComplex y)

theorem invTubeRadius_eq : TubeModelGeometry.invTubeRadius = 1 / 1000 := rfl

theorem mem_prongChartDomain_of_evenCoordsNorm_le (y : RealFourSpace) (h : evenCoordsNorm y ≤ TubeModelGeometry.invTubeRadius / 2) (h2 : 0 ≤ y 2) : y ∈ prongChartDomain := by
  have a0 := abs_apply_zero_le_evenCoordsNorm y
  have a2 := abs_apply_two_le_evenCoordsNorm y
  rw [invTubeRadius_eq] at h
  refine ⟨by linarith, ?_, ?_⟩
  · rw [invTubeRadius_eq]; linarith
  · have := le_abs_self (y 2); linarith

theorem exists_chartMap_filling_eq_solidTorusMap [Fact SameImageCriteria] [Fact TubeModelGeometry.TubeAndFillingCharts] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData)
    (t : CircleProdCircle) (v : ℂ) (hv : v ≠ 0) (hv4 : ‖v‖ ≤ 1 / 4) :
    ∃ y ∈ prongChartDomain, TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧ evenCoordsNorm y ≤ TubeModelGeometry.invTubeRadius / 2 ∧ 𝔞.chartMap .filling y = 𝔞.quotientFilling.solidTorusMap (t, v) := by
  obtain ⟨-, -, -, -, P5, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  obtain ⟨-, hsurj, htau, -⟩ := (Fact.out : TubeModelGeometry.TubeAndFillingCharts)
  obtain ⟨w, hw⟩ : ∃ w, w = fillingGluingMap simplyConnectedFillingMatrix (t, v) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w.2 (by norm_num : 0 < 2)
  have hn : ‖w.2‖ = ‖v‖ := by simp [hw, fillingGluingMap, Circle.norm_coe]
  have hzn : ‖z‖ ^ 2 = ‖v‖ := by rw [← norm_pow, hz, hn]
  have hz0 : z ≠ 0 := by
    rintro rfl; apply hv; rw [← norm_eq_zero, ← hzn]; simp
  have hzl : ‖z‖ ≤ 1 / 2 := by nlinarith [norm_nonneg z]
  have hz1 : ‖z‖ < 1 := by linarith
  have hb : 𝔞.quotientFilling.solidTorusMap (t, v) = 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.tubularInvolution.tube (w.1, z)) :=
    𝔞.quotientFilling.solidTorusMap_eq_quotientMap_tube t v w.1 z hv (by linarith) (by rw [← hw]; exact Prod.ext rfl hz.symm)
  obtain ⟨y0, hy0, -, -⟩ := hsurj (w.1, z)
  have hr : (0 : ℝ) < TubeModelGeometry.invTubeRadius := by norm_num [TubeModelGeometry.invTubeRadius]
  have hr0 : evenCoordsNorm y0 = TubeModelGeometry.invTubeRadius * ‖z‖ := by
    have h := (htau y0).2.2
    rw [hy0] at h
    simp only at h
    unfold evenCoordsNorm; rw [h]; field_simp
  have hpz0 : TubeModelGeometry.evenCoordsToComplex y0 ≠ 0 := by
    intro h0
    have : evenCoordsNorm y0 = 0 := by simp [evenCoordsNorm, h0]
    rw [hr0] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact hz0 (norm_eq_zero.1 h)
  have hrr : evenCoordsNorm y0 ≤ TubeModelGeometry.invTubeRadius / 2 := by rw [hr0]; nlinarith
  have hlt : evenCoordsNorm y0 < TubeModelGeometry.invTubeRadius := by linarith
  by_cases h2 : 0 ≤ y0 2
  · refine ⟨y0, mem_prongChartDomain_of_evenCoordsNorm_le y0 hrr h2, hpz0, hrr, ?_⟩
    show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.extendedCoverMap (expChart (𝔞.extendedCollar.collarChart y0))) = _
    rw [← P5 y0 hlt, hy0, hb]
  · have hy1 : TubeModelGeometry.adaptedChartMap (TubeModelGeometry.negPlaneInvolution y0) = (w.1, -z) := by rw [(htau y0).1, hy0]
    have hrr' : evenCoordsNorm (TubeModelGeometry.negPlaneInvolution y0) = evenCoordsNorm y0 := by simp [evenCoordsNorm, evenCoordsToComplex_negPlaneInvolution]
    have h2' : 0 ≤ (TubeModelGeometry.negPlaneInvolution y0) 2 := by simp [TubeModelGeometry.negPlaneInvolution]; linarith
    refine ⟨TubeModelGeometry.negPlaneInvolution y0, mem_prongChartDomain_of_evenCoordsNorm_le _ (hrr' ▸ hrr) h2', ?_, hrr' ▸ hrr, ?_⟩
    · rw [evenCoordsToComplex_negPlaneInvolution]; exact neg_ne_zero.2 hpz0
    · show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.extendedCoverMap (expChart (𝔞.extendedCollar.collarChart (TubeModelGeometry.negPlaneInvolution y0)))) = _
      rw [← P5 _ (hrr' ▸ hlt), hy1, ← 𝔞.quotientModel.tubularInvolution.involution_tube_eq_tube_neg _ _ hz1, quotientMap_involution 𝔞 _ (involution_tube_ne 𝔞 _ _ hz0 hz1), hb]

theorem isOpen_complementImageClosedBall (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) : IsOpen 𝔞.complementImageClosedBall := by
  apply isOpen_compl_iff.2
  apply IsCompact.isClosed
  refine IsCompact.image_of_continuousOn (isCompact_univ.prod (isCompact_closedBall 0 (1 / 4))) ?_
  intro p hp
  have h4 : ‖p.2‖ < 1 := by have := mem_closedBall_zero_iff.1 hp.2; linarith
  exact (𝔞.quotientFilling.solidTorusMap_isLocalDiffeomorphAt p.1 p.2 h4).contMDiffAt.continuousAt.continuousWithinAt

theorem norm_fillingChartMap_snd [Fact TubeModelGeometry.TubeAndFillingCharts] (y : RealFourSpace) : ‖(TubeModelGeometry.fillingChartMap (-1) y).2‖ = ‖TubeModelGeometry.evenCoordsToComplex y‖ / (4 * TubeModelGeometry.invTubeRadius ^ 2) := by
  obtain ⟨-, -, -, -, -, hK⟩ := (Fact.out : TubeModelGeometry.TubeAndFillingCharts)
  exact (hK (-1) (Or.inr rfl)).2.2.2.1 y

theorem chartMap_centralRegion_notMem_complementImageClosedBall [Fact TubeModelGeometry.TubeAndFillingCharts] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (u : RealFourSpace) (hu : u ∈ 𝔞.chartDomain .centralRegion) :
    𝔞.chartMap .centralRegion u ∉ 𝔞.complementImageClosedBall := by
  intro h
  apply h
  refine ⟨TubeModelGeometry.fillingChartMap (-1) u, ⟨mem_univ _, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_fillingChartMap_snd]
  have hu' : ‖TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius ^ 2 := hu
  have hr : (0 : ℝ) < TubeModelGeometry.invTubeRadius ^ 2 := by norm_num [TubeModelGeometry.invTubeRadius]
  rw [div_le_iff₀ (by positivity)]; linarith

theorem exists_chartMap_eq_of_notMem_complementImageClosedBall [Fact SameImageCriteria] [Fact TubeModelGeometry.TubeAndFillingCharts] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData)
    (p : 𝔞.filledSpace) (hp : p ∉ 𝔞.complementImageClosedBall) : (∃ u ∈ 𝔞.chartDomain .centralRegion, 𝔞.chartMap .centralRegion u = p) ∨
      ∃ u ∈ 𝔞.chartDomain .filling, evenCoordsNorm u ≤ TubeModelGeometry.invTubeRadius / 2 ∧ 𝔞.chartMap .filling u = p := by
  have hp' : p ∈ 𝔞.quotientFilling.solidTorusMap '' (univ ×ˢ closedBall 0 (1 / 4)) := not_not.1 hp
  obtain ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩ := hp'
  have hv4 : ‖v‖ ≤ 1 / 4 := mem_closedBall_zero_iff.1 hv
  by_cases h0 : v = 0
  · subst h0; left
    obtain ⟨-, -, -, -, -, hK⟩ := (Fact.out : TubeModelGeometry.TubeAndFillingCharts)
    obtain ⟨-, -, hs, -⟩ := hK (-1) (Or.inr rfl)
    obtain ⟨y, hy, -, -⟩ := hs (t, 0)
    refine ⟨y, ?_, by show 𝔞.quotientFilling.solidTorusMap (TubeModelGeometry.fillingChartMap (-1) y) = _; rw [hy]⟩
    have h1 := norm_fillingChartMap_snd y
    rw [hy] at h1
    have h2 : ‖TubeModelGeometry.evenCoordsToComplex y‖ / (4 * TubeModelGeometry.invTubeRadius ^ 2) = 0 := by rw [← h1]; simp
    have h3 : ‖TubeModelGeometry.evenCoordsToComplex y‖ = 0 := by
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · norm_num [TubeModelGeometry.invTubeRadius] at h
    show ‖TubeModelGeometry.evenCoordsToComplex y‖ < TubeModelGeometry.invTubeRadius ^ 2
    rw [h3]; norm_num [TubeModelGeometry.invTubeRadius]
  · right
    obtain ⟨y, hTP, hpz, hrr, he⟩ := exists_chartMap_filling_eq_solidTorusMap 𝔞 hU t v h0 hv4
    exact ⟨y, ⟨hTP, hpz⟩, hrr, he⟩

end MonopoleEquations.GluedChartAtlas
