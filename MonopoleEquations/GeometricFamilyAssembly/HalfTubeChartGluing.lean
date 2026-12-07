import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace HalfTubeChartGluing
open BubbleGluing

lemma abs_apply_zero_le_evenCoordsNorm (y : RealFourSpace) : |y 0| ≤ evenCoordsNorm y := Complex.abs_re_le_norm (TubeModelGeometry.evenCoordsToComplex y)
lemma abs_apply_two_le_evenCoordsNorm (y : RealFourSpace) : |y 2| ≤ evenCoordsNorm y := Complex.abs_im_le_norm (TubeModelGeometry.evenCoordsToComplex y)
lemma evenCoordsNorm_le_abs_add_abs (y : RealFourSpace) : evenCoordsNorm y ≤ |y 0| + |y 2| := Complex.norm_le_abs_re_add_abs_im (TubeModelGeometry.evenCoordsToComplex y)
lemma evenCoordsNorm_nonneg (y : RealFourSpace) : 0 ≤ evenCoordsNorm y := norm_nonneg _
lemma invTubeRadius_pos : 0 < TubeModelGeometry.invTubeRadius := by norm_num [TubeModelGeometry.invTubeRadius]

lemma mem_prongChartDomain_of_lt {y : RealFourSpace} (h2 : -(TubeModelGeometry.invTubeRadius / 2) < y 2) (hr : evenCoordsNorm y < 10) : y ∈ prongChartDomain :=
  ⟨(abs_apply_zero_le_evenCoordsNorm y).trans_lt hr, h2, (le_abs_self _).trans_lt ((abs_apply_two_le_evenCoordsNorm y).trans_lt hr)⟩

lemma evenCoordsNorm_lt_of_mem_prongChartDomain {y : RealFourSpace} (h : y ∈ prongChartDomain) : evenCoordsNorm y < 20 := by
  obtain ⟨h1, h2, h3⟩ := h
  have : |y 2| < 10 := abs_lt.2 ⟨by norm_num [TubeModelGeometry.invTubeRadius] at h2 ⊢; linarith, h3⟩
  linarith [evenCoordsNorm_le_abs_add_abs y]

lemma isOpen_prongChartDomain : IsOpen prongChartDomain := by
  have c0 : Continuous fun x : RealFourSpace => x 0 := by fun_prop
  have c2 : Continuous fun x : RealFourSpace => x 2 := by fun_prop
  exact (isOpen_lt (continuous_abs.comp c0) continuous_const).inter
    ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const))

lemma evenCoordsToComplex_eq : TubeModelGeometry.evenCoordsToComplex = fun x : RealFourSpace => (x 0 : ℂ) + (x 2 : ℂ) * Complex.I := by
  funext x; apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex]

lemma continuous_evenCoordsToComplex : Continuous TubeModelGeometry.evenCoordsToComplex := by rw [evenCoordsToComplex_eq]; fun_prop

lemma isOpen_halfPuncturedTubeDomain (N : ℝ) : IsOpen (TubeModelGeometry.halfPuncturedTubeDomain N) := by
  have c2 : Continuous fun x : RealFourSpace => x 2 := by fun_prop
  exact (isOpen_ne_fun continuous_evenCoordsToComplex continuous_const).inter
    ((isOpen_lt (continuous_norm.comp continuous_evenCoordsToComplex) continuous_const).inter (isOpen_lt continuous_const c2))

lemma mem_tube_of_mem_halfPuncturedTubeDomain {N : ℝ} {y : RealFourSpace} (h : y ∈ TubeModelGeometry.halfPuncturedTubeDomain N) : y ∈ BubbleGluing.truncatedSlab N :=
  ⟨(abs_apply_zero_le_evenCoordsNorm y).trans_lt h.2.1, h.2.2, (le_abs_self _).trans_lt ((abs_apply_two_le_evenCoordsNorm y).trans_lt h.2.1)⟩

lemma isSmoothOn_of_subset {e : Frame} {U W : Set RealFourSpace} (h : e.IsSmoothOn U) (hW : IsOpen W) (hs : W ⊆ U) :
    e.IsSmoothOn W :=
  ⟨hW, h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

lemma isDeckRelated_trans {g : GluingData} {x y z : RealFourSpace} (h1 : IsDeckRelated g x y) (h2 : IsDeckRelated g y z) : IsDeckRelated g x z := by
  obtain ⟨j, k, m, h⟩ := h1
  obtain ⟨j', k', m', h'⟩ := h2
  refine ⟨j + j', k + k', m + m', ?_⟩
  rw [h', h]
  refine Prod.ext ?_ ?_
  · simp only; push_cast; ring
  · simp only [GluingData.torusLattice]; push_cast; ring

lemma isDeckOrFoldRelated_trans_isDeckRelated {g : GluingData} {x y z : RealFourSpace} (h1 : IsDeckOrFoldRelated g x y) (h2 : IsDeckRelated g y z) : IsDeckOrFoldRelated g x z := by
  rcases h1 with h | ⟨x'', hf, hd⟩
  · exact Or.inl (isDeckRelated_trans h h2)
  · exact Or.inr ⟨x'', hf, isDeckRelated_trans hd h2⟩

lemma branchedCoverMap_eq_iff [Fact TubeModelGeometry.TubeAndFillingCharts] (x x' : RealFourSpace) : TubeModelGeometry.branchedCoverMap x = TubeModelGeometry.branchedCoverMap x' ↔ ∃ a b : ℤ,
    x' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) x ∨ x' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution x) := by
  have H : TubeModelGeometry.TubeAndFillingCharts := Fact.out
  rw [H.2.2.2.2.1 x x', eq_comm (a := TubeModelGeometry.adaptedChartMap x'), eq_comm (a := TubeModelGeometry.adaptedChartMap x'), H.2.2.2.1,
    H.2.2.2.1]
  constructor
  · rintro (⟨a, b, h⟩ | ⟨a, b, h⟩)
    exacts [⟨a, b, Or.inl h⟩, ⟨a, b, Or.inr h⟩]
  · rintro ⟨a, b, h | h⟩
    exacts [Or.inl ⟨a, b, h⟩, Or.inr ⟨a, b, h⟩]

section
variable {c : ConstantChoice} {g : GluingData} {X : ExtendedCollar g} {C₀ C R η : ℝ} {G : CollarGeometry c g X C₀ C R η} {θ : ℝ}

lemma collarEndProfile_eq_of_nonneg_of_le (E : CollarEndChart G θ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ θ⁻¹ + 15) : E.levelProfile r = G.prongLevel := by
  have a := E.levelProfile_monotone h1
  have b := E.levelProfile_monotone h0
  rw [E.levelProfile_values.1] at a
  rw [E.levelProfile_values.2.1] at b
  exact le_antisymm a b

lemma twenty_le_innerRadius_and_thirty_le_outerRadius (E : CollarEndChart G θ) (hθ : 0 < θ) : 20 ≤ E.innerRadius ∧ 30 ≤ E.outerRadius := by
  have := inv_pos.2 hθ
  have := E.radii_large
  constructor <;> linarith
end

section
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η) {θ : ℝ} (E : CollarEndChart 𝔞.collarGeometry θ)

def MemChartDomainOrProngImage (x : RealFourSpace) : Prop := x ∈ 𝔞.collarGeometry.chartDomain ∨ ∃ y ∈ prongChartDomain, TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧ x = 𝔞.extendedCollar.collarChart y

lemma memChartDomainOrProngImage_chart {y : RealFourSpace} (hy : y ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) : MemChartDomainOrProngImage 𝔞 (E.chart y) := by
  by_cases h : 3 < evenCoordsNorm y
  · exact Or.inl (E.carriesFrameFunctionAt_of_three_lt y (mem_tube_of_mem_halfPuncturedTubeDomain hy) h).1
  · push Not at h
    have hT : y ∈ prongChartDomain := mem_prongChartDomain_of_lt hy.2.2 (by linarith)
    exact Or.inr ⟨y, hT, hy.1, E.chart_eq_collarChart y hT⟩

lemma expChartPoint_eq_iff [Fact SameImageCriteria] (hU : ModelFrameRegionProperties c 𝔞.gluingData) {x x' : RealFourSpace} (hx : MemChartDomainOrProngImage 𝔞 x) (hx' : MemChartDomainOrProngImage 𝔞 x') :
    𝔞.expChartPoint x = 𝔞.expChartPoint x' ↔ IsDeckOrFoldRelated 𝔞.gluingData x x' := by
  have P := ((Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU).2.2.1
  obtain ⟨hz', hτ', -⟩ := P x' hx'
  obtain ⟨-, -, h⟩ := P x hx
  exact ⟨(h x' hz').2 hτ', (h x' hz').1⟩

lemma isDeckOrFoldRelated_chart_iff {x x' : RealFourSpace} (hx : x ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) (hx' : x' ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) :
    IsDeckOrFoldRelated 𝔞.gluingData (E.chart x) (E.chart x') ↔ ∃ a b : ℤ, x' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) x ∨
      x' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution x) := by
  constructor
  · exact E.eq_angleShift_of_isDeckOrFoldRelated x (mem_tube_of_mem_halfPuncturedTubeDomain hx) x' (mem_tube_of_mem_halfPuncturedTubeDomain hx')
  · rintro ⟨a, b, h | h⟩
    · subst h; exact Or.inl (E.isDeckRelated_chart_angleShift x (mem_tube_of_mem_halfPuncturedTubeDomain hx) a b)
    · have h2 : x' 2 = -x 2 := by rw [h]; rfl
      have hT := mem_tube_of_mem_halfPuncturedTubeDomain hx
      have hrx : evenCoordsNorm x < E.outerRadius := hx.2.1
      have hxt : TubeModelGeometry.negPlaneInvolution x ∈ BubbleGluing.truncatedSlab E.outerRadius := by
        refine ⟨?_, ?_, ?_⟩
        · show |-x 0| < E.outerRadius
          rw [abs_neg]; exact hT.1
        · show -(TubeModelGeometry.invTubeRadius / 2) < -x 2
          linarith [hx'.2.2]
        · show -x 2 < E.outerRadius
          linarith [neg_le_abs (x 2), abs_apply_two_le_evenCoordsNorm x]
      subst h
      exact isDeckOrFoldRelated_trans_isDeckRelated (E.isDeckOrFoldRelated_chart_negPlaneInvolution x hT hxt) (E.isDeckRelated_chart_angleShift _ hxt a b)

lemma expChartPoint_chart_eq_iff [Fact SameImageCriteria] [Fact TubeModelGeometry.TubeAndFillingCharts] (hU : ModelFrameRegionProperties c 𝔞.gluingData) {x x' : RealFourSpace} (hx : x ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius)
    (hx' : x' ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) : 𝔞.expChartPoint (E.chart x) = 𝔞.expChartPoint (E.chart x') ↔ TubeModelGeometry.branchedCoverMap x = TubeModelGeometry.branchedCoverMap x' := by
  rw [expChartPoint_eq_iff 𝔞 hU (memChartDomainOrProngImage_chart 𝔞 E hx) (memChartDomainOrProngImage_chart 𝔞 E hx'), isDeckOrFoldRelated_chart_iff 𝔞 E hx hx', branchedCoverMap_eq_iff]

lemma isAdaptedLocalIsometry_chart [Fact LinkEquivalenceAdaptedLocalIsometryProperties] (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (hF : 𝔞.IsChartFrameSystem F) (i : ChartKind) :
    F.IsAdaptedLocalIsometry 𝔞.complementImageClosedBall 1 (𝔞.chartDomain i) (𝔞.chartMap i) (𝔞.chartFrame i 1) := by
  have := ((Fact.out (p := LinkEquivalenceAdaptedLocalIsometryProperties)) F 𝔞.complementImageClosedBall).2.2.2.2.1 1 i
  rwa [hF.1, hF.2.1, hF.2.2] at this

lemma isAdaptedLocalIsometry_halfTube [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws] [Fact TubeModelGeometry.AdaptedChartFrameProperties] (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (hF : 𝔞.IsChartFrameSystem F) :
    F.IsAdaptedLocalIsometry 𝔞.complementImageClosedBall 1 (TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) (𝔞.expChartPoint ∘ E.chart) (TubeModelGeometry.adaptedFrame (-1) (𝔞.collarGeometry.prongLength 1) (𝔞.collarGeometry.prongEpsilon 1)) := by
  obtain ⟨hrefl, -, -, -, -, -, -, -, -, hloc, -⟩ := (Fact.out (p := LinkEquivalenceAdaptedLocalIsometryProperties)) F 𝔞.complementImageClosedBall
  obtain ⟨hl, -, he, -⟩ := 𝔞.collarGeometry.parameter_bounds 1
  have hsm : (TubeModelGeometry.adaptedFrame (-1) (𝔞.collarGeometry.prongLength 1) (𝔞.collarGeometry.prongEpsilon 1)).IsSmoothOn (TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) :=
    isSmoothOn_of_subset (((Fact.out : TubeModelGeometry.AdaptedChartFrameProperties) (-1)).2.2.2.2.2 _ _ hl he).1 (isOpen_halfPuncturedTubeDomain _)
      (fun x hx => hx.1)
  refine hloc 1 _ _ _ hsm fun u hu => ?_
  by_cases h : 3 < evenCoordsNorm u
  · obtain ⟨hA, sg, hc, -, -⟩ := E.carriesFrameFunctionAt_of_three_lt u (mem_tube_of_mem_halfPuncturedTubeDomain hu) h
    refine ⟨𝔞.chartDomain .expChart, 𝔞.chartMap .expChart, 𝔞.chartFrame .expChart 1, E.chart u, isAdaptedLocalIsometry_chart 𝔞 F hF .expChart, hA, ?_⟩
    exact ((Fact.out : FrameCarryingLaws).link_of_carries 𝔞.complementImageClosedBall (p := 𝔞.expChartPoint ∘ E.chart) (p' := 𝔞.expChartPoint)
      (e := fun _ => TubeModelGeometry.adaptedFrame (-1) (𝔞.collarGeometry.prongLength 1) (𝔞.collarGeometry.prongEpsilon 1)) (e' := fun _ => 𝔞.collarGeometry.frame 1)
      (f := fun _ _ => 𝔞.collarGeometry.prongPotential 1) (f' := fun _ => 𝔞.collarGeometry.potential 1) (fun _ => ⟨sg, hc⟩)
      Filter.EventuallyEq.rfl).1
  · push Not at h
    have hT : u ∈ prongChartDomain := mem_prongChartDomain_of_lt hu.2.2 (by linarith)
    have hP : u ∈ 𝔞.chartDomain .filling := ⟨hT, hu.1⟩
    refine ⟨𝔞.chartDomain .filling, 𝔞.chartMap .filling, 𝔞.chartFrame .filling 1, u, isAdaptedLocalIsometry_chart 𝔞 F hF .filling, hP, ?_⟩
    obtain ⟨-, -, hL⟩ := hrefl .filling u (by rw [hF.1]; exact hP)
    rw [hF.2.1, hF.2.2] at hL
    obtain ⟨φ, h1, h2, h3, h4⟩ := hL
    refine ⟨φ, h1, h2, h3.trans ?_, fun _ => ?_⟩
    · filter_upwards [isOpen_prongChartDomain.mem_nhds hT] with y hy
      show 𝔞.expChartPoint (𝔞.extendedCollar.collarChart y) = 𝔞.expChartPoint (E.chart y)
      rw [E.chart_eq_collarChart y hy]
    · show IsOrientedOrthogonalNormalizingIf _ (𝔞.expChartPoint (E.chart u) ∈ 𝔞.complementImageClosedBall)
      rw [E.chart_eq_collarChart u hT]
      exact h4 1

lemma fillingChartMap_mem_ball_of_mem_fillingDomain [Fact TubeModelGeometry.TubeAndFillingCharts] {y : RealFourSpace} (hy : y ∈ TubeModelGeometry.fillingDomain) :
    TubeModelGeometry.fillingChartMap (-1) y ∈ univ ×ˢ ball (0 : ℂ) 1 := by
  obtain ⟨-, -, -, hn, -⟩ := (Fact.out : TubeModelGeometry.TubeAndFillingCharts).2.2.2.2.2 (-1) (Or.inr rfl)
  refine ⟨mem_univ _, ?_⟩
  rw [mem_ball_zero_iff, hn]
  have hy' : ‖TubeModelGeometry.evenCoordsToComplex y‖ < TubeModelGeometry.invTubeRadius ^ 2 := hy
  have := invTubeRadius_pos
  rw [div_lt_one (by positivity)]
  nlinarith

lemma chartMap_centralRegion_eq_iff [Fact TubeModelGeometry.TubeAndFillingCharts] {y y' : RealFourSpace} (hy : y ∈ TubeModelGeometry.fillingDomain) (hy' : y' ∈ TubeModelGeometry.fillingDomain) :
    𝔞.chartMap .centralRegion y = 𝔞.chartMap .centralRegion y' ↔ TubeModelGeometry.fillingChartMap (-1) y = TubeModelGeometry.fillingChartMap (-1) y' :=
  ⟨fun h => 𝔞.quotientFilling.solidTorusMap_injOn (fillingChartMap_mem_ball_of_mem_fillingDomain hy) (fillingChartMap_mem_ball_of_mem_fillingDomain hy') h, fun h => by
    show 𝔞.quotientFilling.solidTorusMap _ = 𝔞.quotientFilling.solidTorusMap _
    rw [h]⟩

lemma chartMap_centralRegion_eq_expChartPoint_iff [Fact SameImageCriteria] [Fact TubeModelGeometry.TubeAndFillingCharts] (hU : ModelFrameRegionProperties c 𝔞.gluingData) (hθ : 0 < θ) {y x : RealFourSpace} (hy : y ∈ TubeModelGeometry.fillingDomain)
    (hx : x ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) : 𝔞.chartMap .centralRegion y = 𝔞.expChartPoint (E.chart x) ↔ TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧
      fillingGluingMap (TubeModelGeometry.gluingMatrix (-1)) (TubeModelGeometry.fillingChartMap (-1) y) = TubeModelGeometry.branchedCoverMap x := by
  obtain ⟨-, -, P3, -, -, P6, -, hfB⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  have hy' : ‖TubeModelGeometry.evenCoordsToComplex y‖ < TubeModelGeometry.invTubeRadius ^ 2 := hy
  have h0 := invTubeRadius_pos
  have hN := (twenty_le_innerRadius_and_thirty_le_outerRadius E hθ).2
  have hy4 : ‖TubeModelGeometry.evenCoordsToComplex y‖ < 4 * TubeModelGeometry.invTubeRadius ^ 2 := by have := sq_nonneg TubeModelGeometry.invTubeRadius; linarith
  have small : ∀ x0 : RealFourSpace, TubeModelGeometry.evenCoordsToComplex x0 ≠ 0 → 4 * evenCoordsNorm x0 ^ 2 = ‖TubeModelGeometry.evenCoordsToComplex y‖ →
      x0 ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius ∧ x0 ∈ prongChartDomain := by
    intro x0 hz he
    have hr : evenCoordsNorm x0 < TubeModelGeometry.invTubeRadius / 2 := by nlinarith [evenCoordsNorm_nonneg x0]
    have h2 : -(TubeModelGeometry.invTubeRadius / 2) < x0 2 := by linarith [neg_abs_le (x0 2), abs_apply_two_le_evenCoordsNorm x0]
    have hr' : evenCoordsNorm x0 < 10 := by norm_num [TubeModelGeometry.invTubeRadius] at hr; linarith
    exact ⟨⟨hz, show evenCoordsNorm x0 < E.outerRadius by linarith, h2⟩, mem_prongChartDomain_of_lt h2 hr'⟩
  constructor
  · intro h
    have hz : TubeModelGeometry.evenCoordsToComplex y ≠ 0 := by
      intro hz
      have hc : TubeModelGeometry.fillingChartMap (-1) y = ((TubeModelGeometry.fillingChartMap (-1) y).1, 0) := by
        refine Prod.ext rfl ?_
        simp [TubeModelGeometry.fillingChartMap, hz]
      have hτ := (P3 (E.chart x) (memChartDomainOrProngImage_chart 𝔞 E hx)).2.1
      exact 𝔞.quotientFilling.quotientMap_ne_solidTorusMap_zero _ _ hτ (h.symm.trans (congrArg 𝔞.quotientFilling.solidTorusMap hc))
    obtain ⟨-, -, -, -, -, -, hlast⟩ := (Fact.out : TubeModelGeometry.TubeAndFillingCharts).2.2.2.2.2 (-1) (Or.inr rfl)
    obtain ⟨x0, hx0, hf, he⟩ := hlast y hz
    obtain ⟨hd0, hT0⟩ := small x0 hx0 he
    have e6 := (P6 y hz hy4 x0 (by rw [hfB]; exact hf)).1
    have : 𝔞.expChartPoint (E.chart x0) = 𝔞.expChartPoint (E.chart x) := by
      rw [E.chart_eq_collarChart x0 hT0]; exact e6.symm.trans h
    exact ⟨hz, hf.trans ((expChartPoint_chart_eq_iff 𝔞 E hU hd0 hx).1 this)⟩
  · rintro ⟨hz, hf⟩
    obtain ⟨e6, he⟩ := P6 y hz hy4 x (by rw [hfB]; exact hf)
    obtain ⟨-, hT⟩ := small x hx.1 he
    rw [e6, E.chart_eq_collarChart x hT]
    rfl

lemma expChartPoint_mem_complementImageClosedBall [Fact ChartFrameSystemExists] (hU : ModelFrameRegionProperties c 𝔞.gluingData) {x : RealFourSpace} (hx : x ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) (h1 : 1 < ‖TubeModelGeometry.evenCoordsToComplex x‖) :
    (𝔞.expChartPoint ∘ E.chart) x ∈ 𝔞.complementImageClosedBall := by
  obtain ⟨-, -, -, -, -, -, hin⟩ := (Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hU
  by_cases h : 3 < evenCoordsNorm x
  · exact hin .expChart (E.chart x) (E.carriesFrameFunctionAt_of_three_lt x (mem_tube_of_mem_halfPuncturedTubeDomain hx) h).1 (by intro h; cases h) (fun h => by cases h)
  · push Not at h
    have hT : x ∈ prongChartDomain := mem_prongChartDomain_of_lt hx.2.2 (by linarith)
    have h1' : 1 < evenCoordsNorm x := h1
    have := hin .filling x ⟨hT, hx.1⟩ (by intro h; cases h) (fun _ => by norm_num [TubeModelGeometry.invTubeRadius]; linarith)
    show 𝔞.expChartPoint (E.chart x) ∈ 𝔞.complementImageClosedBall
    rw [E.chart_eq_collarChart x hT]
    exact this

lemma halfTube_expChartPoint_chart [Fact ChartFrameSystemExists] [Fact SameImageCriteria] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact TubeModelGeometry.AdaptedChartFrameProperties]
    (hU : ModelFrameRegionProperties c 𝔞.gluingData) (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (hF : 𝔞.IsChartFrameSystem F) (hθ : 0 < θ) :
    TubeModelGeometry.HalfAdaptedTubeCharts F 𝔞.complementImageClosedBall 1 (-1) (𝔞.collarGeometry.prongLength 1) (𝔞.collarGeometry.prongEpsilon 1) E.outerRadius (𝔞.expChartPoint ∘ E.chart) (𝔞.chartMap .centralRegion) where
  adapted_isAdaptedLocalIsometry := isAdaptedLocalIsometry_halfTube 𝔞 E F hF
  filling_isAdaptedLocalIsometry := isAdaptedLocalIsometry_chart 𝔞 F hF .centralRegion
  adapted_eq_iff _ hx _ hx' := expChartPoint_chart_eq_iff 𝔞 E hU hx hx'
  filling_eq_iff _ hy _ hy' := chartMap_centralRegion_eq_iff 𝔞 hy hy'
  filling_eq_adapted_iff _ hy _ hx := chartMap_centralRegion_eq_expChartPoint_iff 𝔞 E hU hθ hy hx
  adapted_mem_of_one_lt_norm _ hx h1 := expChartPoint_mem_complementImageClosedBall 𝔞 E hU hx h1

lemma gluedFunctions_apply_expChartPoint [Fact TubeModelGeometry.CutoffCoordinateBounds] (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ) (hfns : 𝔞.IsGluedFunctions f τ ζ ρ) (hθ : 0 < θ)
    {y : RealFourSpace} (hy : y ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) :
    f 1 (𝔞.expChartPoint (E.chart y)) = 𝔞.collarGeometry.prongPotential 1 ∧ τ 1 (𝔞.expChartPoint (E.chart y)) = E.levelProfile (evenCoordsNorm y) ∧
      ζ 1 (𝔞.expChartPoint (E.chart y)) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y) ∧ ρ (𝔞.expChartPoint (E.chart y)) = TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex y) := by
  obtain ⟨-, -, -, -, -, -, -, hr1, -, -⟩ := (Fact.out : TubeModelGeometry.CutoffCoordinateBounds).2.1 (TubeModelGeometry.evenCoordsToComplex y)
  by_cases h : 3 < evenCoordsNorm y
  · obtain ⟨hA, sg, hc, hτ, hζ⟩ := E.carriesFrameFunctionAt_of_three_lt y (mem_tube_of_mem_halfPuncturedTubeDomain hy) h
    obtain ⟨e1, e2⟩ := hfns.comp_chartMap_eq .expChart (E.chart y) hA
    obtain ⟨ef, eτ, eζ⟩ := e2 1
    have h3 : (19 / 10 : ℝ) ≤ ‖TubeModelGeometry.evenCoordsToComplex y‖ := by have : 3 < ‖TubeModelGeometry.evenCoordsToComplex y‖ := h; linarith
    exact ⟨ef.trans hc.2.self_of_nhds.2.2.symm, eτ.trans hτ, eζ.trans hζ, e1.trans (hr1 h3).symm⟩
  · push Not at h
    have hT : y ∈ prongChartDomain := mem_prongChartDomain_of_lt hy.2.2 (by linarith)
    have hP : y ∈ 𝔞.chartDomain .filling := ⟨hT, hy.1⟩
    obtain ⟨e1, e2⟩ := hfns.comp_chartMap_eq .filling y hP
    obtain ⟨ef, eτ, eζ⟩ := e2 1
    rw [E.chart_eq_collarChart y hT]
    have hθ' := inv_pos.2 hθ
    exact ⟨ef, eτ.trans (collarEndProfile_eq_of_nonneg_of_le E (evenCoordsNorm_nonneg y) (by linarith)).symm, eζ, e1⟩

lemma mem_image_centralRegion_or_halfTube [Fact ChartFrameSystemExists] [Fact SameImageCriteria] (hU : ModelFrameRegionProperties c 𝔞.gluingData) (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ)
    (hfns : 𝔞.IsGluedFunctions f τ ζ ρ) (hθ : 0 < θ) (p : 𝔞.filledSpace) (hp : τ 1 p ≤ R + 1) :
    p ∈ 𝔞.chartMap .centralRegion '' TubeModelGeometry.fillingDomain ∨ ∃ y ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius, evenCoordsNorm y ≤ E.outerRadius - 5 ∧ 𝔞.expChartPoint (E.chart y) = p := by
  obtain ⟨-, hCen, hcov, -⟩ := (Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hU
  obtain ⟨i, u, hu, rfl⟩ := hcov p
  have hu' := hCen i hu
  have hN := twenty_le_innerRadius_and_thirty_le_outerRadius E hθ
  have hout := E.exists_preimage_of_levelFunction_le
  have hMK : ∀ j, (j = ChartKind.centralPiece ∨ j = ChartKind.firstSidePiece ∨ j = ChartKind.secondSidePiece) → u ∈ 𝔞.chartDomain j → τ 1 (𝔞.chartMap j u) ≤ R + 1 → False := by
    intro j hj hu hp
    have e := ((hfns.comp_chartMap_eq j u hu).2 1).2.1
    have : 𝔞.chartLevel 1 j u = 𝔞.collarGeometry.modelChartLevel 1 := by rcases hj with rfl | rfl | rfl <;> rfl
    rw [e, this] at hp
    linarith [hout.1]
  cases i with
  | centralPiece => exact (hMK .centralPiece (Or.inl rfl) hu' hp).elim
  | firstSidePiece => exact (hMK .firstSidePiece (Or.inr (Or.inl rfl)) hu' hp).elim
  | secondSidePiece => exact (hMK .secondSidePiece (Or.inr (Or.inr rfl)) hu' hp).elim
  | centralRegion => exact Or.inl ⟨u, hu', rfl⟩
  | filling =>
    obtain ⟨hT, hz⟩ := hu'
    have h20 := evenCoordsNorm_lt_of_mem_prongChartDomain hT
    refine Or.inr ⟨u, ⟨hz, show evenCoordsNorm u < E.outerRadius by linarith, hT.2.1⟩, by linarith, ?_⟩
    rw [E.chart_eq_collarChart u hT]
    rfl
  | expChart =>
    have eτ := ((hfns.comp_chartMap_eq .expChart u hu').2 1).2.1
    have hp' : 𝔞.collarGeometry.levelFunction 1 u ≤ R + 1 := by rw [eτ] at hp; exact hp
    obtain ⟨y, hy, hr, hrel⟩ := hout.2 u hu' hp'
    have h3 : 3 < evenCoordsNorm y := by
      by_contra h3
      push Not at h3
      have hT : y ∈ prongChartDomain := mem_prongChartDomain_of_lt hy.2.1 (by linarith)
      have := 𝔞.collarGeometry.evenCoordsNorm_gt_of_isDeckOrFoldRelated u hu' y hT (by rw [← E.chart_eq_collarChart y hT]; exact hrel)
      linarith
    have hz : TubeModelGeometry.evenCoordsToComplex y ≠ 0 := fun h => by
      have : evenCoordsNorm y = 0 := by simp [evenCoordsNorm, h]
      linarith
    have hA := (E.carriesFrameFunctionAt_of_three_lt y hy h3).1
    refine Or.inr ⟨y, ⟨hz, show evenCoordsNorm y < E.outerRadius by linarith, hy.2.1⟩, hr, ?_⟩
    exact (expChartPoint_eq_iff 𝔞 hU (Or.inl hA) (Or.inl hu')).2 hrel
end

end HalfTubeChartGluing

end MonopoleEquations
