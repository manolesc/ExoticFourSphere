import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.EarlyTimeAreaBound
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem abs_le_half_of_round_eq_zero {x : ℝ} (h : round x = 0) : |x| ≤ 1 / 2 := by
  have := abs_sub_round x; rw [h] at this; simpa using this

theorem measurable_round : Measurable (fun x : ℝ => round x) := by
  have h2 : (fun x : ℝ => round x) = fun x => ⌊x + 1 / 2⌋ := by funext x; exact round_eq _
  rw [h2]; exact Int.measurable_floor.comp (measurable_id.add_const _)

theorem measurable_realLatticeIndex_and_imagLatticeIndex (l : ℝ) : Measurable (fun z : ℂ => realLatticeIndex l z) ∧ Measurable (fun z : ℂ => imagLatticeIndex z) :=
  ⟨measurable_round.comp (Complex.measurable_re.div_const _),
    measurable_round.comp (Complex.measurable_im.div_const _)⟩

theorem measurableSet_fundamentalRectangle (l : ℝ) : MeasurableSet (fundamentalRectangle l) := by
  have e : fundamentalRectangle l = (fun z : ℂ => realLatticeIndex l z) ⁻¹' {0} ∩ (fun z : ℂ => imagLatticeIndex z) ⁻¹' {0} := by
    ext z; simp [fundamentalRectangle]
  rw [e]; exact ((measurable_realLatticeIndex_and_imagLatticeIndex l).1 (measurableSet_singleton 0)).inter ((measurable_realLatticeIndex_and_imagLatticeIndex l).2 (measurableSet_singleton 0))

theorem measurable_latticeReduce (l : ℝ) : Measurable (latticeReduce l) := by
  have hj : Measurable fun z : ℂ => ((realLatticeIndex l z : ℤ) : ℂ) := (measurable_of_countable _).comp (measurable_realLatticeIndex_and_imagLatticeIndex l).1
  have hk : Measurable fun z : ℂ => ((imagLatticeIndex z : ℤ) : ℂ) := (measurable_of_countable _).comp (measurable_realLatticeIndex_and_imagLatticeIndex l).2
  unfold latticeReduce rectangularLatticePoint
  exact measurable_id.sub ((hj.mul_const _).add (hk.mul_const _))

theorem measurableSet_offPunctures (l : ℝ) : MeasurableSet (offPunctures l) := by
  have e : offPunctures l = {W | latticeReduce l W = puncturePos l}ᶜ ∩ {W | latticeReduce l W = -puncturePos l}ᶜ := by ext W; simp [offPunctures]
  rw [e]
  exact (measurableSet_eq_fun (measurable_latticeReduce l) measurable_const).compl.inter
    (measurableSet_eq_fun (measurable_latticeReduce l) measurable_const).compl

theorem measurableSet_inter_setOf_le_of_continuousOn {s : Set ℂ} {f : ℂ → ℝ} (hs : MeasurableSet s) (hf : ContinuousOn f s) (c : ℝ) :
    MeasurableSet (s ∩ {x | f x ≤ c}) := by
  obtain ⟨u, hu, hfu⟩ := (_root_.continuousOn_iff'.1 hf) (Ioi c) isOpen_Ioi
  have e : s ∩ {x | f x ≤ c} = s \ (u ∩ s) := by
    ext x; constructor
    · rintro ⟨hxs, hx⟩; refine ⟨hxs, fun h => ?_⟩
      have h' : x ∈ f ⁻¹' Ioi c ∩ s := hfu ▸ h
      have h1 : c < f x := h'.1
      have h2 : f x ≤ c := hx
      linarith
    · rintro ⟨hxs, hx⟩; refine ⟨hxs, ?_⟩
      show f x ≤ c
      by_contra h; apply hx; rw [← hfu]; exact ⟨lt_of_not_ge h, hxs⟩
  rw [e]; exact hs.diff (hu.measurableSet.inter hs)

theorem measurableSet_densityRegion_inter_cuspDepth_le (P : LengthIndependentData) (hbe : ContinuousOn P.cuspDepthOfData (offPunctures P.baseModulus)) (t b : ℝ) :
    MeasurableSet (P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b}) := by
  have hSf := measurableSet_offPunctures P.baseModulus
  have e : P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b} = fundamentalRectangle P.baseModulus ∩ ((offPunctures P.baseModulus ∩ {x | t * (P.constants.lengthOffset + P.cuspDepthOfData x) ≤ 1 / 2}) ∩
      (offPunctures P.baseModulus ∩ {x | P.cuspDepthOfData x ≤ b})) := by
    ext x; simp only [LengthIndependentData.densityRegion, mem_inter_iff, mem_setOf_eq]; tauto
  rw [e]
  exact (measurableSet_fundamentalRectangle _).inter ((measurableSet_inter_setOf_le_of_continuousOn hSf (continuousOn_const.mul (continuousOn_const.add hbe)) _).inter
    (measurableSet_inter_setOf_le_of_continuousOn hSf hbe _))

theorem abs_re_le_and_abs_im_le_of_mem_fundamentalRectangle {l : ℝ} (hl : 0 < l) {x : ℂ} (hx : x ∈ fundamentalRectangle l) : |x.re| ≤ l / 2 ∧ |x.im| ≤ π := by
  obtain ⟨h1, h2⟩ := hx
  have a1 := abs_le_half_of_round_eq_zero (x := x.re / l) h1
  have a2 := abs_le_half_of_round_eq_zero (x := x.im / (2 * π)) h2
  rw [abs_div, abs_of_pos hl, div_le_iff₀ hl] at a1
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π), div_le_iff₀ (by positivity)] at a2
  constructor <;> linarith

theorem ten_lt_baseModulus (P : LengthIndependentData) (ok : P.IsAdmissible) : 10 < P.baseModulus := by
  have := ok.hundred_mul_terminalDepth_add_lengthOffset_le; have := ok.twenty_le_initialDepth; have := ok.initialDepth_add_two_le_terminalDepth; have := ok.one_le_lengthOffset; nlinarith

end MonopoleEquations.EarlyTimeAreaBound
