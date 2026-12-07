import MonopoleEquations.CollarDepthCharts.GeometricChartDerivativeDeterminant
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DepthChartInverse
open MonopoleEquations.BubbleGluing

theorem secondComplexCoord_geometricChart (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    secondComplexCoordinate (geometricChart c g be S cW y x) = secondComplexCoordinate x := rfl

open Classical in
def sliceInv (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (q : ℂ × ℝ) : ℝ :=
  if hq : ∃ s, firstCoordOfTransform c g be S cW y q.1 s = q.2 then hq.choose else 0

def firstCoordSliceInv (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) : RealFourSpace :=
  WithLp.toLp 2 ![sliceInv c g be S cW y (secondComplexCoordinate x, x 0), x 1, x 2, x 3]

theorem firstCoordSliceInv_apply (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) (i : Fin 4) :
    firstCoordSliceInv c g be S cW y x i = if i = 0 then sliceInv c g be S cW y (secondComplexCoordinate x, x 0) else x i := by
  fin_cases i <;> rfl

theorem secondComplexCoord_firstCoordSliceInv (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    secondComplexCoordinate (firstCoordSliceInv c g be S cW y x) = secondComplexCoordinate x := rfl

theorem sliceInv_firstCoordOfTransform (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ)
    (hG : SliceInequalities c g be cW y z) (s : ℝ) : sliceInv c g be S cW y (z, firstCoordOfTransform c g be S cW y z s) = s := by
  have hq : ∃ s', firstCoordOfTransform c g be S cW y z s' = firstCoordOfTransform c g be S cW y z s := ⟨s, rfl⟩
  simp only [sliceInv, dif_pos hq]
  exact (strictMono_surjective_firstCoordOfTransform c g be S cW y z hG).1.injective hq.choose_spec

theorem firstCoordOfTransform_sliceInv (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ)
    (hG : SliceInequalities c g be cW y z) (v : ℝ) : firstCoordOfTransform c g be S cW y z (sliceInv c g be S cW y (z, v)) = v := by
  have hq : ∃ s', firstCoordOfTransform c g be S cW y z s' = v := (strictMono_surjective_firstCoordOfTransform c g be S cW y z hG).2 v
  simp only [sliceInv, dif_pos hq]
  exact hq.choose_spec

theorem contDiffOn_sliceInv [Fact ExistsSmoothParametricInverse] (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (h : DepthSmoothnessConditions c g be cW)
    (ho : IsOpen g.cuspComplement) (hG : ∀ z ∈ g.cuspComplement, SliceInequalities c g be cW y z) :
    ContDiffOn ℝ ∞ (sliceInv c g be S cW y) (g.cuspComplement ×ˢ univ) := by
  set f : ℂ × ℝ → ℝ := fun q => firstCoordOfTransform c g be S cW y q.1 q.2 with hfdef
  have hf : ContDiffOn ℝ ∞ f (g.cuspComplement ×ˢ univ) := by
    have hm : MapsTo (fun q : ℂ × ℝ => (y, q.1, q.2)) (g.cuspComplement ×ˢ univ) (univ ×ˢ (g.cuspComplement ×ˢ univ)) :=
      fun q hq => ⟨mem_univ _, hq.1, mem_univ _⟩
    have key := (contDiffOn_firstCoordOfTransform c g be S cW h).comp
      (by fun_prop : ContDiff ℝ ∞ (fun q : ℂ × ℝ => (y, q.1, q.2))).contDiffOn hm
    exact key
  intro q hq
  have hq1 : q.1 ∈ g.cuspComplement := hq.1
  obtain ⟨n, hn⟩ := exists_nat_gt |sliceInv c g be S cW y q|
  obtain ⟨gn, hO, hsm, hinv⟩ := (@Fact.out ExistsSmoothParametricInverse _) g.cuspComplement (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) f ho
    continuousOn_const continuousOn_const (hf.mono fun p hp => ⟨hp.1, mem_univ _⟩)
    (fun p hp x _ => by
      rw [(hasDerivAt_firstCoordOfTransform c g be S cW y p x).deriv]; exact sliceDeriv_pos c g be S cW y p (hG p hp) x)
  have hqO : q ∈ {q : ℂ × ℝ | q.1 ∈ g.cuspComplement ∧ ∃ x ∈ Ioo (-(n : ℝ)) n, f (q.1, x) = q.2} := by
    refine ⟨hq1, sliceInv c g be S cW y q, ⟨?_, ?_⟩, firstCoordOfTransform_sliceInv c g be S cW y q.1 (hG _ hq1) q.2⟩
    · linarith [neg_abs_le (sliceInv c g be S cW y q)]
    · linarith [le_abs_self (sliceInv c g be S cW y q)]
  have hcong : ContDiffOn ℝ ∞ (sliceInv c g be S cW y)
      {q : ℂ × ℝ | q.1 ∈ g.cuspComplement ∧ ∃ x ∈ Ioo (-(n : ℝ)) n, f (q.1, x) = q.2} := by
    refine hsm.congr fun q' hq' => ?_
    obtain ⟨h1, x, hx, hfx⟩ := hq'
    have e1 := hinv q'.1 h1 x hx
    have e2 := sliceInv_firstCoordOfTransform c g be S cW y q'.1 (hG _ h1) x
    have hq'eq : q' = (q'.1, f (q'.1, x)) := by rw [hfx]
    rw [hq'eq]
    exact e2.trans e1.symm
  exact (hcong.contDiffAt (hO.mem_nhds hqO)).contDiffWithinAt

theorem contDiffOn_firstCoordSliceInv_and_inverse [Fact ExistsSmoothParametricInverse] (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (h : DepthSmoothnessConditions c g be cW)
    (ho : IsOpen g.cuspComplement) (hG : ∀ z ∈ g.cuspComplement, SliceInequalities c g be cW y z) :
    ContDiffOn ℝ ∞ (firstCoordSliceInv c g be S cW y) (chartCuspComplement g) ∧ ∀ x ∈ chartCuspComplement g, firstCoordSliceInv c g be S cW y (geometricChart c g be S cW y x) = x ∧
      geometricChart c g be S cW y (firstCoordSliceInv c g be S cW y x) = x ∧ secondComplexCoordinate (firstCoordSliceInv c g be S cW y x) = secondComplexCoordinate x ∧
      firstCoordSliceInv c g be S cW y x 1 = x 1 := by
  refine ⟨?_, fun x hx => ⟨?_, ?_, rfl, rfl⟩⟩
  · apply contDiffOn_piLp'
    intro i
    simp only [firstCoordSliceInv_apply]
    split_ifs with hi
    · have hm : MapsTo (fun x : RealFourSpace => (secondComplexCoordinate x, x 0)) (chartCuspComplement g) (g.cuspComplement ×ˢ univ) :=
        fun x hx => ⟨hx, mem_univ _⟩
      have hs : ContDiff ℝ ∞ (fun x : RealFourSpace => (secondComplexCoordinate x, x 0)) :=
        contDiff_secondComplexCoord.prodMk (by fun_prop : ContDiff ℝ ∞ (fun x : RealFourSpace => x 0))
      have key := (contDiffOn_sliceInv c g be S cW y h ho hG).comp hs.contDiffOn hm
      exact key
    · exact (by fun_prop : ContDiff ℝ ∞ (fun x : RealFourSpace => x i)).contDiffOn
  · apply PiLp.ext; intro i
    rw [firstCoordSliceInv_apply]
    split_ifs with hi
    · subst hi; rw [secondComplexCoord_geometricChart, geometricChart_apply_zero]; exact sliceInv_firstCoordOfTransform c g be S cW y _ (hG _ hx) _
    · rw [geometricChart_apply, if_neg hi]
  · apply PiLp.ext; intro i
    rw [geometricChart_apply]
    split_ifs with hi
    · subst hi; rw [secondComplexCoord_firstCoordSliceInv, firstCoordSliceInv_apply, if_pos rfl]; exact firstCoordOfTransform_sliceInv c g be S cW y _ (hG _ hx) _
    · rw [firstCoordSliceInv_apply, if_neg hi]

end MonopoleEquations.DepthChartInverse
