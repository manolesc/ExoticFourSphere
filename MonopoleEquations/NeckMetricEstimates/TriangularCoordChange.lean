import MonopoleEquations.NeckMetricEstimates.CoverMapCoordinates
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

def triangularCoordChange (h G : ℂ → ℂ) (c : ℂ) (q : ℂ × ℂ) : ℂ × ℂ := (q.1 + h q.2 + c, G q.2)

theorem analyticAt_triangularCoordChange {h G : ℂ → ℂ} (c : ℂ) {q : ℂ × ℂ} (hh : AnalyticAt ℂ h q.2) (hG : AnalyticAt ℂ G q.2) :
    AnalyticAt ℂ (triangularCoordChange h G c) q := by
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => h q.2) q := hh.comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => G q.2) q := hG.comp analyticAt_snd
  exact ((analyticAt_fst.add h1).add analyticAt_const).prod h2

theorem fderiv_triangularCoordChange_apply {h G : ℂ → ℂ} (c : ℂ) {q : ℂ × ℂ} (hh : DifferentiableAt ℂ h q.2)
    (hG : DifferentiableAt ℂ G q.2) (u : ℂ × ℂ) :
    fderiv ℂ (triangularCoordChange h G c) q u = (u.1 + deriv h q.2 * u.2, deriv G q.2 * u.2) := by
  have d1 := hh.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := q))
  have d2 := hG.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := q))
  have d := ((hasFDerivAt_fst.add d1).add_const c).prodMk d2
  have e : triangularCoordChange h G c = fun x : ℂ × ℂ => ((Prod.fst + h ∘ Prod.snd : ℂ × ℂ → ℂ) x + c, (G ∘ Prod.snd) x) := rfl
  rw [e, d.fderiv]
  simp [mul_comm]

theorem complexDerivDet_triangularCoordChange {h G : ℂ → ℂ} (c : ℂ) {q : ℂ × ℂ} (hh : DifferentiableAt ℂ h q.2)
    (hG : DifferentiableAt ℂ G q.2) : complexDerivDet (triangularCoordChange h G c) q = deriv G q.2 := by
  simp [complexDerivDet, fderiv_triangularCoordChange_apply c hh hG]

theorem fderiv_realMap_triangularCoordChange_spec {h G : ℂ → ℂ} (c : ℂ) {p : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair p).2)
    (hG : AnalyticAt ℂ G (realFourSpaceToComplexPair p).2) (hG0 : deriv G (realFourSpaceToComplexPair p).2 ≠ 0) :
    IsSmoothNear (realMapOfComplexPairMap (triangularCoordChange h G c)) p ∧ (∀ᶠ y in 𝓝 p, NormalizesComplexStructure (fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) y)) ∧
    (fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) p).IsInvertible ∧
    (∀ v, fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) p (complexStructure v) = complexStructure (fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) p v)) ∧
    (fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) p).det = ‖deriv G (realFourSpaceToComplexPair p).2‖ ^ 2 ∧
    (∀ w, fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) p (complexPairToRealFourSpace (w, 0)) = complexPairToRealFourSpace (w, 0)) ∧
    (∀ v, (realFourSpaceToComplexPair (fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) p v)).2 = deriv G (realFourSpaceToComplexPair p).2 * (realFourSpaceToComplexPair v).2) := by
  obtain ⟨s1, s2, s3, s4, -⟩ := holomorphicMapCalculus_holds.smooth_complexLinear_realMap_of_analyticAt (analyticAt_triangularCoordChange c hh hG)
  have hdet : (fderiv ℝ (realMapOfComplexPairMap (triangularCoordChange h G c)) p).det = ‖deriv G (realFourSpaceToComplexPair p).2‖ ^ 2 := by
    rw [s4, complexDerivDet_triangularCoordChange c hh.differentiableAt hG.differentiableAt]
  refine ⟨s1, s2.mono fun y hy => Or.inl hy, isInvertible_of_det_ne_zero ?_, s2.self_of_nhds, hdet, ?_, ?_⟩
  · rw [hdet]; positivity
  · intro w
    rw [s3, realFourSpaceToComplexPair_complexPairToRealFourSpace, fderiv_triangularCoordChange_apply c hh.differentiableAt hG.differentiableAt]
    simp
  · intro v
    rw [s3, realFourSpaceToComplexPair_complexPairToRealFourSpace, fderiv_triangularCoordChange_apply c hh.differentiableAt hG.differentiableAt]

end CoverMap
end MonopoleEquations.BubbleGluing
