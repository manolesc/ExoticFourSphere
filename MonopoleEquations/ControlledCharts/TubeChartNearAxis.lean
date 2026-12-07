import MonopoleEquations.ControlledCharts.TubeChartFaceChartComparison
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HolomorphicTubeCharts
open MonopoleEquations.BubbleGluing

theorem tubeChart_eq_faceChart_tubeCoordChange_near_axis [Fact FaceSymmetryProperties] [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000)
    (hdel : 0 < tubeRadius k) (D : TubeFace) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    IsSmoothNear (tubeCoordChangeFactor k D) (0, w) ∧ IsSmoothNear (tubeCoordChangeSnd k D) (0, w) ∧ tubeCoordChangeFactor k D (0, w) = 1 ∧
    tubeCoordChangeSnd k D (0, w) = w ∧ IsSmoothLocalDiffeomorphAt (tubeCoordChange k D) (0, w) ∧
    ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → rawFaceChart D p ∈ genericLocus ∧ IsHolomorphicWithSignAt (faceChart D) 1 p ∧ p ∈ tubeDomain k D ∧
      tubeChart k D p = faceChart D (tubeCoordChange k D p) := by
  refine ⟨isSmoothNear_tubeCoordChangeFactor k h0 D, isSmoothNear_tubeCoordChangeSnd k h0 D, tubeCoordChangeFactor_zero_fst k D w, tubeCoordChangeSnd_zero_fst k D w, isSmoothLocalDiffeomorphAt_tubeCoordChange k h0 D, ?_⟩
  have hol : ∀ p, rawFaceChart D p ∈ genericLocus → IsHolomorphicWithSignAt (rawFaceChart D) 1 p → IsHolomorphicWithSignAt (faceChart D) 1 p := by
    intro p hm hh
    have hs := ((Fact.out : FaceSymmetryProperties).faceSymmetry_holomorphic_invariant D _ hm).2.1
    have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp _ _ 1 1 p hh hs
    rw [one_mul] at this; exact this
  cases hD : isVertical D
  · have c1 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), 1 - p.1 * p.2 ≠ 0 :=
      (by fun_prop : Continuous fun p : ComplexTwoSpace => 1 - p.1 * p.2).continuousAt.eventually_ne (by simp)
    have c2 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.2 * (1 + p.1) ≠ 1 :=
      (by fun_prop : Continuous fun p : ComplexTwoSpace => p.2 * (1 + p.1)).continuousAt.eventually_ne
        (by simpa using h1)
    have c3 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), 1 + p.1 ≠ 0 :=
      (by fun_prop : Continuous fun p : ComplexTwoSpace => 1 + p.1).continuousAt.eventually_ne (by simp)
    filter_upwards [eventually_snd_ne_zero h0, eventually_horizontalDenominator_ne_zero k h0, eventually_cutoffDenominator_ne_zero k h0, eventually_two_sub_horizontalZCoord_ne_zero k h0, c1, c2, c3, eventually_mem_horizontalTubeDomain k hdel h0 h1]
      with p q1 q2 q3 q4 q5 q6 q7 q8 hp
    have hm : rawFaceChart D p ∈ genericLocus := by rw [rawFaceChart_of_not_isVertical hD]; exact mk_inv_one_sub_mem_genericLocus hp q1 q5 q6 q7
    refine ⟨hm, hol p hm (isHolomorphicWithSignAt_rawFaceChart_of_not_isVertical hD q1 q5), ?_, ?_⟩
    · rw [tubeDomain_eq_ite]; simp only [hD, Bool.false_eq_true, ↓reduceIte]; exact q8 hp
    · rw [tubeChart_eq_faceSymmetry_comp]; simp only [hD, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      show _ = MonopoleEquations.BubbleGluing.faceSymmetry D (rawFaceChart D (tubeCoordChange k D p))
      rw [horizontalTubeChart_eq_rawFaceChart_tubeCoordChange k hD q2 q3 q4]
  · have c1 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.2 * (1 - p.1) ≠ 1 :=
      (by fun_prop : Continuous fun p : ComplexTwoSpace => p.2 * (1 - p.1)).continuousAt.eventually_ne
        (by simpa using h1)
    have c2 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.2 - 1 - p.1 ≠ 0 :=
      (by fun_prop : Continuous fun p : ComplexTwoSpace => p.2 - 1 - p.1).continuousAt.eventually_ne
        (by simpa [sub_eq_zero] using h1)
    have c3 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), 4 - cutoffNumerator k p ≠ 0 :=
      (continuousAt_const.sub (contDiffAt_cutoffNumerator k _).continuousAt).eventually_ne
        (by simp only [Pi.sub_apply, cutoffNumerator_zero_fst]; norm_num)
    filter_upwards [eventually_snd_ne_zero h0, c1, c2, c3, eventually_mem_verticalTubeDomain k hc hc1 hdel h0 h1] with p q1 q2 q3 q4 q5 hp
    have hm : rawFaceChart D p ∈ genericLocus := by rw [rawFaceChart_of_isVertical hD]; exact mk_sub_one_div_mem_genericLocus hp q1 q2 q3
    refine ⟨hm, hol p hm (isHolomorphicWithSignAt_rawFaceChart_of_isVertical hD hp q1), ?_, ?_⟩
    · rw [tubeDomain_eq_ite]; simp only [hD, ↓reduceIte]; exact q5 hp
    · rw [tubeChart_eq_faceSymmetry_comp]; simp only [hD, ↓reduceIte, Function.comp_apply]
      show _ = MonopoleEquations.BubbleGluing.faceSymmetry D (rawFaceChart D (tubeCoordChange k D p))
      rw [verticalTubeChart_eq_rawFaceChart_tubeCoordChange k hD hp q4]

end MonopoleEquations.HolomorphicTubeCharts
