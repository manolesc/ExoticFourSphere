import MonopoleEquations.NeckMetricEstimates.CoverMapCompatibility
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

theorem mem_posDefComplexLinearOperators_iff_of_inner_comp_eq {H H' A : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (hr : ∀ v w, ⟪H' (A v), A w⟫ = ⟪H v, w⟫)
    (s : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫) (j : ∀ v, H (complexStructure v) = complexStructure (H v))
    (s' : ∀ v w, ⟪H' v, w⟫ = ⟪v, H' w⟫) (j' : ∀ v, H' (complexStructure v) = complexStructure (H' v)) : H ∈ posDefComplexLinearOperators ↔ H' ∈ posDefComplexLinearOperators := by
  obtain ⟨e, rfl⟩ := hA
  simp only [posDefComplexLinearOperators, posDefOperators, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, hp⟩, -⟩
    refine ⟨⟨s', fun w hw => ?_⟩, j'⟩
    have h0 : e.symm w ≠ 0 := by simpa using hw
    have := hp (e.symm w) h0
    rw [← hr] at this
    simpa using this
  · rintro ⟨⟨-, hp⟩, -⟩
    refine ⟨⟨s, fun v hv => ?_⟩, j⟩
    rw [← hr]
    exact hp _ (by simpa using hv)

theorem forall_mul_le_inner_iff_of_inner_comp_eq {H H' A : RealFourSpace →L[ℝ] RealFourSpace} {C C' : RealFourSpace → ℝ} (c : ℝ) (hA : A.IsInvertible)
    (hr : ∀ v w, ⟪H' (A v), A w⟫ = ⟪H v, w⟫) (hc : ∀ v, C' (A v) = C v) :
    (∀ v, c * C v ≤ ⟪H v, v⟫) ↔ ∀ w, c * C' w ≤ ⟪H' w, w⟫ := by
  obtain ⟨e, rfl⟩ := hA
  constructor
  · intro h w
    have := h (e.symm w)
    rw [← hr, ← hc] at this
    simpa using this
  · intro h v
    rw [← hr, ← hc]
    exact h _

theorem eq_of_isInvertible_comp_eq {A X Y : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (h : A ∘L X = A ∘L Y) : X = Y := by
  obtain ⟨e, rfl⟩ := hA
  ext1 v
  have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => e.symm (L v)) h
  simpa using this

theorem eq_of_comp_isInvertible_eq {P X Y : RealFourSpace →L[ℝ] RealFourSpace} (hP : P.IsInvertible) (h : X ∘L P = Y ∘L P) : X = Y := by
  obtain ⟨e, rfl⟩ := hP
  ext1 v
  have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (e.symm v)) h
  simpa using this

variable [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus]

theorem isSymmetric_commute_complexStructure_of_isRegularPoint (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) (p : ℝ) (y : RealFourSpace) (hN : K.NumericalHypotheses) (h : (K.withBaseData D b).IsRegularPoint p 0 y) :
    (∀ v w, ⟪(K.withBaseData D b).blendedMetricMatrix p 0 y v, w⟫ = ⟪v, (K.withBaseData D b).blendedMetricMatrix p 0 y w⟫) ∧
    (∀ v, (K.withBaseData D b).blendedMetricMatrix p 0 y (complexStructure v) = complexStructure ((K.withBaseData D b).blendedMetricMatrix p 0 y v)) ∧
    (∀ v w, ⟪(K.withBaseData D b).complexSecondDerivMatrix p 0 y v, w⟫ = ⟪v, (K.withBaseData D b).complexSecondDerivMatrix p 0 y w⟫) ∧
    (∀ v, (K.withBaseData D b).complexSecondDerivMatrix p 0 y (complexStructure v) = complexStructure ((K.withBaseData D b).complexSecondDerivMatrix p 0 y v)) := by
  obtain ⟨⟨ph, -, -, hpr⟩, -, -, hu, -, -, -, -, -, hs, hj⟩ := (Fact.out : CoframeSpec) (K.withBaseData D b) p 0 y hN h
  obtain ⟨s2, j2⟩ := (Fact.out : CoframeComplexSecondDerivCalculus).selfAdjoint_and_comm_complexStructure hpr hu
  exact ⟨hs, hj, s2, j2⟩

theorem det_ne_zero_of_mem_posDefOperators {S : RealFourSpace →L[ℝ] RealFourSpace} (h : S ∈ posDefOperators) : S.det ≠ 0 := by
  have := (inverseSqrtProperties_holds.isInvertible_invSqrt_of_mem S h).2.2.1
  intro h0
  rw [h0, mul_zero] at this
  exact zero_ne_one this

end CoverMap
end MonopoleEquations.BubbleGluing
