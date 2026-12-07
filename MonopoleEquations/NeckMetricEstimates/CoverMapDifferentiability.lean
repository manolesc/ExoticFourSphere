import MonopoleEquations.NeckMetricEstimates.CoverMapIntertwiningLinearMap
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

theorem inverse_comp_eq_comp_inverse_of_comp_eq {P Q A B : RealFourSpace →L[ℝ] RealFourSpace} (hP : P.IsInvertible) (hQ : Q.IsInvertible)
    (h : Q ∘L B = A ∘L P) : Q.inverse ∘L A = B ∘L P.inverse := by
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  ext1 v
  have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (p.symm v)) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe]
  rw [← this, ContinuousLinearEquiv.symm_apply_apply]

theorem fderiv_comp_fderiv_eq_of_eventually_comp_eq {f f' : RealFourSpace → ℝ} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hf' : DifferentiableAt ℝ f' (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) (h : ∀ᶠ y in 𝓝 x, f' (Φ y) = f y) :
    fderiv ℝ f' (Φ x) ∘L fderiv ℝ Φ x = fderiv ℝ f x := by
  rw [← fderiv_comp x hf' hΦ]; exact Filter.EventuallyEq.fderiv_eq h

theorem differentiableAt_height (y : RealFourSpace) : DifferentiableAt ℝ BubblingData.height y := by
  have e : BubblingData.height = fun x : RealFourSpace => -(EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) x := by
    funext x; simp [BubblingData.height]
  rw [e]; exact (ContinuousLinearMap.differentiableAt _).neg

theorem differentiableAt_baseDepth (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) (p : ℝ) (y : RealFourSpace) (h : (K.withBaseData D b).IsRegularPoint p 0 y) :
    DifferentiableAt ℝ (K.withBaseData D b).baseDepth y :=
  differentiableAt_of_isSmoothNear (isSmoothNear_comp_realFourSpaceToComplexPair_snd (g := b) h.2.1)

theorem differentiableAt_widthAt [Fact ProfileJetBounds] (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) (p : ℝ) (y : RealFourSpace) (hN : K.NumericalHypotheses)
    (h : (K.withBaseData D b).IsRegularPoint p 0 y) : DifferentiableAt ℝ ((K.withBaseData D b).widthAt p) y := by
  have hs := ((Fact.out : ProfileJetBounds).1 (K.withBaseData D b) hN p (BubblingData.height y) ((K.withBaseData D b).baseDepth y) h.2.2.2).2.1
  have d : DifferentiableAt ℝ (fun y' : RealFourSpace => (p, (K.withBaseData D b).baseDepth y')) y :=
    (differentiableAt_const _).prodMk (differentiableAt_baseDepth K D b p y h)
  have := (differentiableAt_of_isSmoothNear hs).comp y d
  exact this

theorem differentiableAt_shiftedHeight (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) (p : ℝ) (y : RealFourSpace) (h : (K.withBaseData D b).IsRegularPoint p 0 y) :
    DifferentiableAt ℝ (K.withBaseData D b).shiftedHeight y :=
  by have h1 := differentiableAt_height y; have h2 := differentiableAt_baseDepth K D b p y h; unfold BubblingData.shiftedHeight; fun_prop

theorem ofComplexCoords_zero_comp (m : RealFourSpace →L[ℝ] ℂ) (P : RealFourSpace →L[ℝ] RealFourSpace) : ofComplexCoords m 0 ∘L P = ofComplexCoords (m ∘L P) 0 := by
  ext1 v; simp [ofComplexCoords_apply]

theorem comp_ofComplexCoords_zero_of_apply_fst_eq {A : RealFourSpace →L[ℝ] RealFourSpace} (hA : ∀ w, A (complexPairToRealFourSpace (w, 0)) = complexPairToRealFourSpace (w, 0)) (m : RealFourSpace →L[ℝ] ℂ) :
    A ∘L ofComplexCoords m 0 = ofComplexCoords m 0 := by
  ext1 v; simp [ofComplexCoords_apply, hA]

end CoverMap
end MonopoleEquations.BubbleGluing
