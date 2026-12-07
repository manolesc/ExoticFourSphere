import MonopoleEquations.NeckMetricEstimates.FoldMapSymmetry
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldReflection
open MonopoleEquations.BubbleGluing

theorem fderiv_comp_eq_of_eventuallyEq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g h : RealFourSpace → F} {φ : RealFourSpace → RealFourSpace} {y : RealFourSpace}
    (hg : DifferentiableAt ℝ g (φ y)) (hφ : DifferentiableAt ℝ φ y) (e : g ∘ φ =ᶠ[𝓝 y] h) :
    fderiv ℝ g (φ y) ∘L fderiv ℝ φ y = fderiv ℝ h y := by
  rw [← (hg.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv, e.fderiv_eq]

theorem inverse_comp_negConjProdCLM_eq_comp_inverse {E E' : RealFourSpace →L[ℝ] RealFourSpace} {F : RealFourSpace →L[ℝ] RealFourSpace} (hE : E.IsInvertible) (hE' : E'.IsInvertible)
    (h : E' ∘L F = negConjProdCLM ∘L E) : E'.inverse ∘L negConjProdCLM = F ∘L E.inverse := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  apply FrameChangeInverseSqrt.eq_of_apply_eq_of_isInvertible hE'
  rw [FrameChangeInverseSqrt.apply_inverse_of_isInvertible hE']
  have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T (E.inverse v)) h
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [this, FrameChangeInverseSqrt.apply_inverse_of_isInvertible hE]

theorem coframe_comp_fderiv_fold_eq_negConjProdCLM_comp {W1 Zc : RealFourSpace → ℂ} {MM : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {y : RealFourSpace} {a : ℂ} {m m' : ℝ}
    {E E' : RealFourSpace →L[ℝ] RealFourSpace}
    (hW : DifferentiableAt ℝ W1 (φ y)) (hM : DifferentiableAt ℝ MM (φ y))
    (hZ : DifferentiableAt ℝ Zc (φ y)) (hφ : DifferentiableAt ℝ φ y)
    (hW' : DifferentiableAt ℝ W1 y) (hM' : DifferentiableAt ℝ MM y) (hZ' : DifferentiableAt ℝ Zc y)
    (eW : W1 ∘ φ =ᶠ[𝓝 y] fun w => negConjCLM (W1 w) - (MM w : ℂ)) (eM : MM ∘ φ =ᶠ[𝓝 y] MM)
    (eZ : Zc ∘ φ =ᶠ[𝓝 y] fun w => negConjCLM (Zc w) + a) (hm : m' = 1 - m)
    (hE : E = ofComplexCoords (fderiv ℝ W1 y + Complex.ofRealCLM ∘L (m • fderiv ℝ MM y)) (fderiv ℝ Zc y))
    (hE' : E' = ofComplexCoords (fderiv ℝ W1 (φ y) + Complex.ofRealCLM ∘L (m' • fderiv ℝ MM (φ y))) (fderiv ℝ Zc (φ y))) :
    E' ∘L fderiv ℝ φ y = negConjProdCLM ∘L E := by
  have d1 := fderiv_comp_eq_of_eventuallyEq hW hφ eW
  have d2 := fderiv_comp_eq_of_eventuallyEq hM hφ eM
  have d3 := fderiv_comp_eq_of_eventuallyEq hZ hφ eZ
  have f1 : fderiv ℝ (fun w => negConjCLM (W1 w) - (MM w : ℂ)) y =
      negConjCLM ∘L fderiv ℝ W1 y - Complex.ofRealCLM ∘L fderiv ℝ MM y := by
    have h1 := (negConjCLM.hasFDerivAt.comp y hW'.hasFDerivAt).sub (Complex.ofRealCLM.hasFDerivAt.comp y hM'.hasFDerivAt)
    exact h1.fderiv
  have f3 : fderiv ℝ (fun w => negConjCLM (Zc w) + a) y = negConjCLM ∘L fderiv ℝ Zc y := by
    have h1 := (negConjCLM.hasFDerivAt.comp y hZ'.hasFDerivAt).add_const a
    exact h1.fderiv
  rw [hE, hE', ofComplexCoords_comp, negConjProdCLM_comp_ofComplexCoords]
  congr 1
  · ext1 v
    have e1 := congrArg (fun T : RealFourSpace →L[ℝ] ℂ => T v) d1
    have e2 := congrArg (fun T : RealFourSpace →L[ℝ] ℝ => T v) d2
    simp only [ContinuousLinearMap.comp_apply, f1] at e1 e2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      e1, e2, hm, ContinuousLinearMap.sub_apply, negConjCLM_apply, map_add, Complex.ofRealCLM_apply, smul_eq_mul,
      Complex.conj_ofReal]
    push_cast; ring
  · rw [d3, f3]

theorem complexSymmProduct_neg_neg (l : RealFourSpace →L[ℝ] ℝ) : complexSymmProduct (-l) (-l) = complexSymmProduct l l := by
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [complexSecondDerivCalculus_holds.inner_complexSymmProduct_apply, complexSecondDerivCalculus_holds.inner_complexSymmProduct_apply]
  simp only [ContinuousLinearMap.neg_apply]; ring

theorem inner_complexSymmProduct_fold_invariant {MM XX be : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {y : RealFourSpace} {m m' : ℝ} {E E' : RealFourSpace →L[ℝ] RealFourSpace}
    (hM : DifferentiableAt ℝ MM (φ y)) (hX : DifferentiableAt ℝ XX (φ y)) (hb : DifferentiableAt ℝ be (φ y))
    (hφ : DifferentiableAt ℝ φ y) (hM' : DifferentiableAt ℝ MM y) (hX' : DifferentiableAt ℝ XX y)
    (eM : MM ∘ φ =ᶠ[𝓝 y] MM) (eX : XX ∘ φ =ᶠ[𝓝 y] fun w => MM w - XX w) (eb : be ∘ φ =ᶠ[𝓝 y] be)
    (hm : m' = 1 - m) (hEi : E.IsInvertible) (hEi' : E'.IsInvertible) (hEE : E' ∘L fderiv ℝ φ y = negConjProdCLM ∘L E)
    (c1 c2 : ℝ) (v w : RealFourSpace) :
    ⟪(c1 • complexSymmProduct ((m' • fderiv ℝ MM (φ y) - fderiv ℝ XX (φ y)) ∘L E'.inverse)
          ((m' • fderiv ℝ MM (φ y) - fderiv ℝ XX (φ y)) ∘L E'.inverse) +
        c2 • complexSymmProduct (fderiv ℝ be (φ y) ∘L E'.inverse) (fderiv ℝ be (φ y) ∘L E'.inverse)) (negConjProdCLM v), negConjProdCLM w⟫ =
      ⟪(c1 • complexSymmProduct ((m • fderiv ℝ MM y - fderiv ℝ XX y) ∘L E.inverse)
          ((m • fderiv ℝ MM y - fderiv ℝ XX y) ∘L E.inverse) +
        c2 • complexSymmProduct (fderiv ℝ be y ∘L E.inverse) (fderiv ℝ be y ∘L E.inverse)) v, w⟫ := by
  have hc := inverse_comp_negConjProdCLM_eq_comp_inverse hEi hEi' hEE
  have d2 := fderiv_comp_eq_of_eventuallyEq hM hφ eM
  have dX := fderiv_comp_eq_of_eventuallyEq hX hφ eX
  have db := fderiv_comp_eq_of_eventuallyEq hb hφ eb
  have fX : fderiv ℝ (fun w => MM w - XX w) y = fderiv ℝ MM y - fderiv ℝ XX y :=
    (hM'.hasFDerivAt.sub hX'.hasFDerivAt).fderiv
  have pull := (complexSymmProductProperties_holds).inner_map_eq_comp
  have l1 : (m' • fderiv ℝ MM (φ y) - fderiv ℝ XX (φ y)) ∘L E'.inverse ∘L negConjProdCLM =
      -((m • fderiv ℝ MM y - fderiv ℝ XX y) ∘L E.inverse) := by
    rw [hc, ← ContinuousLinearMap.comp_assoc]
    congr 1
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, d2, dX, fX, hm]
    ext1 u; simp; ring
  have l2 : fderiv ℝ be (φ y) ∘L E'.inverse ∘L negConjProdCLM = fderiv ℝ be y ∘L E.inverse := by
    rw [hc, ← ContinuousLinearMap.comp_assoc, db]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    real_inner_smul_left]
  rw [pull _ _ _ normalizesComplexStructure_negConjProdCLM, pull _ _ _ normalizesComplexStructure_negConjProdCLM, ContinuousLinearMap.comp_assoc, l1,
    ContinuousLinearMap.comp_assoc, l2, complexSymmProduct_neg_neg]

end MonopoleEquations.FoldReflection
