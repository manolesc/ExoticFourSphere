import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasis
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasisExistence
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignFiniteRankLimit
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignAdmissibleProjection
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationSignContinuity
open ContinuousLinearMap KernelComplementBasis

variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  {r : ℕ} {G : Type} [Group G]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma relativeSign_one_prodMap_comp [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] (U : X →L[ℝ] F × RealCoordinateSpace r) (hU : U.IsInvertible)
    (B A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (hAB : ∀ a, A (B a) = a) (hBA : ∀ a, B (A a) = a) :
    relativeSign U (((1 : F →L[ℝ] F).prodMap B) ∘L U) = if 0 < B.det then 1 else -1 := by
  obtain ⟨e, rfl⟩ := hU
  set W := (1 : F →L[ℝ] F).prodMap B with hW
  have hBi : B.IsInvertible := isInvertible_of_leftInverse_of_rightInverse B A hBA hAB
  have hWi : W.IsInvertible :=
    isInvertible_of_leftInverse_of_rightInverse W ((1 : F →L[ℝ] F).prodMap A) (fun p => by rcases p with ⟨p1, p2⟩; simp [hW, hBA])
      (fun p => by rcases p with ⟨p1, p2⟩; simp [hW, hAB])
  have hWU : (W ∘L (e : X →L[ℝ] F × RealCoordinateSpace r)).IsInvertible := hWi.comp (isInvertible_equiv)
  have hc : IsFiniteRankLimit (W ∘L (e : X →L[ℝ] F × RealCoordinateSpace r) - (e : X →L[ℝ] F × RealCoordinateSpace r)) := by
    have : W ∘L (e : X →L[ℝ] F × RealCoordinateSpace r) - (e : X →L[ℝ] F × RealCoordinateSpace r) =
        (ContinuousLinearMap.inr ℝ F (RealCoordinateSpace r) ∘L ((B - 1) ∘L ContinuousLinearMap.snd ℝ F (RealCoordinateSpace r)))
          ∘L (e : X →L[ℝ] F × RealCoordinateSpace r) := by
      ext x <;> simp [hW]
    rw [this]
    exact isFiniteRankLimit_comp_right _ (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ (isFiniteRankLimit_of_finiteDimensional_domain (B - 1))))
  have RA := (Fact.out : RelativeSignCalculus) X (F × RealCoordinateSpace r)
  have key := (RA.2.2 (e : X →L[ℝ] F × RealCoordinateSpace r) (W ∘L (e : X →L[ℝ] F × RealCoordinateSpace r)) isInvertible_equiv hWU
    hc).2.1 (F × RealCoordinateSpace r) (F × RealCoordinateSpace r) e (ContinuousLinearEquiv.refl ℝ _)
  have e1 : conjugate e (ContinuousLinearEquiv.refl ℝ (F × RealCoordinateSpace r)) (e : X →L[ℝ] F × RealCoordinateSpace r) = 1 := by
    ext p <;> simp [conjugate]
  have e2 : conjugate e (ContinuousLinearEquiv.refl ℝ (F × RealCoordinateSpace r)) (W ∘L (e : X →L[ℝ] F × RealCoordinateSpace r)) = W := by
    ext p <;> simp [conjugate]
  rw [e1, e2] at key
  rw [← key]
  unfold relativeSign
  have e3 : (1 : F × RealCoordinateSpace r →L[ℝ] F × RealCoordinateSpace r) ∘L W = W := by ext p <;> simp
  rw [inverse_one, e3]
  exact compactPerturbationSign_one_prodMap B hBi

end

lemma orientationSign_comp_add_infinitesimalAction [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact SignFiniteRankEqDetSign] [Fact RelativeSignCalculus]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) {t : ℝ} {x : X}
    (hlap : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible) (hDd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0)
    {v : RealCoordinateSpace r →L[ℝ] X} (hv : 𝒢.IsKernelBasisModOrbit t x v) {S : X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hS : S.IsInvertible) (hc : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S))
    (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (η : RealCoordinateSpace r →L[ℝ] L) (hA : A.det ≠ 0) :
    𝒢.IsKernelBasisModOrbit t x (v ∘L A + 𝒢.infinitesimalAction t x ∘L η) ∧
      𝒢.orientationSign (fun _ => S) t x (v ∘L A + 𝒢.infinitesimalAction t x ∘L η) =
        𝒢.orientationSign (fun _ => S) t x v * (if 0 < A.det then 1 else -1) := by
  obtain ⟨B, hAB, hBA⟩ := exists_inverse_of_det_ne_zero A hA
  have hv' : 𝒢.IsKernelBasisModOrbit t x (v ∘L A + 𝒢.infinitesimalAction t x ∘L η) := isKernelComplementBasis_comp_add_comp hDd hv A B hAB hBA η
  refine ⟨hv', ?_⟩
  obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap hv
  have hP' := isAdmissibleProjection_comp_add_comp hP A B hBA η
  obtain ⟨hi, h1⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap hDd hv hS hc P hP
  obtain ⟨hi', h2⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap hDd hv' hS hc (B ∘L P) hP'
  rw [h1, h2]
  have RA := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)
  rw [(RA.2.1 S _ _ hS hi hi' (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc P) (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc (B ∘L P))).1]
  congr 1
  have e : (𝒢.deformationOperator t x).prod (B ∘L P) = ((1 : Y × L' →L[ℝ] Y × L').prodMap B) ∘L (𝒢.deformationOperator t x).prod P := by
    ext u <;> simp
  rw [e, relativeSign_one_prodMap_comp _ hi B A hAB hBA]
  have := det_pos_iff_of_rightInverse A B hAB
  by_cases h : 0 < A.det
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

lemma orientationSign_action_eq [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact SignFiniteRankEqDetSign] [Fact RelativeSignCalculus]
    [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hz : (t, x) ∈ 𝒢.zeroSet)
    {v : RealCoordinateSpace r →L[ℝ] X} (hv : 𝒢.IsKernelBasisModOrbit t x v) {S : X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hS : S.IsInvertible) (hc : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S)) (g : G) :
    𝒢.IsKernelBasisModOrbit t (𝒢.action t g x) ((𝒢.configurationAction g : X →L[ℝ] X) ∘L v) ∧
    𝒢.orientationSign (fun _ => conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace r))) S) t
      (𝒢.action t g x) ((𝒢.configurationAction g : X →L[ℝ] X) ∘L v) = 𝒢.orientationSign (fun _ => S) t x v := by
  have OT := ((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.2 t x hz.1
  have hz' : (t, 𝒢.action t g x) ∈ 𝒢.zeroSet := by
    refine ⟨hV.act_mem_domain t x g hz.1, ?_⟩
    change 𝒢.fieldEquation t (𝒢.action t g x) = 0
    rw [hV.equation_act t x g hz.1, show 𝒢.fieldEquation t x = 0 from hz.2, map_zero]
  have OT' := ((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.2 t _ hz'.1
  have hDd := OT.1 hz.2
  have hDd' := OT'.1 hz'.2
  have hlap := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz.1
  have hlap' := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t _ hz'.1
  obtain ⟨hrg, hT⟩ := OT.2 g
  set a := 𝒢.configurationAction g
  set b := (𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)
  set b' := b.prodCongr (ContinuousLinearEquiv.refl ℝ (RealCoordinateSpace r))
  have hD' : ∀ u, 𝒢.linearizedEquation t (𝒢.action t g x) u = 𝒢.equationAction g (𝒢.linearizedEquation t x (a.symm u)) := by
    intro u
    have := congrArg (fun f => (f u).1) hT
    simpa [conjugate, ParametrizedGaugeSystem.deformationOperator, b] using this
  have hv' : 𝒢.IsKernelBasisModOrbit t (𝒢.action t g x) ((a : X →L[ℝ] X) ∘L v) :=
    isKernelComplementBasis_equiv_comp a (𝒢.equationAction g) hD' hrg (injective_of_isInvertible_comp hlap') hDd hv
  refine ⟨hv', ?_⟩
  obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap hv
  have hP' := isAdmissibleProjection_equiv_comp (d' := 𝒢.infinitesimalAction t (𝒢.action t g x)) a hrg hP
  have hTP : ∀ Q : X →L[ℝ] RealCoordinateSpace r, (𝒢.deformationOperator t (𝒢.action t g x)).prod (Q ∘L (a.symm : X →L[ℝ] X)) =
      conjugate a b' ((𝒢.deformationOperator t x).prod Q) := by
    intro Q
    rw [hT]; ext u <;> simp [conjugate, b']
  have hc' : IsFiniteRankLimit ((𝒢.deformationOperator t (𝒢.action t g x)).prod (0 : X →L[ℝ] RealCoordinateSpace r) - conjugate a b' S) := by
    have := hTP 0
    rw [zero_comp] at this
    rw [this, ← conjugate_sub]
    exact isFiniteRankLimit_conjugate a b' hc
  obtain ⟨hi, h1⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap hDd hv hS hc P hP
  obtain ⟨hi', h2⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap' hDd' hv' (isInvertible_conjugate a b' hS) hc' _ hP'
  rw [h1, h2, hTP P]
  have RA := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)
  exact (RA.2.2 S _ hS hi (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc P)).2.1 X _ a b'

end OrientationSignContinuity
end MonopoleEquations
