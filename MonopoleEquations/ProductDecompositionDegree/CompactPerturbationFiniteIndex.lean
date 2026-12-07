import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.ChiralOperatorFiniteIndex
open MonopoleEquations

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isCompactOperator_comp_left (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (S : F →L[ℝ] G) (hK : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  (hC E F G).2.2.2.2.1 K S hK

theorem isCompactOperator_comp_right (hC : ApproximableIsClosedIdeal) {K : F →L[ℝ] G} (S : E →L[ℝ] F) (hK : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  (hC E F G).2.2.2.2.2.1 K S hK

theorem isCompactOperator_of_isFiniteRankLimit (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (hK : IsFiniteRankLimit K) : IsCompactOperator K :=
  (hC E F E).2.2.2.2.2.2.2.1 K hK

theorem isFiniteRankLimit_of_denseRange (hC : ApproximableIsClosedIdeal) {Z Z' : Type} [TopologicalSpace Z] {f : Z' → Z} (hd : DenseRange f)
    {T : Z → E →L[ℝ] F} (hT : Continuous T) (h : ∀ z, IsFiniteRankLimit (T (f z))) (z : Z) : IsFiniteRankLimit (T z) :=
  hd.induction_on (p := fun z => IsFiniteRankLimit (T z)) z ((hC E F E).2.2.2.1.preimage hT) h

theorem continuousLinearMap_eq_of_denseRange {Z' : Type} {f : Z' → E} (hd : DenseRange f) {A B : E →L[ℝ] F}
    (h : ∀ z, A (f z) = B (f z)) : A = B := by
  have := hd.equalizer A.continuous B.continuous (funext h)
  exact ContinuousLinearMap.coe_injective (by simpa using this)
end

section
variable {W Z Xs Ys : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys]

theorem finiteIndex_properties_of_affine_compactPerturbation (hC : ApproximableIsClosedIdeal) (hI : IndexStability) (Dr : W → Xs →L[ℝ] Ys) (D₀ : Xs →L[ℝ] Ys)
    (Bl : Z →L[ℝ] Xs →L[ℝ] Ys) (L : W →L[ℝ] Z) (J : Xs →L[ℝ] Xs) (J' : Ys →L[ℝ] Ys)
    (hDr : ∀ w, Dr w = D₀ + Bl (L w)) (hF : IsFiniteIndex D₀) (hi : index D₀ = 2) (hJ : D₀ ∘L J = J' ∘L D₀)
    (hBJ : ∀ z, Bl z ∘L J = J' ∘L Bl z) (hK : ∀ z, IsFiniteRankLimit (Bl z)) (hK' : ∀ x, IsFiniteRankLimit (Bl.flip x)) :
    ContDiff ℝ ∞ Dr ∧ ∀ w, IsFiniteIndex (Dr w) ∧ index (Dr w) = 2 ∧ Dr w ∘L J = J' ∘L Dr w ∧
      (∀ w', IsFiniteRankLimit (Dr w - Dr w')) ∧ ∀ x, IsFiniteRankLimit (fderiv ℝ (fun w' => Dr w' x) w) := by
  have hDr' : Dr = fun w => D₀ + (Bl ∘L L) w := funext hDr
  refine ⟨?_, fun w => ?_⟩
  · rw [hDr']; exact contDiff_const.add (Bl ∘L L).contDiff
  have hst := (hI Xs Ys D₀ hF).2.1 (Bl (L w)) (isCompactOperator_of_isFiniteRankLimit hC (hK _))
  refine ⟨?_, ?_, ?_, fun w' => ?_, fun x => ?_⟩
  · rw [hDr]; exact hst.1
  · rw [hDr, hst.2, hi]
  · rw [hDr, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hJ, hBJ]
  · have : Dr w - Dr w' = Bl (L (w - w')) := by
      rw [hDr, hDr, map_sub, map_sub, add_sub_add_left_eq_sub]
    rw [this]; exact hK _
  · have hf : (fun w' => Dr w' x) = fun w' => D₀ x + (Bl.flip x ∘L L) w' := by
      funext w'; rw [hDr]; rfl
    rw [hf, (((Bl.flip x ∘L L).hasFDerivAt).const_add (D₀ x)).fderiv]
    exact isCompactOperator_comp_right hC L (hK' x)
end
end MonopoleEquations.ChiralOperatorFiniteIndex
