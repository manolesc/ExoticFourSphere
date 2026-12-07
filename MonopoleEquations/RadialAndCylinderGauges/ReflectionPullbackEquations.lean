import MonopoleEquations.RadialAndCylinderGauges.ReflectionFrameChange
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ReflectionSymmetryActions
open PlanarFieldEquations

theorem transitionPotential_const {r s : ℕ} (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : SpinGaugeMonoid r s) (A : GaugePotential r s) (x : RealFourSpace) :
    transitionPotential e ψ (fun _ => k) A x = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (A (ψ x)) := by
  have hg : SpinGaugeMonoid.gaugePart (fun _ : RealFourSpace => k) = fun _ => k.2.2 := rfl
  ext i
  simp [transitionPotential, gaugeTransform, pullbackPotential, hg, SpinGaugeMonoid.frameChange, Frame.directionalDeriv, pullbackTensorMap, piLpCLM_apply, map_sum, map_smul]

theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (v : FieldSpace) :
    (fieldSymmetryAction k v).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl
theorem equationSymmetryAction_eq (k : SpinGaugeMonoid 2 2) (y : EquationSpace) :
    equationSymmetryAction k y = WithLp.toLp 2 (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) y.fst, bifundamentalDoubletFirstRep.negativeAction k y.snd) := rfl

theorem contDiff_negConj : ContDiff ℝ ∞ negConj := by
  have : negConj = fun z => -(Complex.conjCLE z) := by funext z; rfl
  rw [this]; exact Complex.conjCLE.contDiff.neg

theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by
  have : planeComplexCoord = fun x : RealFourSpace => Complex.equivRealProdCLM.symm
      (EuclideanSpace.proj (0 : Fin 4) x, EuclideanSpace.proj (2 : Fin 4) x) := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [this]
  exact (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).prod (EuclideanSpace.proj (2 : Fin 4)))).contDiff

theorem liftedPotential_fieldPullback (e : Frame) (c : ℂ → FieldSpace) (x : RealFourSpace) :
    liftedPotential (fieldPullback negConj (fun _ => reflectionLift) c) x = transitionPotential e reflectionFrameChange (fun _ => reflectionLift) (liftedPotential c) x := by
  rw [transitionPotential_const]
  simp only [liftedPotential, fieldPullback, fieldSymmetryAction_fst, complexCoord_reflectionFrameChange]

theorem liftedSpinor_fieldPullback (c : ℂ → FieldSpace) (x : RealFourSpace) :
    liftedSpinor (fieldPullback negConj (fun _ => reflectionLift) c) x = bifundamentalDoubletFirstRep.positiveAction reflectionLift (liftedSpinor c (reflectionFrameChange x)) := by
  simp only [liftedSpinor, fieldPullback, fieldSymmetryAction_snd, complexCoord_reflectionFrameChange]

theorem contDiffOn_fieldPullback {U : Set ℂ} (hU : ∀ z ∈ U, negConj z ∈ U) {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (fieldPullback negConj (fun _ => reflectionLift) c) U :=
  (fieldSymmetryAction reflectionLift).contDiff.comp_contDiffOn (hc.comp contDiff_negConj.contDiffOn hU)

theorem contDiffOn_comp_complexCoord {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set ℂ} {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun x => f (planeComplexCoord x)) (planeComplexCoord ⁻¹' U) :=
  hf.comp contDiff_complexCoord.contDiffOn fun _ hx => hx

theorem contDiffOn_liftedPotential {U : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' U) :=
  show ContDiffOn ℝ ∞ (fun x => orthogonalSumFst _ _ (c (planeComplexCoord x))) _ from (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn (contDiffOn_comp_complexCoord hc)

theorem contDiffOn_liftedSpinor {U : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' U) :=
  show ContDiffOn ℝ ∞ (fun x => orthogonalSumSnd _ _ (c (planeComplexCoord x))) _ from (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn (contDiffOn_comp_complexCoord hc)

theorem complexEmbedding_mem_preimage {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := by
  have h : planeComplexCoord (complexEmbedding z) = z := by apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]
  simpa [Set.mem_preimage, h] using hz

section
variable [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (hU : ∀ z ∈ U, negConj z ∈ U)
    (hinv : ∀ z ∈ U, m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z)
include hm hU hinv

theorem fieldEquations_fieldPullback {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) (t : GaugeFactor 2 2 → ℝ) :
    fieldEquations t m (fieldPullback negConj (fun _ => reflectionLift) c) z = equationSymmetryAction reflectionLift (fieldEquations t m c (negConj z)) := by
  have hT := isTransition_reflectionFrameChange hm hU hinv
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  obtain ⟨h1, -⟩ := (Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition hV hT (contDiffOn_liftedPotential hc) (contDiffOn_liftedSpinor hc)
    (fun x _ => liftedPotential_fieldPullback m.orthonormalFrame c x)
  obtain ⟨hD, hF⟩ := h1 (fun x _ => liftedSpinor_fieldPullback c x) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
  rw [reflectionFrameChange_complexEmbedding] at hD hF
  rw [equationSymmetryAction_eq]
  simp only [fieldEquations]
  rw [hD, hF t]
  rfl

end

end ReflectionSymmetryActions
end MonopoleEquations
