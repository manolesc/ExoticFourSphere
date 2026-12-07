import MonopoleEquations.ThinTubeGluing.SmallUnitaryPerturbation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable [hA : Fact FrameChangeActionProperties]
include hA
theorem norm_fieldSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (w : FieldSpace) : ‖fieldSymmetryAction k w‖ = ‖w‖ :=
  (hA.out.1 k k hk hk).2.2.2.1 w
theorem rotationLift_mem_unitary (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) :=
  hA.out.2.2.2.2.1 α h hh
end

theorem fieldSymmetryAction_fst_eq_cotangentTensorMap (k : SpinGaugeMonoid 2 2) (w : FieldSpace) :
    (fieldSymmetryAction k w).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) w.fst := rfl
theorem fieldSymmetryAction_snd_eq_positiveAction (k : SpinGaugeMonoid 2 2) (w : FieldSpace) : (fieldSymmetryAction k w).snd = bifundamentalDoubletFirstRep.positiveAction k w.snd := rfl
theorem connectionInclusion_fst (a : CotangentTensor GaugeAlgebra) : (connectionInclusion a).fst = a := rfl
theorem matterInclusion_snd (a : MatterSpace) : (matterInclusion a).snd = a := rfl
theorem fieldSymmetryAction_fst_eq_connectionInclusion (k : SpinGaugeMonoid 2 2) (w : FieldSpace) : (fieldSymmetryAction k w).fst = (fieldSymmetryAction k (connectionInclusion w.fst)).fst := by
  rw [fieldSymmetryAction_fst_eq_cotangentTensorMap, fieldSymmetryAction_fst_eq_cotangentTensorMap, connectionInclusion_fst]
theorem fieldSymmetryAction_snd_eq_matterInclusion (k : SpinGaugeMonoid 2 2) (w : FieldSpace) : (fieldSymmetryAction k w).snd = (fieldSymmetryAction k (matterInclusion w.snd)).snd := by
  rw [fieldSymmetryAction_snd_eq_positiveAction, fieldSymmetryAction_snd_eq_positiveAction, matterInclusion_snd]
theorem fieldSymmetryAction_connectionInclusion_snd (k : SpinGaugeMonoid 2 2) (a : CotangentTensor GaugeAlgebra) : (fieldSymmetryAction k (connectionInclusion a)).snd = 0 := by
  show bifundamentalDoubletFirstRep.positiveAction k 0 = 0; exact map_zero _
theorem fieldSymmetryAction_matterInclusion_fst (k : SpinGaugeMonoid 2 2) (a : MatterSpace) : (fieldSymmetryAction k (matterInclusion a)).fst = 0 := by
  show pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) 0 = 0; exact map_zero _

def connectionBlockAction (k : SpinGaugeMonoid 2 2) : CotangentTensor GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra := orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace ∘L fieldSymmetryAction k ∘L connectionInclusion
def spinorBlockAction (k : SpinGaugeMonoid 2 2) : MatterSpace →L[ℝ] MatterSpace := orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace ∘L fieldSymmetryAction k ∘L matterInclusion

theorem norm_connectionBlockAction [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (a : CotangentTensor GaugeAlgebra) : ‖connectionBlockAction k a‖ = ‖a‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (fieldSymmetryAction k (connectionInclusion a))
  rw [norm_fieldSymmetryAction hk, norm_connectionInclusion_apply, fieldSymmetryAction_connectionInclusion_snd, norm_zero] at h
  exact eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (norm_nonneg _) (by
    show ‖(fieldSymmetryAction k (connectionInclusion a)).fst‖ ^ 2 = ‖a‖ ^ 2; nlinarith)

theorem norm_spinorBlockAction [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (a : MatterSpace) : ‖spinorBlockAction k a‖ = ‖a‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (fieldSymmetryAction k (matterInclusion a))
  rw [norm_fieldSymmetryAction hk, norm_matterInclusion_apply, fieldSymmetryAction_matterInclusion_fst, norm_zero] at h
  exact eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (norm_nonneg _) (by
    show ‖(fieldSymmetryAction k (matterInclusion a)).snd‖ ^ 2 = ‖a‖ ^ 2; nlinarith)

theorem integralJetNormSq_box_le_of_isometric_equivariant [hP : Fact EquivariantJetBoxComparison] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {L : DeckLattice} {ρ : ℝ} (κ : W →L[ℝ] W) {f : RealFourSpace → W} (hκ : ∀ w, ‖κ w‖ = ‖w‖)
    (hf : ContDiffOn ℝ ∞ f (tube ρ)) (he : ∀ x ∈ tube ρ, f x = κ (f (L.screwMotion x)) ∧ f x = f (L.translation x))
    (hm : L.mesh ≤ 1 / 10) {ρ₂ a : ℝ} (hρ : ρ₂ < ρ) (h1 : 1 ≤ a) (h4 : a ≤ 4) (k : ℕ) :
    integralJetNormSq (box a ρ₂) k f ≤ 100 * integralJetNormSq (box 1 ρ₂) k f :=
  ((hP.out W L ρ κ f hκ hf he k).2.2.1 hm 0 ρ₂ a hρ h1 h4).2

section
variable [Fact EquivariantJetBoxComparison] [Fact FrameChangeActionProperties] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2}
theorem integralJetNormSq_box_le_of_isDeckEquivariantField (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f (tube ρ)) (he : IsDeckEquivariantField L ρ h f)
    (hm : L.mesh ≤ 1 / 10) {ρ₂ a : ℝ} (hρ : ρ₂ < ρ) (h1 : 1 ≤ a) (h4 : a ≤ 4) (k : ℕ) :
    integralJetNormSq (box a ρ₂) k f ≤ 100 * integralJetNormSq (box 1 ρ₂) k f :=
  integralJetNormSq_box_le_of_isometric_equivariant (fieldSymmetryAction (rotationLift thirdTurnAngle h)) (norm_fieldSymmetryAction (rotationLift_mem_unitary thirdTurnAngle hh)) hf he hm hρ h1 h4 k

theorem integralJetNormSq_box_potentialPart_le (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f (tube ρ)) (he : IsDeckEquivariantField L ρ h f)
    (hm : L.mesh ≤ 1 / 10) {ρ₂ a : ℝ} (hρ : ρ₂ < ρ) (h1 : 1 ≤ a) (h4 : a ≤ 4) (k : ℕ) :
    integralJetNormSq (box a ρ₂) k (potentialPart f) ≤ 100 * integralJetNormSq (box 1 ρ₂) k (potentialPart f) :=
  integralJetNormSq_box_le_of_isometric_equivariant (connectionBlockAction (rotationLift thirdTurnAngle h)) (norm_connectionBlockAction (rotationLift_mem_unitary thirdTurnAngle hh))
    ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hf)
    (fun x hx => ⟨by
      show (f x).fst = (fieldSymmetryAction (rotationLift thirdTurnAngle h) (connectionInclusion (f (L.screwMotion x)).fst)).fst
      rw [← fieldSymmetryAction_fst_eq_connectionInclusion, ← (he x hx).1], by show (f x).fst = (f (L.translation x)).fst; rw [← (he x hx).2]⟩)
    hm hρ h1 h4 k

theorem integralJetNormSq_box_spinorPart_le (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f (tube ρ)) (he : IsDeckEquivariantField L ρ h f)
    (hm : L.mesh ≤ 1 / 10) {ρ₂ a : ℝ} (hρ : ρ₂ < ρ) (h1 : 1 ≤ a) (h4 : a ≤ 4) (k : ℕ) :
    integralJetNormSq (box a ρ₂) k (spinorPart f) ≤ 100 * integralJetNormSq (box 1 ρ₂) k (spinorPart f) :=
  integralJetNormSq_box_le_of_isometric_equivariant (spinorBlockAction (rotationLift thirdTurnAngle h)) (norm_spinorBlockAction (rotationLift_mem_unitary thirdTurnAngle hh))
    ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hf)
    (fun x hx => ⟨by
      show (f x).snd = (fieldSymmetryAction (rotationLift thirdTurnAngle h) (matterInclusion (f (L.screwMotion x)).snd)).snd
      rw [← fieldSymmetryAction_snd_eq_matterInclusion, ← (he x hx).1], by show (f x).snd = (f (L.translation x)).snd; rw [← (he x hx).2]⟩)
    hm hρ h1 h4 k

theorem integralJetNormSq_box_le_of_isDeckEquivariantGaugeAlgebra (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {f : RealFourSpace → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f (tube ρ)) (he : IsDeckEquivariantGaugeAlgebra L ρ h f)
    (hm : L.mesh ≤ 1 / 10) {ρ₂ a : ℝ} (hρ : ρ₂ < ρ) (h1 : 1 ≤ a) (h4 : a ≤ 4) (k : ℕ) :
    integralJetNormSq (box a ρ₂) k f ≤ 100 * integralJetNormSq (box 1 ρ₂) k f :=
  integralJetNormSq_box_le_of_isometric_equivariant (InfinitesimalGaugeAlgebra.adjointAction h) (InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hh) hf he hm hρ h1 h4 k
end

end MonopoleEquations.UnitaryPerturbationJetBounds
