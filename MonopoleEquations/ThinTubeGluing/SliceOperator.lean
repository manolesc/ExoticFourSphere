import MonopoleEquations.ThinTubeGluing.TubeComplexEmbedding
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds PlanarFieldEquations DeckPeriodicTubeSolutions

def infinitesimalOrbitMap : GaugeAlgebra →L[ℝ] MatterSpace := (bifundamentalDoubletFirstRep.infinitesimalAction).flip firstRepBasePointAtOne

def sliceOperator (ψ : MatterSpace) : GaugeAlgebra →L[ℝ] GaugeAlgebra := (ContinuousLinearMap.adjoint infinitesimalOrbitMap).comp ((bifundamentalDoubletFirstRep.infinitesimalAction).flip ψ)

def sliceOperatorLinear : MatterSpace →L[ℝ] (GaugeAlgebra →L[ℝ] GaugeAlgebra) :=
  (ContinuousLinearMap.compL ℝ GaugeAlgebra MatterSpace GaugeAlgebra (ContinuousLinearMap.adjoint infinitesimalOrbitMap)).comp (bifundamentalDoubletFirstRep.infinitesimalAction).flip

theorem sliceOperatorLinear_apply (ψ : MatterSpace) : sliceOperatorLinear ψ = sliceOperator ψ := rfl

theorem inner_sliceOperator_apply_self (ψ : MatterSpace) (ξ : GaugeAlgebra) : ⟪sliceOperator ψ ξ, ξ⟫ = ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ ψ, bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne⟫ := by
  simp [sliceOperator, infinitesimalOrbitMap, ContinuousLinearMap.adjoint_inner_left]

theorem adjoint_infinitesimalOrbitMap_eq_zero_of_mem_normalSlice {φ : MatterSpace} (h : φ ∈ normalSlice) : ContinuousLinearMap.adjoint infinitesimalOrbitMap φ = 0 := by
  refine ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  simp only [infinitesimalOrbitMap, ContinuousLinearMap.flip_apply]
  rw [real_inner_comm]; exact h v

theorem exists_mul_norm_le_norm_infinitesimalAction [Fact FreeActionNearOrbit] : ∃ δN > 0, ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖ := by
  obtain ⟨δ, hδ, h⟩ := (Fact.out : FreeActionNearOrbit)
  have hv : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  refine ⟨δ, hδ, (h firstRepBasePointAtOne ⟨1, one_mem _, ?_⟩).2⟩
  rw [hv.groupAction_one]
  simpa [firstRepBasePointAtOne, basePointSpinor] using hδ

def sliceRadius (δN : ℝ) : ℝ := δN ^ 2 / (4 * (‖(bifundamentalDoubletFirstRep.infinitesimalAction : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ ^ 2 * ‖firstRepBasePointAtOne‖ + 1))

theorem sliceRadius_pos {δN : ℝ} (h : 0 < δN) : 0 < sliceRadius δN := by
  unfold sliceRadius; positivity

theorem mul_norm_sq_le_inner_sliceOperator {δN : ℝ} (hδN : 0 < δN) (hlow : ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖)
    {ψ : MatterSpace} (hψ : ‖ψ - firstRepBasePointAtOne‖ < 2 * sliceRadius δN) (ξ : GaugeAlgebra) : δN ^ 2 / 2 * ‖ξ‖ ^ 2 ≤ ⟪sliceOperator ψ ξ, ξ⟫ := by
  set B := ‖(bifundamentalDoubletFirstRep.infinitesimalAction : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖
  set S := ‖firstRepBasePointAtOne‖
  rw [inner_sliceOperator_apply_self]
  have h1 : bifundamentalDoubletFirstRep.infinitesimalAction ξ ψ = bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne + bifundamentalDoubletFirstRep.infinitesimalAction ξ (ψ - firstRepBasePointAtOne) := by
    rw [map_sub]; abel
  rw [h1, inner_add_left, real_inner_self_eq_norm_sq]
  have h2 : |⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ (ψ - firstRepBasePointAtOne), bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne⟫| ≤ (B * ‖ξ‖ * ‖ψ - firstRepBasePointAtOne‖) * (B * ‖ξ‖ * S) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (bifundamentalDoubletFirstRep.infinitesimalAction.le_opNorm₂ _ _)
      (bifundamentalDoubletFirstRep.infinitesimalAction.le_opNorm₂ _ _) (norm_nonneg _) (by positivity))
  have h3 : δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖ := hlow ξ
  have hB : 0 ≤ B := norm_nonneg _
  have hS : 0 ≤ S := norm_nonneg _
  have h4 : B ^ 2 * S * (2 * sliceRadius δN) ≤ δN ^ 2 / 2 := by
    have hδ : sliceRadius δN = δN ^ 2 / (4 * (B ^ 2 * S + 1)) := rfl
    have hD : 0 < B ^ 2 * S + 1 := by positivity
    rw [hδ]
    have key : B ^ 2 * S * (2 * (δN ^ 2 / (4 * (B ^ 2 * S + 1)))) =
        δN ^ 2 / 2 * (B ^ 2 * S / (B ^ 2 * S + 1)) := by
      field_simp; ring
    rw [key]
    have : B ^ 2 * S / (B ^ 2 * S + 1) ≤ 1 := by rw [div_le_one hD]; linarith
    exact mul_le_of_le_one_right (by positivity) this
  have h5 : (B * ‖ξ‖ * ‖ψ - firstRepBasePointAtOne‖) * (B * ‖ξ‖ * S) ≤ δN ^ 2 / 2 * ‖ξ‖ ^ 2 := by
    have : (B * ‖ξ‖ * ‖ψ - firstRepBasePointAtOne‖) * (B * ‖ξ‖ * S) = (B ^ 2 * S * ‖ψ - firstRepBasePointAtOne‖) * ‖ξ‖ ^ 2 := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans ?_ h4
    exact mul_le_mul_of_nonneg_left hψ.le (by positivity)
  have h6 : (δN * ‖ξ‖) ^ 2 ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h7 := neg_abs_le ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ (ψ - firstRepBasePointAtOne), bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne⟫
  nlinarith

theorem exists_continuousLinearEquiv_eq_sliceOperator {δN : ℝ} (hδN : 0 < δN) (hlow : ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖)
    {ψ : MatterSpace} (hψ : ‖ψ - firstRepBasePointAtOne‖ < 2 * sliceRadius δN) : ∃ e : GaugeAlgebra ≃L[ℝ] GaugeAlgebra, (e : GaugeAlgebra →L[ℝ] GaugeAlgebra) = sliceOperator ψ := by
  have hinj : Function.Injective (sliceOperator ψ : GaugeAlgebra →ₗ[ℝ] GaugeAlgebra) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have h := mul_norm_sq_le_inner_sliceOperator hδN hlow hψ ξ
    change sliceOperator ψ ξ = 0 at hξ
    rw [hξ, inner_zero_left] at h
    have : ‖ξ‖ ^ 2 ≤ 0 := by
      have h2 : 0 < δN ^ 2 / 2 := by positivity
      nlinarith [sq_nonneg ‖ξ‖]
    have : ‖ξ‖ = 0 := by nlinarith [norm_nonneg ξ]
    exact norm_eq_zero.mp this
  have hsurj := (LinearMap.injective_iff_surjective (f := (sliceOperator ψ : GaugeAlgebra →ₗ[ℝ] GaugeAlgebra))).mp hinj
  refine ⟨(LinearEquiv.ofBijective (sliceOperator ψ : GaugeAlgebra →ₗ[ℝ] GaugeAlgebra) ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v; rfl

def sliceSolution (p : MatterSpace × GaugeAlgebra) : GaugeAlgebra := (sliceOperator p.1).inverse p.2

theorem sliceSolution_sliceOperator_apply {δN : ℝ} (hδN : 0 < δN) (hlow : ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖)
    {ψ : MatterSpace} (hψ : ‖ψ - firstRepBasePointAtOne‖ < 2 * sliceRadius δN) (ξ : GaugeAlgebra) : sliceSolution (ψ, sliceOperator ψ ξ) = ξ := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_eq_sliceOperator hδN hlow hψ
  simp only [sliceSolution]
  rw [← he, ContinuousLinearMap.inverse_equiv]
  simp

theorem contDiffOn_sliceSolution {δN : ℝ} (hδN : 0 < δN) (hlow : ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖) :
    ContDiffOn ℝ ∞ sliceSolution (ball firstRepBasePointAtOne (2 * sliceRadius δN) ×ˢ univ) := by
  intro p hp
  have hψ : ‖p.1 - firstRepBasePointAtOne‖ < 2 * sliceRadius δN := by simpa [dist_eq_norm] using hp.1
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_eq_sliceOperator hδN hlow hψ
  have h0 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (sliceOperatorLinear p.1) := by
    rw [sliceOperatorLinear_apply, ← he]; exact contDiffAt_map_inverse e
  have h1 : ContDiffAt ℝ ∞ (fun q : MatterSpace × GaugeAlgebra => (sliceOperatorLinear q.1).inverse) p :=
    h0.comp p (sliceOperatorLinear.contDiff.comp contDiff_fst).contDiffAt
  exact (h1.clm_apply contDiffAt_snd).contDiffWithinAt

end NormalFormSliceJets
end MonopoleEquations
