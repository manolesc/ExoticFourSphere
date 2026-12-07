import MonopoleEquations.ThinTubeGluing.ConstantFrameChangeOrthogonalSlice
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace MomentMapSlice
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {δN : ℝ} (hδN : 0 < δN) (hN : ∀ v, NearBasePointOrbit δN v → ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ v‖)
include hδN hN

omit hN in
theorem nearBasePointOrbit_basePointSpinor_add (w : MatterSpace) (hw : ‖w‖ < δN) : NearBasePointOrbit δN (basePointSpinor + w) :=
  ⟨1, one_mem _, by rw [groupAction_one_apply, add_sub_cancel_left]; exact hw⟩

theorem mul_norm_le_norm_gaugeAction_constantFrameChange_add {p : ℍ} {h : GaugeAmbientAlgebra 2 2} (hp : ‖p‖ = 1) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (w : MatterSpace)
    (hw : ‖w‖ < δN) (ξ : GaugeAlgebra) : δN * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ (constantFrameChange p h basePointSpinor + w)‖ := by
  have hp' : ‖star p‖ = 1 := by rw [norm_star, hp]
  have e : constantFrameChange p h basePointSpinor + w = constantFrameChange p h (basePointSpinor + constantFrameChange (star p) (star h) w) := by
    rw [map_add, constantFrameChange_constantFrameChange_star hp hh]
  rw [e, gaugeAction_constantFrameChange hp hh, norm_constantFrameChange hp hh]
  have := hN _ (nearBasePointOrbit_basePointSpinor_add hδN _ (by rwa [norm_constantFrameChange hp' (Unitary.star_mem hh)])) (InfinitesimalGaugeAlgebra.adjointAction (star h) ξ)
  rwa [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (Unitary.star_mem hh)] at this

theorem exists_pos_eq_zero_of_gaugeAction_mem_orthogonalSlice : ∃ δa > 0, ∀ w : MatterSpace, ‖w‖ < δa → ∀ ξ : GaugeAlgebra, infinitesimalRepresentation ξ (basePointSpinor + w) ∈ orthogonalSlice basePointSpinor → ξ = 0 := by
  set C := ‖infinitesimalRepresentation‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨δN / (C + 1), div_pos hδN (by linarith), fun w hw ξ hmem => ?_⟩
  by_contra hξ
  have h0 := hmem ξ
  rw [map_add, inner_add_right, real_inner_self_eq_norm_sq] at h0
  have hab : ‖infinitesimalRepresentation ξ basePointSpinor‖ ^ 2 ≤ ‖infinitesimalRepresentation ξ basePointSpinor‖ * ‖infinitesimalRepresentation ξ w‖ := by
    have := abs_real_inner_le_norm (infinitesimalRepresentation ξ basePointSpinor) (infinitesimalRepresentation ξ w)
    have := neg_abs_le ⟪infinitesimalRepresentation ξ basePointSpinor, infinitesimalRepresentation ξ w⟫
    linarith
  have ha : δN * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ basePointSpinor‖ := by
    have := hN _ (nearBasePointOrbit_basePointSpinor_add hδN 0 (by simpa using hδN)) ξ
    simpa using this
  have hb : ‖infinitesimalRepresentation ξ w‖ ≤ C * ‖ξ‖ * ‖w‖ := infinitesimalRepresentation.le_opNorm₂ ξ w
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hapos : 0 < ‖infinitesimalRepresentation ξ basePointSpinor‖ := lt_of_lt_of_le (mul_pos hδN hξp) ha
  have hab' : ‖infinitesimalRepresentation ξ basePointSpinor‖ ≤ ‖infinitesimalRepresentation ξ w‖ := le_of_mul_le_mul_left (by nlinarith) hapos
  have hw' : C * ‖w‖ < δN := by
    have h1 : C * ‖w‖ ≤ C * (δN / (C + 1)) := mul_le_mul_of_nonneg_left hw.le hC
    have h2 : C * (δN / (C + 1)) < δN := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  nlinarith
end

theorem eq_zero_of_gaugeAction_constantFrameChange_mem_slice {δa : ℝ} (H : ∀ w : MatterSpace, ‖w‖ < δa → ∀ ξ : GaugeAlgebra, infinitesimalRepresentation ξ (basePointSpinor + w) ∈ orthogonalSlice basePointSpinor → ξ = 0)
    {p : ℍ} {h : GaugeAmbientAlgebra 2 2} (hp : ‖p‖ = 1) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (w : MatterSpace) (hw : ‖w‖ < δa) (ξ : GaugeAlgebra)
    (hm : infinitesimalRepresentation ξ (constantFrameChange p h basePointSpinor + w) ∈ orthogonalSlice (constantFrameChange p h basePointSpinor)) : ξ = 0 := by
  have hp' : ‖star p‖ = 1 := by rw [norm_star, hp]
  have e : constantFrameChange p h basePointSpinor + w = constantFrameChange p h (basePointSpinor + constantFrameChange (star p) (star h) w) := by
    rw [map_add, constantFrameChange_constantFrameChange_star hp hh]
  rw [e, gaugeAction_constantFrameChange hp hh, constantFrameChange_mem_orthogonalSlice_iff hp hh] at hm
  have := H _ (by rwa [norm_constantFrameChange hp' (Unitary.star_mem hh)]) _ hm
  rw [← adjointAction_adjointAction_star hh ξ, this, map_zero]

def momentMapCLM : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra :=
  ∑ α : GaugeAlgebraBasisIndex 2 2, ((ContinuousLinearMap.smulRightL ℝ MatterSpace GaugeAlgebra).flip (InfinitesimalGaugeAlgebra.basisVector α)) ∘L
    innerSL ℝ ∘L bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α)

theorem momentMapCLM_apply (v w : MatterSpace) : momentMapCLM v w = ∑ β, ⟪bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector β) v, w⟫ • InfinitesimalGaugeAlgebra.basisVector β := by
  simp [momentMapCLM, -Fintype.sum_sum_type]; rfl

theorem inner_momentMapCLM (v w : MatterSpace) (ξ : GaugeAlgebra) : ⟪momentMapCLM v w, ξ⟫ = ⟪infinitesimalRepresentation ξ v, w⟫ := by
  rw [momentMapCLM_apply]
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  simp only [sum_inner, inner_smul_left, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, inner_smul_left]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [real_inner_comm ξ (InfinitesimalGaugeAlgebra.basisVector β), GaugeAlgebraCoordinates.inner_basisVector]
  simp only [starRingEnd_apply, star_trivial]; ring

theorem momentMapCLM_eq_zero_iff (v w : MatterSpace) : momentMapCLM v w = 0 ↔ w ∈ orthogonalSlice v := by
  constructor
  · intro H ξ; rw [← inner_momentMapCLM, H, inner_zero_left]
  · intro H
    have : ⟪momentMapCLM v w, momentMapCLM v w⟫ = 0 := by rw [inner_momentMapCLM]; exact H _
    exact inner_self_eq_zero.1 this

theorem isUnit_of_injective (f : GaugeAlgebra →L[ℝ] GaugeAlgebra) (hf : Function.Injective f) : IsUnit f := by
  have hs : Function.Surjective f := LinearMap.injective_iff_surjective.1 hf
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.2 hf) (LinearMap.range_eq_top.2 hs)
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ GaugeAlgebra).symm e, by ext v; rfl⟩

def sliceEquationMap (s w : MatterSpace) : GaugeAlgebra →L[ℝ] GaugeAlgebra := (momentMapCLM s).comp (infinitesimalRepresentation.flip (s + w))

def sliceSolutionMap (s w : MatterSpace) : MatterSpace →L[ℝ] GaugeAlgebra := (Ring.inverse (sliceEquationMap s w)).comp (momentMapCLM s)

theorem isUnit_sliceEquationMap (s w : MatterSpace) (H : ∀ ξ : GaugeAlgebra, infinitesimalRepresentation ξ (s + w) ∈ orthogonalSlice s → ξ = 0) : IsUnit (sliceEquationMap s w) := by
  refine isUnit_of_injective _ fun a b hab => ?_
  have : sliceEquationMap s w (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have h2 : infinitesimalRepresentation (a - b) (s + w) ∈ orthogonalSlice s := (momentMapCLM_eq_zero_iff _ _).1 this
  exact sub_eq_zero.1 (H _ h2)

theorem sub_gaugeAction_sliceSolutionMap_mem_orthogonalSlice (s w : MatterSpace) (hu : IsUnit (sliceEquationMap s w)) (φ : MatterSpace) : φ - infinitesimalRepresentation (sliceSolutionMap s w φ) (s + w) ∈ orthogonalSlice s := by
  rw [← momentMapCLM_eq_zero_iff, map_sub]
  have : momentMapCLM s (infinitesimalRepresentation (sliceSolutionMap s w φ) (s + w)) = (sliceEquationMap s w * Ring.inverse (sliceEquationMap s w)) (momentMapCLM s φ) := rfl
  rw [this, Ring.mul_inverse_cancel _ hu]; simp

theorem contDiffAt_sliceSolutionMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s w : E → MatterSpace) (z : E)
    (hs : ContDiffAt ℝ ∞ s z) (hw : ContDiffAt ℝ ∞ w z) (hu : IsUnit (sliceEquationMap (s z) (w z))) :
    ContDiffAt ℝ ∞ (fun q => sliceSolutionMap (s q) (w q)) z := by
  obtain ⟨u, hu⟩ := hu
  have hM : ContDiffAt ℝ ∞ (fun q => sliceEquationMap (s q) (w q)) z :=
    (momentMapCLM.contDiff.contDiffAt.comp z hs).clm_comp (infinitesimalRepresentation.flip.contDiff.contDiffAt.comp z (hs.add hw))
  have hi := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu] at hi
  exact (hi.comp z hM).clm_comp (momentMapCLM.contDiff.contDiffAt.comp z hs)

end MomentMapSlice
end MonopoleEquations
