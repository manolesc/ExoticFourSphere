import MonopoleEquations.NeckMetricEstimates.ShearCoframe
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity

theorem norm_shearCoframe_sq (A B : ℂ →L[ℝ] ℂ) (v : RealFourSpace) :
    ‖shearCoframe A B v‖ ^ 2 = ‖firstComplexCoord v + A (secondComplexCoord v)‖ ^ 2 + ‖B (secondComplexCoord v)‖ ^ 2 := by
  rw [norm_sq_eq_add_norm_sq_complexCoords, firstComplexCoord_shearCoframe, secondComplexCoord_shearCoframe]

theorem norm_le_norm_shearCoframe_zero (B : ℂ →L[ℝ] ℂ) (c : ℝ) (hc : 0 < c) (hB : ∀ w, c * ‖w‖ ≤ ‖B w‖) (v : RealFourSpace) :
    min 1 c * ‖v‖ ≤ ‖shearCoframe 0 B v‖ := by
  have hm0 : 0 ≤ min 1 c := le_min zero_le_one hc.le
  have hm1 : min 1 c ≤ 1 := min_le_left _ _
  have hmc : min 1 c ≤ c := min_le_right _ _
  have h1 := norm_shearCoframe_sq 0 B v
  simp only [ContinuousLinearMap.zero_apply, add_zero] at h1
  have h2 := norm_sq_eq_add_norm_sq_complexCoords v
  have hb := hB (secondComplexCoord v)
  have hb' : (min 1 c * ‖secondComplexCoord v‖) ^ 2 ≤ ‖B (secondComplexCoord v)‖ ^ 2 := by
    have : min 1 c * ‖secondComplexCoord v‖ ≤ ‖B (secondComplexCoord v)‖ :=
      le_trans (mul_le_mul_of_nonneg_right hmc (norm_nonneg _)) hb
    exact pow_le_pow_left₀ (by positivity) this 2
  have ha : (min 1 c * ‖firstComplexCoord v‖) ^ 2 ≤ ‖firstComplexCoord v‖ ^ 2 := by
    have : min 1 c * ‖firstComplexCoord v‖ ≤ ‖firstComplexCoord v‖ := by
      calc min 1 c * ‖firstComplexCoord v‖ ≤ 1 * ‖firstComplexCoord v‖ := mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
        _ = _ := one_mul _
    exact pow_le_pow_left₀ (by positivity) this 2
  have key : (min 1 c * ‖v‖) ^ 2 ≤ ‖shearCoframe 0 B v‖ ^ 2 := by
    rw [mul_pow, h2, h1]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp key

def secondCoordEmbedding : (ℂ →L[ℝ] ℂ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => ofComplexCoords 0 (B ∘L secondComplexCoord)
      map_add' := fun B B' => by ext v i; fin_cases i <;> simp [ofComplexCoords_apply]
      map_smul' := fun r B => by ext v i; fin_cases i <;> simp [ofComplexCoords_apply] }

theorem shearCoframe_zero_left (B : ℂ →L[ℝ] ℂ) : shearCoframe 0 B = projFirstPlane + secondCoordEmbedding B := by
  ext v i
  fin_cases i <;> simp [shearCoframe, projFirstPlane, secondCoordEmbedding, ofComplexCoords_apply]

theorem exists_bound_coframeComplexSecondDeriv_coframeDeriv [Fact CoframeComplexSecondDerivCalculus] {ι : Type} (Zf : ι → ℂ → ℂ) (g : ι → ℂ → ℝ) (z : ι → ℂ) (c : ℝ) (hc : 0 < c)
    (hZ : HasUniformDerivBounds 2 (fun i => ({z i} : Set ℂ)) 1 Zf) (hlow : ∀ i v, c * ‖v‖ ≤ ‖fderiv ℝ (Zf i) (z i) v‖)
    (hg : HasUniformDerivBounds 2 (fun i => ({z i} : Set ℂ)) 1 g) :
    ∃ C, ∀ i (x : RealFourSpace), (realFourSpaceToComplexPair x).2 = z i →
      ‖coframeComplexSecondDeriv (fun y => shearCoframe 0 (fderiv ℝ (Zf i) (realFourSpaceToComplexPair y).2)) (fun y => g i (realFourSpaceToComplexPair y).2) x‖ ≤ C ∧
      ‖coframeDeriv (fun y => shearCoframe 0 (fderiv ℝ (Zf i) (realFourSpaceToComplexPair y).2)) (fun y => g i (realFourSpaceToComplexPair y).2) x‖ ≤ C := by
  let ι' := {p : ι × RealFourSpace // (realFourSpaceToComplexPair p.2).2 = z p.1}
  let S : ι' → Set (ℝ × RealFourSpace) := fun j => {((0 : ℝ), j.1.2)}
  let S' : ι' → Set ℂ := fun j => {z j.1.1}
  let hh : ℝ × RealFourSpace →L[ℝ] ℂ := secondComplexCoord ∘L ContinuousLinearMap.snd ℝ ℝ RealFourSpace
  let θ : ι' → ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun j q => shearCoframe 0 (fderiv ℝ (Zf j.1.1) (realFourSpaceToComplexPair q.2).2)
  let u : ι' → ℝ × RealFourSpace → ℝ := fun j q => g j.1.1 (realFourSpaceToComplexPair q.2).2
  have hmaps : ∀ j, MapsTo (hh : ℝ × RealFourSpace → ℂ) (S j) (S' j) := by
    intro j q hq
    simp only [S, mem_singleton_iff] at hq
    subst hq
    simp only [S', mem_singleton_iff, hh, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    rw [← realFourSpaceToComplexPair_snd_eq]; exact j.2
  have hsm : ∀ j, ∀ q ∈ S j, IsSmoothNear (hh : ℝ × RealFourSpace → ℂ) q :=
    fun j q _ => IsSmoothNearCalculus.isSmoothNear_of_contDiff hh.contDiff q
  have hder : ∀ k, HasUniformDerivBounds k S 1 (fun _ : ι' => fderiv ℝ (hh : ℝ × RealFourSpace → ℂ)) := by
    intro k
    have : (fun _ : ι' => fderiv ℝ (hh : ℝ × RealFourSpace → ℂ)) = fun _ _ => hh := by
      funext j q; exact hh.fderiv
    rw [this]
    exact HasUniformDerivBounds.const k S 1 (fun _ => hh) ⟨‖hh‖, fun _ => by simp⟩ (fun _ => zero_le_one)
  have hZ' : HasUniformDerivBounds 2 S' 1 (fun j : ι' => Zf j.1.1) := HasUniformDerivBounds.reindex (fun j : ι' => j.1.1) hZ
  have hg' : HasUniformDerivBounds 2 S' 1 (fun j : ι' => g j.1.1) := HasUniformDerivBounds.reindex (fun j : ι' => j.1.1) hg
  have hdZ : HasUniformDerivBounds 1 S' 1 (fun j : ι' => fderiv ℝ (Zf j.1.1)) := ((HasUniformDerivBounds.succ_iff _).mp hZ').2
  have hF : HasUniformDerivBounds 1 S' 1 (fun (j : ι') (ξ : ℂ) => shearCoframe 0 (fderiv ℝ (Zf j.1.1) ξ)) := by
    have h1 := HasUniformDerivBounds.continuousLinearMap_comp secondCoordEmbedding hdZ
    have h0 := HasUniformDerivBounds.const 1 S' 1 (fun _ : ι' => projFirstPlane) ⟨‖projFirstPlane‖, fun _ => by simp⟩ (fun _ => zero_le_one)
    have h2 := HasUniformDerivBounds.add h0 h1
    refine HasUniformDerivBounds.congr_eventuallyEq h2 fun j ξ _ => Filter.Eventually.of_forall fun y => ?_
    exact shearCoframe_zero_left _
  have hθ : HasUniformDerivBounds 1 S 1 θ := by
    have := (uniformDerivBoundsClosedUnderComp_holds 0 S 1).1 S' _ (fun _ => (hh : ℝ × RealFourSpace → ℂ)) hF hmaps hsm (hder 0)
    refine HasUniformDerivBounds.congr_eventuallyEq this fun j q _ => Filter.Eventually.of_forall fun y => ?_
    simp only [θ, Function.comp_apply, hh, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', realFourSpaceToComplexPair_snd_eq]
  have hu : HasUniformDerivBounds 2 S 1 u := by
    have := (uniformDerivBoundsClosedUnderComp_holds 1 S 1).1 S' _ (fun _ => (hh : ℝ × RealFourSpace → ℂ)) hg' hmaps hsm (hder 1)
    refine HasUniformDerivBounds.congr_eventuallyEq this fun j q _ => Filter.Eventually.of_forall fun y => ?_
    simp only [u, Function.comp_apply, hh, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', realFourSpaceToComplexPair_snd_eq]
  have hlow' : ∀ j, ∀ q ∈ S j, ∀ v, min 1 c * ‖v‖ ≤ ‖θ j q v‖ := by
    intro j q hq v
    simp only [S, mem_singleton_iff] at hq
    subst hq
    simp only [θ]
    rw [j.2]
    exact norm_le_norm_shearCoframe_zero _ c hc (hlow j.1.1) v
  obtain ⟨⟨_, C1, _, hC1⟩, ⟨_, C2, _, hC2⟩⟩ :=
    (Fact.out : CoframeComplexSecondDerivCalculus).hasUniformDerivBounds 0 S (fun _ => 1) θ u (min 1 c) (lt_min one_pos hc) hθ hlow' hu
  refine ⟨max C1 C2, fun i x hx => ?_⟩
  have e1 := hC1 ⟨(i, x), hx⟩ ((0 : ℝ), x) rfl 0 le_rfl
  have e2 := hC2 ⟨(i, x), hx⟩ ((0 : ℝ), x) rfl 0 le_rfl
  rw [norm_iteratedFDeriv_zero, mul_one] at e1 e2
  exact ⟨e1.trans (le_max_left _ _), e2.trans (le_max_right _ _)⟩

end MidRegionPositivity
end MonopoleEquations
