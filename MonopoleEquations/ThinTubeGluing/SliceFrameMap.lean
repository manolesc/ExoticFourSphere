import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.ThinTubeGluing.SliceFrameMapGroupAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SliceFrameMap

theorem slice_add_sub_cancel (a b : MatterSpace) : a + (b - a) = b := by abel
theorem slice_add_sub_cancel_left (a b : MatterSpace) : a + b - a = b := by abel

def MovesIntoSlice (δ₀ : ℝ) (v : MatterSpace) (γ : GaugeAmbientAlgebra 2 2) : Prop :=
  γ ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction γ v - firstRepBasePointAtOne ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.groupAction γ v - firstRepBasePointAtOne‖ < δ₀

def smoothCutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - 4 * x)

theorem smoothCutoff_eq_one_of_le {x : ℝ} (hx : x ≤ 1 / 4) : smoothCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem smoothCutoff_eq_zero_of_le {x : ℝ} (hx : 1 / 2 ≤ x) : smoothCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem contDiff_smoothCutoff : ContDiff ℝ ∞ smoothCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

open Classical in
def sliceFrameMap (δ₀ : ℝ) (v : MatterSpace) : EquationSpace →L[ℝ] EquationSpace :=
  if h : ∃ γ, MovesIntoSlice δ₀ v γ then smoothCutoff (distSeedOrbit v ^ 2 / δ₀ ^ 2) • equationSymmetryAction (1, 1, star h.choose) else 0

theorem sliceFrameMap_eq_zero_of_not_exists {δ₀ : ℝ} {v : MatterSpace} (h : ¬∃ γ, MovesIntoSlice δ₀ v γ) : sliceFrameMap δ₀ v = 0 := by
  rw [sliceFrameMap, dif_neg h]

theorem norm_imaginaryUnits_one : ‖imaginaryUnits 1‖ = 1 := by
  have h : ‖imaginaryUnits 1‖ ^ 2 = 1 := by simp [imaginaryUnits, norm_quaternionMk_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

theorem normalizesImagI_imaginaryUnits_one : NormalizesImagI (imaginaryUnits 1) := Or.inr ⟨by simp [imaginaryUnits], by simp [imaginaryUnits]⟩

theorem mk_conj_imaginaryUnitGauge_mul_negationLift (γ : GaugeAmbientAlgebra 2 2) (hnG : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ((1, 1, imaginaryUnitGauge * γ * star imaginaryUnitGauge) : SpinGaugeMonoid 2 2) * negationLift = negationLift * (1, 1, γ) := by
  simp only [negationLift, Prod.mk_mul_mk, one_mul, mul_one, mul_assoc, Unitary.star_mul_self_of_mem hnG]

section
variable (hA : FrameChangeActionProperties)
include hA

theorem groupAction_star_groupAction_of_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := by
  rw [← groupAction_mul_apply hA _ _ (Unitary.star_mem hg) hg, Unitary.star_mul_self_of_mem hg, groupAction_one_apply hA]

theorem movesIntoSlice_groupAction {δ₀ : ℝ} {v : MatterSpace} {γ : GaugeAmbientAlgebra 2 2} (h : MovesIntoSlice δ₀ v γ) (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    MovesIntoSlice δ₀ (bifundamentalDoubletFirstRep.groupAction g v) (γ * star g) := by
  have e : bifundamentalDoubletFirstRep.groupAction (γ * star g) (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction γ v := by
    rw [groupAction_mul_apply hA _ _ h.1 (Unitary.star_mem hg), groupAction_star_groupAction_of_mem_unitary hA g hg]
  exact ⟨mul_mem h.1 (Unitary.star_mem hg), e ▸ h.2.1, e ▸ h.2.2⟩

theorem contDiff_groupAction_uncurry : ContDiff ℝ ∞ (fun p : GaugeAmbientAlgebra 2 2 × MatterSpace => bifundamentalDoubletFirstRep.groupAction p.1 p.2) := by
  have hX : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hA
    exact h
  have h2 : ContDiff ℝ ∞ (fun p : GaugeAmbientAlgebra 2 2 × MatterSpace =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).symm ((0 : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)), p.2)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_snd)
  have h1 : ContDiff ℝ ∞ (fun p : GaugeAmbientAlgebra 2 2 × MatterSpace => fieldSymmetryAction ((1, 1, p.1) : SpinGaugeMonoid 2 2)) :=
    hX.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst))
  have e : (fun p : GaugeAmbientAlgebra 2 2 × MatterSpace => bifundamentalDoubletFirstRep.groupAction p.1 p.2) = fun p =>
      (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace) (fieldSymmetryAction ((1, 1, p.1) : SpinGaugeMonoid 2 2)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).symm ((0 : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)), p.2))) := by
    funext p
    rw [groupAction_eq_positiveAction]
    exact (snd_fieldSymmetryAction ((1, 1, p.1) : SpinGaugeMonoid 2 2)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).symm ((0 : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)), p.2))).symm
  rw [e]
  exact (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp (h1.clm_apply h2)

theorem positiveAction_negationLift_involutive (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.positiveAction negationLift v) = v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hXX, -⟩ := hA
  have h := congrArg WithLp.snd (hXX (WithLp.toLp 2 (0, v) : FieldSpace))
  simpa [snd_fieldSymmetryAction] using h

theorem negationLift_mem_unitary : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrot, -, hzK, -, hnG, -⟩ := hA
  rw [hzK]; exact hrot _ _ hnG

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -⟩ := hA
  exact hnG

theorem positiveAction_negationLift_firstRepBasePointAtOne : bifundamentalDoubletFirstRep.positiveAction negationLift firstRepBasePointAtOne = firstRepBasePointAtOne := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPhi, -⟩ := hA
  exact hPhi

theorem groupAction_conj_positiveAction_negationLift_sub (γ : GaugeAmbientAlgebra 2 2) (hγ : γ ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * γ * star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.positiveAction negationLift v) - firstRepBasePointAtOne = bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction γ v - firstRepBasePointAtOne) := by
  have hnG := imaginaryUnitGauge_mem_unitary hA
  have hu : imaginaryUnitGauge * γ * star imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem (mul_mem hnG hγ) (Unitary.star_mem hnG)
  rw [groupAction_eq_positiveAction, groupAction_eq_positiveAction, ← positiveAction_mul_apply hA _ _ (mk_one_one_mem_unitary _ hu) (negationLift_mem_unitary hA), mk_conj_imaginaryUnitGauge_mul_negationLift γ hnG,
    positiveAction_mul_apply hA _ _ (negationLift_mem_unitary hA) (mk_one_one_mem_unitary _ hγ), map_sub, positiveAction_negationLift_firstRepBasePointAtOne hA]

end

section
variable {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (hA : FrameChangeActionProperties)

include hT in
theorem distSeedOrbit_eq_norm_of_movesIntoSlice {v : MatterSpace} {γ : GaugeAmbientAlgebra 2 2} (h : MovesIntoSlice δ₀ v γ) : distSeedOrbit v = ‖bifundamentalDoubletFirstRep.groupAction γ v - firstRepBasePointAtOne‖ := by
  have h2 := (hT.apply_seed_add_of_mem_normalSlice _ h.2.1 h.2.2).2
  rw [slice_add_sub_cancel] at h2
  rw [← (hT.distSeedOrbit_invariant v).1 γ h.1, h2]

include hT in
theorem sliceFrameMap_eq_zero_of_lt_distSeedOrbit {v : MatterSpace} (hv : 3 / 4 * δ₀ < distSeedOrbit v) : sliceFrameMap δ₀ v = 0 := by
  have hδ := hT.radius_pos_and_le.1
  by_cases hex : ∃ γ, MovesIntoSlice δ₀ v γ
  · rw [sliceFrameMap, dif_pos hex, smoothCutoff_eq_zero_of_le, zero_smul]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact sliceFrameMap_eq_zero_of_not_exists hex

include hT hA

theorem movesIntoSlice_negationLift {v : MatterSpace} {γ : GaugeAmbientAlgebra 2 2} (h : MovesIntoSlice δ₀ v γ) :
    MovesIntoSlice δ₀ (bifundamentalDoubletFirstRep.positiveAction negationLift v) (imaginaryUnitGauge * γ * star imaginaryUnitGauge) := by
  have hnG := imaginaryUnitGauge_mem_unitary hA
  refine ⟨mul_mem (mul_mem hnG h.1) (Unitary.star_mem hnG), ?_, ?_⟩
  · rw [groupAction_conj_positiveAction_negationLift_sub hA γ h.1]
    exact (hT.diagonal_fixes_seed_and_slice (imaginaryUnits 1) norm_imaginaryUnits_one normalizesImagI_imaginaryUnits_one).2.2.2 _ h.2.1
  · rw [groupAction_conj_positiveAction_negationLift_sub hA γ h.1, norm_positiveAction hA _ (negationLift_mem_unitary hA)]
    exact h.2.2

theorem equationSymmetryAction_star_eq_of_movesIntoSlice {v : MatterSpace} {γ₁ γ₂ : GaugeAmbientAlgebra 2 2} (h₁ : MovesIntoSlice δ₀ v γ₁) (h₂ : MovesIntoSlice δ₀ v γ₂) (y : EquationSpace) :
    equationSymmetryAction (1, 1, star γ₂) y = equationSymmetryAction (1, 1, star γ₁) y := by
  have hu : γ₁ * star γ₂ ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem h₁.1 (Unitary.star_mem h₂.1)
  have e : bifundamentalDoubletFirstRep.groupAction (γ₁ * star γ₂) (firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction γ₂ v - firstRepBasePointAtOne)) = firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction γ₁ v - firstRepBasePointAtOne) := by
    rw [slice_add_sub_cancel, slice_add_sub_cancel, groupAction_mul_apply hA _ _ h₁.1 (Unitary.star_mem h₂.1), groupAction_star_groupAction_of_mem_unitary hA γ₂ h₂.1]
  obtain ⟨-, hact, hAd, -⟩ := hT.eq_of_groupAction_seed_add_eq _ hu _ h₂.2.1 _ h₁.2.1 h₂.2.2 h₁.2.2 e
  have hk : ((1, 1, star γ₂) : SpinGaugeMonoid 2 2) = (1, 1, star γ₁) * (1, 1, γ₁ * star γ₂) := by
    rw [Prod.mk_mul_mk, Prod.mk_mul_mk, ← mul_assoc, Unitary.star_mul_self_of_mem h₁.1, one_mul, one_mul]
  rw [hk, equationSymmetryAction_mul_apply hA _ _ (mk_one_one_mem_unitary _ (Unitary.star_mem h₁.1)) (mk_one_one_mem_unitary _ hu), equationSymmetryAction_eq_self_of_groupAction_eq_one hA _ hact hAd]

theorem sliceFrameMap_apply_of_movesIntoSlice {v : MatterSpace} {γ : GaugeAmbientAlgebra 2 2} (h : MovesIntoSlice δ₀ v γ) (w : EquationSpace) :
    sliceFrameMap δ₀ v w = smoothCutoff (‖bifundamentalDoubletFirstRep.groupAction γ v - firstRepBasePointAtOne‖ ^ 2 / δ₀ ^ 2) • equationSymmetryAction (1, 1, star γ) w := by
  have hex : ∃ γ, MovesIntoSlice δ₀ v γ := ⟨γ, h⟩
  rw [sliceFrameMap, dif_pos hex, ContinuousLinearMap.smul_apply, distSeedOrbit_eq_norm_of_movesIntoSlice hT h, equationSymmetryAction_star_eq_of_movesIntoSlice hT hA h hex.choose_spec]

theorem sliceFrameMap_eq_zero_of_le_norm (v : MatterSpace) (hv : 10 ≤ ‖v‖) : sliceFrameMap δ₀ v = 0 := by
  apply sliceFrameMap_eq_zero_of_not_exists
  rintro ⟨γ, h⟩
  have h1 := norm_groupAction hA γ h.1 v
  have h2 := norm_sub_norm_le (bifundamentalDoubletFirstRep.groupAction γ v) firstRepBasePointAtOne
  have := hT.radius_pos_and_le.2
  linarith [h.2.2, norm_firstRepBasePointAtOne_le_two]

theorem sliceFrameMap_groupAction_apply (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) (w : EquationSpace) :
    sliceFrameMap δ₀ (bifundamentalDoubletFirstRep.groupAction g v) w = equationSymmetryAction (1, 1, g) (sliceFrameMap δ₀ v w) := by
  by_cases hex : ∃ γ, MovesIntoSlice δ₀ v γ
  · obtain ⟨γ, h⟩ := hex
    have h' := movesIntoSlice_groupAction hA h g hg
    rw [sliceFrameMap_apply_of_movesIntoSlice hT hA h' w, sliceFrameMap_apply_of_movesIntoSlice hT hA h w, map_smul, groupAction_mul_apply hA _ _ h.1 (Unitary.star_mem hg),
      groupAction_star_groupAction_of_mem_unitary hA g hg]
    congr 1
    rw [show ((1, 1, star (γ * star g)) : SpinGaugeMonoid 2 2) = (1, 1, g) * (1, 1, star γ) by simp [star_mul],
      equationSymmetryAction_mul_apply hA _ _ (mk_one_one_mem_unitary g hg) (mk_one_one_mem_unitary _ (Unitary.star_mem h.1))]
  · have hex' : ¬∃ γ, MovesIntoSlice δ₀ (bifundamentalDoubletFirstRep.groupAction g v) γ := by
      rintro ⟨γ, h⟩
      have := movesIntoSlice_groupAction hA h (star g) (Unitary.star_mem hg)
      rw [groupAction_star_groupAction_of_mem_unitary hA g hg, star_star] at this
      exact hex ⟨_, this⟩
    rw [sliceFrameMap_eq_zero_of_not_exists hex', sliceFrameMap_eq_zero_of_not_exists hex]
    simp

theorem sliceFrameMap_add_apply_of_mem_normalSlice (φ : RepresentationSpace) (hφ : φ ∈ normalSlice) (hn : ‖φ‖ < δ₀ / 2) (w : EquationSpace) : sliceFrameMap δ₀ (firstRepBasePointAtOne + φ) w = w := by
  have hδ := hT.radius_pos_and_le.1
  have h : MovesIntoSlice δ₀ (firstRepBasePointAtOne + φ) 1 := by
    refine ⟨one_mem _, ?_, ?_⟩ <;> rw [groupAction_one_apply hA, slice_add_sub_cancel_left]
    · exact hφ
    · linarith
  rw [sliceFrameMap_apply_of_movesIntoSlice hT hA h w, groupAction_one_apply hA, slice_add_sub_cancel_left, star_one, smoothCutoff_eq_one_of_le, one_smul]
  · exact equationSymmetryAction_one_apply hA w
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg φ]

theorem sliceFrameMap_negationLift_apply (v : MatterSpace) (w : EquationSpace) : sliceFrameMap δ₀ (bifundamentalDoubletFirstRep.positiveAction negationLift v) (equationSymmetryAction negationLift w) = equationSymmetryAction negationLift (sliceFrameMap δ₀ v w) := by
  have hnG := imaginaryUnitGauge_mem_unitary hA
  have hzK := negationLift_mem_unitary hA
  by_cases hex : ∃ γ, MovesIntoSlice δ₀ v γ
  · obtain ⟨γ, h⟩ := hex
    have hu : imaginaryUnitGauge * γ * star imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem (mul_mem hnG h.1) (Unitary.star_mem hnG)
    rw [sliceFrameMap_apply_of_movesIntoSlice hT hA (movesIntoSlice_negationLift hT hA h) _, sliceFrameMap_apply_of_movesIntoSlice hT hA h w, map_smul, groupAction_conj_positiveAction_negationLift_sub hA γ h.1,
      norm_positiveAction hA _ hzK]
    congr 1
    have hs : star (imaginaryUnitGauge * γ * star imaginaryUnitGauge) = imaginaryUnitGauge * star γ * star imaginaryUnitGauge := by simp [star_mul, mul_assoc]
    rw [← equationSymmetryAction_mul_apply hA _ _ (mk_one_one_mem_unitary _ (Unitary.star_mem hu)) hzK, hs, mk_conj_imaginaryUnitGauge_mul_negationLift _ hnG,
      equationSymmetryAction_mul_apply hA _ _ hzK (mk_one_one_mem_unitary _ (Unitary.star_mem h.1))]
  · have hex' : ¬∃ γ, MovesIntoSlice δ₀ (bifundamentalDoubletFirstRep.positiveAction negationLift v) γ := by
      rintro ⟨γ, h⟩
      have := movesIntoSlice_negationLift hT hA h
      rw [positiveAction_negationLift_involutive hA] at this
      exact hex ⟨_, this⟩
    rw [sliceFrameMap_eq_zero_of_not_exists hex', sliceFrameMap_eq_zero_of_not_exists hex]
    simp

theorem contDiff_sliceFrameMap : ContDiff ℝ ∞ (sliceFrameMap δ₀) := by
  have hδ := hT.radius_pos_and_le.1
  have hcU : Continuous distSeedOrbit := by unfold distSeedOrbit; exact continuous_infDist_pt _
  have hY : ContDiff ℝ ∞ (equationSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hA
    exact h
  rw [contDiff_iff_contDiffAt]
  intro v₀
  by_cases hv : distSeedOrbit v₀ < δ₀
  · obtain ⟨W, γ, hWo, hvW, hγ, hγg⟩ := hT.exists_smooth_local_slice_gauge v₀ hv
    have hW' : IsOpen (W ∩ {v | distSeedOrbit v < δ₀}) := hWo.inter (isOpen_lt hcU continuous_const)
    have h0 : ContDiffOn ℝ ∞ (fun v : RepresentationSpace => (γ v, v)) W := hγ.prodMk contDiffOn_id
    have h1 : ContDiffOn ℝ ∞ (fun v => bifundamentalDoubletFirstRep.groupAction (γ v) v) W := by
      have := (contDiff_groupAction_uncurry hA).comp_contDiffOn h0
      exact this
    have hF : ContDiffOn ℝ ∞ (fun v => smoothCutoff (‖bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne‖ ^ 2 / δ₀ ^ 2) •
        equationSymmetryAction ((1, 1, star (γ v)) : SpinGaugeMonoid 2 2)) W := by
      have hb : ContDiffOn ℝ ∞ (fun v => smoothCutoff (‖bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne‖ ^ 2 / δ₀ ^ 2)) W :=
        contDiff_smoothCutoff.comp_contDiffOn (((contDiff_norm_sq ℝ).comp_contDiffOn (h1.sub contDiffOn_const)).div_const _)
      have hy : ContDiffOn ℝ ∞ (fun v => equationSymmetryAction ((1, 1, star (γ v)) : SpinGaugeMonoid 2 2)) W :=
        hY.comp_contDiffOn (contDiffOn_const.prodMk (contDiffOn_const.prodMk (contDiff_star.comp_contDiffOn hγ)))
      exact hb.smul hy
    have heq : sliceFrameMap δ₀ =ᶠ[𝓝 v₀] fun v => smoothCutoff (‖bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne‖ ^ 2 / δ₀ ^ 2) •
        equationSymmetryAction ((1, 1, star (γ v)) : SpinGaugeMonoid 2 2) := by
      filter_upwards [hW'.mem_nhds ⟨hvW, hv⟩] with v hv'
      ext1 w
      rw [ContinuousLinearMap.smul_apply]
      exact sliceFrameMap_apply_of_movesIntoSlice hT hA (hγg v hv'.1) w
    exact (hF.contDiffAt (hWo.mem_nhds hvW)).congr_of_eventuallyEq heq
  · have heq : sliceFrameMap δ₀ =ᶠ[𝓝 v₀] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const hcU).mem_nhds
        (show 3 / 4 * δ₀ < distSeedOrbit v₀ by linarith [not_lt.mp hv])] with v hv'
      exact sliceFrameMap_eq_zero_of_lt_distSeedOrbit hT hv'
    exact contDiffAt_const.congr_of_eventuallyEq heq

end
end SliceFrameMap

theorem existsEquivariantFrameFunction [Fact FrameChangeActionProperties] : ExistsEquivariantFrameFunction := by
  intro δ₀ n hT
  have hA : FrameChangeActionProperties := Fact.out
  exact ⟨SliceFrameMap.sliceFrameMap δ₀, SliceFrameMap.contDiff_sliceFrameMap hT hA, SliceFrameMap.sliceFrameMap_eq_zero_of_le_norm hT hA, SliceFrameMap.sliceFrameMap_groupAction_apply hT hA,
    SliceFrameMap.sliceFrameMap_add_apply_of_mem_normalSlice hT hA, SliceFrameMap.sliceFrameMap_negationLift_apply hT hA⟩

instance instFactExistsSliceFrameMap [Fact FrameChangeActionProperties] : Fact ExistsEquivariantFrameFunction := ⟨existsEquivariantFrameFunction⟩

end MonopoleEquations
