import MonopoleEquations.QuotientGluingModel.LogEndChart

open Set Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations
namespace LogEndCharts
open BubbleGluing

lemma two_le_exp_of_one_le {x : ℝ} (h : 1 ≤ x) : 2 ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

lemma ne_of_two_le_norm_of_norm_lt_two {z : ℂ} (hz : 2 ≤ ‖z‖) (c : ℂ) (hc : ‖c‖ < 2) : z ≠ c := by
  rintro rfl; linarith

lemma norm_neg_half_lt_two : ‖(-1 / 2 : ℂ)‖ < 2 := by norm_num
lemma norm_half_lt_two : ‖(1 / 2 : ℂ)‖ < 2 := by norm_num

lemma logNorm_inv (z : ℂ) : logNorm z⁻¹ = -logNorm z := by
  unfold logNorm; rw [norm_inv, Real.log_inv]

lemma hundred_le_heightUnit (g : GluingData) (hL : 100000 ≤ g.depth) : 100 ≤ g.heightUnit := by
  unfold GluingData.heightUnit; linarith

lemma one_le_sub_div_inv_heightUnit (g : GluingData) (hL : 100000 ≤ g.depth) (C : ℝ) (hC : 200 ≤ C) : 1 ≤ (C - 90) / (1 / g.heightUnit) := by
  have := hundred_le_heightUnit g hL
  rw [div_div_eq_mul_div, div_one]
  nlinarith

def logEndChartOfTwoLeNorm (g : GluingData) (hL : 100000 ≤ g.depth) (U : Set ℂ) (e : ℂ → ℝ) (q N : ℂ → ℂ) (C : ℝ) (hC : 200 ≤ C)
    (he : ∀ w ∈ U, e w = C - 1 / g.heightUnit * logNorm (q w)) (hq : ContinuousOn q U)
    (hN : ContinuousOn N {z | 2 ≤ ‖z‖}) (hNU : ∀ z, 2 ≤ ‖z‖ → N z ∈ U)
    (hqN : ∀ z, 2 ≤ ‖z‖ → q (N z) = z) (hNq : ∀ w ∈ U, N (q w) = w) : LogEndChart U e where
  coord := q
  inv := N
  slope := 1 / g.heightUnit
  offset := C
  slope_pos := by have := hundred_le_heightUnit g hL; positivity
  one_le_clampRadius := le_trans (by norm_num) (two_le_exp_of_one_le (one_le_sub_div_inv_heightUnit g hL C hC))
  eq_offset_sub_mul_logNorm := he
  continuousOn_coord := hq
  continuousOn_inv := hN.mono fun z hz => (two_le_exp_of_one_le (one_le_sub_div_inv_heightUnit g hL C hC)).trans hz
  inv_mem := fun z hz => hNU z ((two_le_exp_of_one_le (one_le_sub_div_inv_heightUnit g hL C hC)).trans hz)
  coord_inv := fun z hz => hqN z ((two_le_exp_of_one_le (one_le_sub_div_inv_heightUnit g hL C hC)).trans hz)
  inv_coord := hNq

lemma two_mul_add_one_ne_zero (z : ℂ) (hz : 2 ≤ ‖z‖) : 2 * z + 1 ≠ 0 := fun h =>
  ne_of_two_le_norm_of_norm_lt_two hz (-1 / 2) norm_neg_half_lt_two (by linear_combination h / 2)
lemma two_mul_sub_one_ne_zero (z : ℂ) (hz : 2 ≤ ‖z‖) : 2 * z - 1 ≠ 0 := fun h =>
  ne_of_two_le_norm_of_norm_lt_two hz (1 / 2) norm_half_lt_two (by linear_combination h / 2)

lemma inv_localCoordAtOne (u : ℂ) : (localCoordAtOne u)⁻¹ = (u + 1) / (2 * (u - 1)) := by rw [localCoordAtOne, inv_div]
lemma inv_transitionAtZero (u : ℂ) : (transitionAtZero u)⁻¹ = (2 - u) / (2 * u) := by rw [transitionAtZero, inv_div]
lemma inv_transitionAtInfinity (u : ℂ) : (transitionAtInfinity u)⁻¹ = (2 * u - 1) / 2 := by rw [transitionAtInfinity, inv_div]

def normalizingMapAtOne (z : ℂ) : ℂ := (2 * z + 1) / (2 * z - 1)

lemma normalizingMapAtOne_ne_one (z : ℂ) (hz : 2 ≤ ‖z‖) : normalizingMapAtOne z ≠ 1 := by
  unfold normalizingMapAtOne
  rw [Ne, div_eq_one_iff_eq (two_mul_sub_one_ne_zero z hz)]
  intro h
  exact two_ne_zero (by linear_combination h : (2 : ℂ) = 0)

lemma normalizingMapAtOne_ne_zero (z : ℂ) (hz : 2 ≤ ‖z‖) : normalizingMapAtOne z ≠ 0 :=
  div_ne_zero (two_mul_add_one_ne_zero z hz) (two_mul_sub_one_ne_zero z hz)

lemma inv_localCoordAtOne_normalizingMapAtOne (z : ℂ) (hz : 2 ≤ ‖z‖) : (localCoordAtOne (normalizingMapAtOne z))⁻¹ = z := by
  have h1 := two_mul_sub_one_ne_zero z hz
  have hn := sub_ne_zero.2 (normalizingMapAtOne_ne_one z hz)
  rw [inv_localCoordAtOne, div_eq_iff (mul_ne_zero two_ne_zero hn)]
  unfold normalizingMapAtOne
  field_simp
  ring

lemma normalizingMapAtOne_inv_localCoordAtOne (u : ℂ) (hu : u ≠ 1) : normalizingMapAtOne ((localCoordAtOne u)⁻¹) = u := by
  have hu' := sub_ne_zero.2 hu
  rw [inv_localCoordAtOne]
  unfold normalizingMapAtOne
  have e1 : 2 * ((u + 1) / (2 * (u - 1))) + 1 = 2 * u / (u - 1) := by field_simp; ring
  have e2 : 2 * ((u + 1) / (2 * (u - 1))) - 1 = 2 / (u - 1) := by field_simp; ring
  rw [e1, e2]
  field_simp

lemma continuousOn_normalizingMapAtOne : ContinuousOn normalizingMapAtOne {z | 2 ≤ ‖z‖} := by
  refine ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) ?_
  intro z hz
  exact two_mul_sub_one_ne_zero z hz

section
variable (g : GluingData) (hL : 100000 ≤ g.depth)
include hL

def logEndChartTransitionAtZero {C : ℝ} (e : ℂ → ℝ) (he : ∀ w, e w = g.scaledLogNorm (transitionAtZero w) + C) (hC : 200 ≤ C) :
    LogEndChart {w : ℂ | w ≠ 0 ∧ w ≠ 1} e :=
  logEndChartOfTwoLeNorm g hL _ e (fun w => (transitionAtZero w)⁻¹) (fun z => 2 / (2 * z + 1)) C hC
    (fun w _ => by rw [he, logNorm_inv]; unfold GluingData.scaledLogNorm; ring)
    (by
      have : (fun w => (transitionAtZero w)⁻¹) = fun w => (2 - w) / (2 * w) := funext inv_transitionAtZero
      rw [this]
      exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.mul continuousOn_id)
        fun w hw => mul_ne_zero two_ne_zero hw.1)
    (continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun z hz => two_mul_add_one_ne_zero z hz)
    (fun z hz => by
      have h := two_mul_add_one_ne_zero z hz
      refine ⟨div_ne_zero two_ne_zero h, ?_⟩
      rw [Ne, div_eq_one_iff_eq h]
      intro h'
      exact ne_of_two_le_norm_of_norm_lt_two hz (1 / 2) norm_half_lt_two (by linear_combination -h' / 2))
    (fun z hz => by
      have h := two_mul_add_one_ne_zero z hz
      show (transitionAtZero _)⁻¹ = z
      rw [inv_transitionAtZero]
      field_simp
      ring)
    (fun w hw => by
      show 2 / (2 * (transitionAtZero w)⁻¹ + 1) = w
      have h0 := hw.1
      rw [inv_transitionAtZero]
      have e1 : 2 * ((2 - w) / (2 * w)) + 1 = 2 / w := by field_simp; ring
      rw [e1]
      field_simp)

def logEndChartTransitionAtInfinity {C : ℝ} (e : ℂ → ℝ) (he : ∀ w, e w = g.scaledLogNorm (transitionAtInfinity w) + C) (hC : 200 ≤ C) :
    LogEndChart {w : ℂ | w ≠ 0 ∧ w ≠ 1} e :=
  logEndChartOfTwoLeNorm g hL _ e (fun w => (transitionAtInfinity w)⁻¹) (fun z => z + 1 / 2) C hC
    (fun w _ => by rw [he, logNorm_inv]; unfold GluingData.scaledLogNorm; ring)
    (by
      have : (fun w => (transitionAtInfinity w)⁻¹) = fun w => (2 * w - 1) / 2 := funext inv_transitionAtInfinity
      rw [this]
      exact ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).div continuousOn_const
        fun _ _ => two_ne_zero)
    (continuousOn_id.add continuousOn_const)
    (fun z hz => ⟨fun h => ne_of_two_le_norm_of_norm_lt_two hz (-1 / 2) norm_neg_half_lt_two (by linear_combination h),
      fun h => ne_of_two_le_norm_of_norm_lt_two hz (1 / 2) norm_half_lt_two (by linear_combination h)⟩)
    (fun z _ => by show (transitionAtInfinity _)⁻¹ = z; rw [inv_transitionAtInfinity]; ring)
    (fun w _ => by show (transitionAtInfinity w)⁻¹ + 1 / 2 = w; rw [inv_transitionAtInfinity]; ring)

def logEndChartLocalCoordAtOne {C : ℝ} (e : ℂ → ℝ) (he : ∀ w, e w = g.scaledLogNorm (localCoordAtOne w) + C) (hC : 200 ≤ C) :
    LogEndChart {w : ℂ | w ≠ 0 ∧ w ≠ 1} e :=
  logEndChartOfTwoLeNorm g hL _ e (fun w => (localCoordAtOne w)⁻¹) normalizingMapAtOne C hC
    (fun w _ => by rw [he, logNorm_inv]; unfold GluingData.scaledLogNorm; ring)
    (by
      have : (fun w => (localCoordAtOne w)⁻¹) = fun w => (w + 1) / (2 * (w - 1)) := funext inv_localCoordAtOne
      rw [this]
      exact (continuousOn_id.add continuousOn_const).div
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        fun w hw => mul_ne_zero two_ne_zero (sub_ne_zero.2 hw.2))
    continuousOn_normalizingMapAtOne
    (fun z hz => ⟨normalizingMapAtOne_ne_zero z hz, normalizingMapAtOne_ne_one z hz⟩)
    inv_localCoordAtOne_normalizingMapAtOne
    (fun w hw => normalizingMapAtOne_inv_localCoordAtOne w hw.2)

def logEndChartAtZero {C : ℝ} (e : ℂ → ℝ) (he : ∀ w, e w = g.scaledLogNorm w + C) (hC : 200 ≤ C) :
    LogEndChart {w : ℂ | w ≠ 0 ∧ w ≠ 1} e :=
  logEndChartOfTwoLeNorm g hL _ e (fun w => w⁻¹) (fun z => z⁻¹) C hC
    (fun w _ => by rw [he, logNorm_inv]; unfold GluingData.scaledLogNorm; ring)
    (continuousOn_inv₀.mono fun w hw => hw.1)
    (continuousOn_inv₀.mono fun z hz => ne_of_two_le_norm_of_norm_lt_two hz 0 (by simp))
    (fun z hz => ⟨inv_ne_zero (ne_of_two_le_norm_of_norm_lt_two hz 0 (by simp)), fun h =>
      ne_of_two_le_norm_of_norm_lt_two hz 1 (by norm_num) (inv_eq_iff_eq_inv.1 h |>.trans inv_one)⟩)
    (fun z _ => inv_inv z)
    (fun w _ => inv_inv w)

def logEndChartAtInfinity {C : ℝ} (e : ℂ → ℝ) (he : ∀ w, e w = C - g.scaledLogNorm w) (hC : 200 ≤ C) :
    LogEndChart {w : ℂ | w ≠ 0 ∧ w ≠ 1} e :=
  logEndChartOfTwoLeNorm g hL _ e (fun w => w) (fun z => z) C hC
    (fun w _ => by rw [he]; unfold GluingData.scaledLogNorm; ring)
    continuousOn_id continuousOn_id
    (fun z hz => ⟨ne_of_two_le_norm_of_norm_lt_two hz 0 (by simp), ne_of_two_le_norm_of_norm_lt_two hz 1 (by norm_num)⟩)
    (fun z _ => rfl) (fun w _ => rfl)

end

def faceEndChart (g : GluingData) (hL : 100000 ≤ g.depth) (D : TubeFace) (j : Fin 3) :
    LogEndChart {w : ℂ | w ≠ 0 ∧ w ≠ 1} (g.neighborOffset D j) := by
  cases D <;> rcases j with ⟨_ | _ | _ | n, hj⟩
  all_goals first
    | exact absurd hj (by omega)
    | exact logEndChartTransitionAtZero g hL _ (fun w => rfl) (by norm_num)
    | exact logEndChartTransitionAtInfinity g hL _ (fun w => rfl) (by norm_num)
    | exact logEndChartLocalCoordAtOne g hL _ (fun w => rfl) (by norm_num)
    | exact logEndChartAtZero g hL _ (fun w => rfl) (by norm_num)
    | exact logEndChartAtInfinity g hL _ (fun w => rfl) (by norm_num)

end LogEndCharts

namespace BubbleGluing
open LogEndCharts in
theorem faceBaseIsPathConnected [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] : FaceBaseIsPathConnected := by
  intro g hg D Z h1 h2
  have hA := (Fact.out : TubeStripPropertiesHold) g hg
  have hL := ((Fact.out : ParameterBoundsHold) g hg).depth_ge
  have hUo : IsOpen {w : ℂ | w ≠ 0 ∧ w ≠ 1} := isOpen_ne.inter isOpen_ne
  have hUp : IsPathConnected {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
    have : {w : ℂ | w ≠ 0 ∧ w ≠ 1} = ({0, 1} : Set ℂ)ᶜ := by ext w; simp
    rw [this]
    exact (Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [rank_real_complex]; norm_num)
  refine isPathConnected_of_circle_prod_three_ends _ hUo hUp (g.neighborOffset D) (faceEndChart g hL D) ?_ (cutLevel D) ?_ Z ?_ ?_
  · intro w hw i j hi hj
    exact hA.eq_of_neighborOffset_lt D i j w hw.1 hw.2 hi hj
  · intro j; cases D <;> fin_cases j <;> norm_num [cutLevel]
  · intro x hx
    simp only [mem_prod, mem_ofPred_eq, mem_univ, true_and] at hx
    apply h1
    simp only [mem_prod, mem_ofPred_eq, mem_univ, true_and]
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  · intro x hx
    have h := h2 hx
    simp only [mem_prod, mem_ofPred_eq, mem_univ, true_and] at h ⊢
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

instance instFactFaceBaseIsPathConnected [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] : Fact FaceBaseIsPathConnected :=
  ⟨faceBaseIsPathConnected⟩
end BubbleGluing
end MonopoleEquations
