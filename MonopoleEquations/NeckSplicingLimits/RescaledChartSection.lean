import MonopoleEquations.NeckSplicingLimits.AdjointChiralCodiffOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def liftedGauge (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace) : SpinGaugeMonoid r s := (pq.1, pq.2, g y)

def inverseRescaledChart (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (x : RealFourSpace) : RealFourSpace := (frameLeftRightMulConj e z pq).inverse (lam⁻¹ • (x - z))

def blownUpSection (P : QuaternionicRepresentation r s V) (lam : ℝ) (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s) (β : RealFourSpace → ℝ) (ψ : RealFourSpace → DeformationTargetFiber r s V)
    (y : RealFourSpace) : DeformationTargetFiber r s V := (lam⁻¹ ^ 2) • P.targetFiberAction (star (liftedGauge pq g y)) (β y • ψ y)

def chartSection (P : QuaternionicRepresentation r s V) (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s) (β : RealFourSpace → ℝ)
    (ψ : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) : DeformationTargetFiber r s V := blownUpSection P lam pq g β ψ (inverseRescaledChart e z lam pq x)

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by ext <;> simp }
def gaugeAlgebraStarCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => Prod.ext (funext fun i => Quaternion.star_smul c (a.1 i))
      (funext fun j => by
        show star (c • a.2 j) = c • star (a.2 j)
        rw [star_smul, star_trivial]) }
def spinGaugeStarCLM : SpinGaugeMonoid r s →L[ℝ] SpinGaugeMonoid r s := quaternionStarCLM.prodMap (quaternionStarCLM.prodMap (gaugeAlgebraStarCLM r s))
theorem contDiff_star : ContDiff ℝ ∞ (star : SpinGaugeMonoid r s → SpinGaugeMonoid r s) := by
  have : (star : SpinGaugeMonoid r s → SpinGaugeMonoid r s) = fun k => spinGaugeStarCLM k := funext fun k => rfl
  rw [this]; exact (spinGaugeStarCLM (r := r) (s := s)).contDiff

theorem rescalingMap_eq (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace) :
    rescalingMap e z lam pq y = z + lam • frameLeftRightMulConj e z pq y := rfl

theorem rescalingMap_inverseRescaledChart {e : Frame} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} (hL : (frameLeftRightMulConj e z pq).IsInvertible)
    (hlam : lam ≠ 0) (x : RealFourSpace) : rescalingMap e z lam pq (inverseRescaledChart e z lam pq x) = x := by
  rw [rescalingMap_eq, inverseRescaledChart, ContinuousLinearMap.IsInvertible.self_apply_inverse hL, smul_smul,
    mul_inv_cancel₀ hlam, one_smul, add_sub_cancel]

theorem inverseRescaledChart_rescalingMap {e : Frame} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} (hL : (frameLeftRightMulConj e z pq).IsInvertible)
    (hlam : lam ≠ 0) (y : RealFourSpace) : inverseRescaledChart e z lam pq (rescalingMap e z lam pq y) = y := by
  rw [rescalingMap_eq, inverseRescaledChart, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam, one_smul,
    ContinuousLinearMap.IsInvertible.inverse_apply_self hL]

theorem contDiff_inverseRescaledChart (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) :
    ContDiff ℝ ∞ (inverseRescaledChart e z lam pq) :=
  (frameLeftRightMulConj e z pq).inverse.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem contDiff_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) :
    ContDiff ℝ ∞ (rescalingMap e z lam pq) :=
  contDiff_const.add ((frameLeftRightMulConj e z pq).contDiff.const_smul _)

section
variable [hW : Fact FiberActionProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (lam : ℝ) (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s)
  (β : RealFourSpace → ℝ) (ψ : RealFourSpace → DeformationTargetFiber r s V)
include hW hP

theorem blownUpSection_eventuallyEq_zero_of_not_mem_tsupport {y : RealFourSpace} (hy : y ∉ tsupport β) : blownUpSection P lam pq g β ψ =ᶠ[𝓝 y] fun _ => 0 := by
  have := notMem_tsupport_iff_eventuallyEq.1 hy
  filter_upwards [this] with x hx
  simp [blownUpSection, hx]

theorem contDiff_blownUpSection {O : Set RealFourSpace} (hO : IsOpen O) (hQO : tsupport β ⊆ O) (hg : ContDiffOn ℝ ∞ g O)
    (hβ : ContDiff ℝ ∞ β) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (blownUpSection P lam pq g β ψ) := by
  obtain ⟨-, -, -, h4, -⟩ := hW.out r s V P (fun _ => 0) hP
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ O
  · have hk : ContDiffOn ℝ ∞ (fun x => star (liftedGauge pq g x)) O := by
      have : ContDiffOn ℝ ∞ (liftedGauge pq g) O := contDiffOn_const.prodMk (contDiffOn_const.prodMk hg)
      exact (contDiff_star.comp_contDiffOn this)
    have : ContDiffOn ℝ ∞ (blownUpSection P lam pq g β ψ) O := by
      unfold blownUpSection
      exact ((h4.comp_contDiffOn hk).clm_apply (hβ.smul hψ).contDiffOn).const_smul _
    exact this.contDiffAt (hO.mem_nhds hy)
  · have hy' : y ∉ tsupport β := fun h => hy (hQO h)
    exact contDiffAt_const.congr_of_eventuallyEq (blownUpSection_eventuallyEq_zero_of_not_mem_tsupport P hP lam pq g β ψ hy')

theorem contDiff_chartSection {e : Frame} {z : RealFourSpace} {O : Set RealFourSpace} (hO : IsOpen O) (hQO : tsupport β ⊆ O)
    (hg : ContDiffOn ℝ ∞ g O) (hβ : ContDiff ℝ ∞ β) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (chartSection P e z lam pq g β ψ) :=
  (contDiff_blownUpSection P hP lam pq g β ψ hO hQO hg hβ hψ).comp (contDiff_inverseRescaledChart e z lam pq)

theorem chartSection_rescalingMap {e : Frame} {z : RealFourSpace} (hL : (frameLeftRightMulConj e z pq).IsInvertible) (hlam : lam ≠ 0) (y : RealFourSpace) :
    chartSection P e z lam pq g β ψ (rescalingMap e z lam pq y) = blownUpSection P lam pq g β ψ y := by
  rw [chartSection, inverseRescaledChart_rescalingMap hL hlam]

theorem chartSection_eventuallyEq_zero_of_notMem_tsupport {e : Frame} {z : RealFourSpace} (hL : (frameLeftRightMulConj e z pq).IsInvertible) (hlam : lam ≠ 0) {y : RealFourSpace}
    (hy : y ∉ tsupport β) : (fun _ => (0 : DeformationTargetFiber r s V)) =ᶠ[𝓝 (rescalingMap e z lam pq y)] chartSection P e z lam pq g β ψ := by
  have ht : Tendsto (inverseRescaledChart e z lam pq) (𝓝 (rescalingMap e z lam pq y)) (𝓝 y) := by
    have := (contDiff_inverseRescaledChart e z lam pq).continuous.tendsto (rescalingMap e z lam pq y)
    rwa [inverseRescaledChart_rescalingMap hL hlam] at this
  exact ((blownUpSection_eventuallyEq_zero_of_not_mem_tsupport P hP lam pq g β ψ hy).comp_tendsto ht).symm

theorem chartSection_eq_zero_of_notMem_image {e : Frame} {z : RealFourSpace} (hL : (frameLeftRightMulConj e z pq).IsInvertible) (hlam : lam ≠ 0) {x : RealFourSpace}
    (hx : x ∉ rescalingMap e z lam pq '' tsupport β) : chartSection P e z lam pq g β ψ x = 0 := by
  have : inverseRescaledChart e z lam pq x ∉ tsupport β := fun h => hx ⟨_, h, rescalingMap_inverseRescaledChart hL hlam x⟩
  have h0 : β (inverseRescaledChart e z lam pq x) = 0 := image_eq_zero_of_notMem_tsupport this
  simp [chartSection, blownUpSection, h0]

theorem inner_fst_chartSection_rescalingMap {e : Frame} {z : RealFourSpace} {O : Set RealFourSpace} (hQO : tsupport β ⊆ O)
    (hk : ∀ y ∈ O, liftedGauge pq g y ∈ unitary (SpinGaugeMonoid r s)) (hL : (frameLeftRightMulConj e z pq).IsInvertible) (hlam : lam ≠ 0)
    (ψ' : RealFourSpace → DeformationTargetFiber r s V) (y : RealFourSpace) :
    ⟪(chartSection P e z lam pq g β ψ (rescalingMap e z lam pq y)).fst, (chartSection P e z lam pq g β ψ' (rescalingMap e z lam pq y)).fst⟫ =
      (lam⁻¹ ^ 2) ^ 2 * (β y ^ 2 * ⟪(ψ y).fst, (ψ' y).fst⟫) := by
  rw [chartSection_rescalingMap P hP lam pq g β ψ hL hlam, chartSection_rescalingMap P hP lam pq g β ψ' hL hlam]
  by_cases hy : y ∈ O
  · have hu := Unitary.star_mem (hk y hy)
    have := inner_targetFiberAction_fst P hP hu (β y • ψ y) (β y • ψ' y)
    simp only [blownUpSection]
    change ⟪lam⁻¹ ^ 2 • (P.targetFiberAction (star (liftedGauge pq g y)) (β y • ψ y)).fst,
      lam⁻¹ ^ 2 • (P.targetFiberAction (star (liftedGauge pq g y)) (β y • ψ' y)).fst⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, this]
    change lam⁻¹ ^ 2 * (lam⁻¹ ^ 2 * ⟪β y • (ψ y).fst, β y • (ψ' y).fst⟫) = _
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  · have h0 : β y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hQO h)
    simp [blownUpSection, h0]

theorem inner_snd_chartSection_rescalingMap {e : Frame} {z : RealFourSpace} {O : Set RealFourSpace} (hQO : tsupport β ⊆ O)
    (hk : ∀ y ∈ O, liftedGauge pq g y ∈ unitary (SpinGaugeMonoid r s)) (hL : (frameLeftRightMulConj e z pq).IsInvertible) (hlam : lam ≠ 0)
    (ψ' : RealFourSpace → DeformationTargetFiber r s V) (y : RealFourSpace) :
    ⟪(chartSection P e z lam pq g β ψ (rescalingMap e z lam pq y)).snd, (chartSection P e z lam pq g β ψ' (rescalingMap e z lam pq y)).snd⟫ =
      (lam⁻¹ ^ 2) ^ 2 * (β y ^ 2 * ⟪(ψ y).snd, (ψ' y).snd⟫) := by
  rw [chartSection_rescalingMap P hP lam pq g β ψ hL hlam, chartSection_rescalingMap P hP lam pq g β ψ' hL hlam]
  by_cases hy : y ∈ O
  · have hu := Unitary.star_mem (hk y hy)
    have := inner_targetFiberAction_snd P hP hu (β y • ψ y) (β y • ψ' y)
    simp only [blownUpSection]
    change ⟪lam⁻¹ ^ 2 • (P.targetFiberAction (star (liftedGauge pq g y)) (β y • ψ y)).snd,
      lam⁻¹ ^ 2 • (P.targetFiberAction (star (liftedGauge pq g y)) (β y • ψ' y)).snd⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, this]
    change lam⁻¹ ^ 2 * (lam⁻¹ ^ 2 * ⟪β y • (ψ y).snd, β y • (ψ' y).snd⟫) = _
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  · have h0 : β y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hQO h)
    simp [blownUpSection, h0]
end

end BubbleRescaling
end MonopoleEquations
