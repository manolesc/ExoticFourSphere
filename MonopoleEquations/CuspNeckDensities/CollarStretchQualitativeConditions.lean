import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.CollarStretchConditions
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma isSmoothDiffeomorphFamily_mono {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {W W' : Set E} {f g : E → A → A} (h : IsSmoothDiffeomorphFamily W f g) (hW : W' ⊆ W) : IsSmoothDiffeomorphFamily W' f g :=
  ⟨h.contDiffOn_map.mono (prod_mono hW subset_rfl), h.contDiffOn_inv.mono (prod_mono hW subset_rfl),
    fun p hp => h.left_inv p (hW hp), fun p hp => h.right_inv p (hW hp)⟩

lemma isSmoothDiffeoFamily_mono {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {W W' : Set E} {f : E → A → A} (h : IsSmoothDiffeoFamily W f) (hW : W' ⊆ W) : IsSmoothDiffeoFamily W' f :=
  let ⟨g, hg⟩ := h; ⟨g, isSmoothDiffeomorphFamily_mono hg hW⟩

lemma arctanSinh_twelve_div_pi_lt_half : 0 < 1 / 2 - TubeModelGeometry.arctanSinh 12 / π := by
  have h := Real.arctan_lt_pi_div_two (Real.sinh 12)
  have hπ := Real.pi_pos
  have : TubeModelGeometry.arctanSinh 12 / π < 1 / 2 := by
    rw [div_lt_iff₀ hπ]; unfold TubeModelGeometry.arctanSinh; linarith
  linarith

lemma mul_div_pi_le_half_sub_of_div_le {g X m k B : ℝ} (hk : k = 1 / 2 - g / π) (hk0 : 0 < k) (hB : m / k ≤ B) (hX : B ≤ X) :
    g * X / π ≤ X / 2 - m := by
  have hπ := Real.pi_pos
  have e : g * X / π = X / 2 - k * X := by rw [hk]; field_simp; ring
  have h1 : m ≤ k * B := by rwa [div_le_iff₀ hk0, mul_comm] at hB
  have h2 : k * B ≤ k * X := mul_le_mul_of_nonneg_left hX hk0.le
  rw [e]; linarith

theorem eventuallyQualitativeConditions_of_collarStretch_of_puncture (hX : CollarStretchFamilyProperties) (hP : PunctureEstimatesHold) : EventuallyQualitativeConditions := by
  unfold EventuallyQualitativeConditions EventuallyInChoiceOrder
  rw [eventually_constantChoiceFilter_iff]
  refine Eventually.of_forall fun k => ?_
  filter_upwards [eventually_ge_atTop (20 : ℝ)] with s1 hs1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
  refine Eventually.of_forall fun r => Eventually.of_forall fun S2 => Eventually.of_forall fun r1 => ?_
  filter_upwards [eventually_ge_atTop (s1 + 2)] with s3 hs3
  intro tw G Gi ρ ψ sm hG hρ hψ hsm
  rw [eventually_sequentialChoiceFilter_iff]
  filter_upwards [eventually_ge_atTop (max (100 * (s3 + A)) 11)] with l0 hl0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ss hss
  refine Eventually.of_forall fun Mc => ?_
  have hl1 := le_of_max_le_left hl0
  have hl2 := le_of_max_le_right hl0
  have hl10 : (10 : ℝ) < l0 := by linarith
  have hpun := (hP l0 hl10).puncturePos_bounds
  have hpun0 : 0 < puncturePos l0 := lt_of_lt_of_le (by positivity) hpun.1
  have hpun1 : puncturePos l0 ≤ 1 := hpun.2.trans (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨B1, -, hdif, -, -, hder⟩ := hX (puncturePos l0) (l0 / 2) ss hpun0 hpun1 (by linarith) (by linarith)
  have hk := arctanSinh_twelve_div_pi_lt_half
  filter_upwards [eventually_ge_atTop (max (max (10 * (l0 + 10)) (B1 + 1))
    (max ((l0 / 4 + 2 * ss + (l0 + 10) + 2) / (1 / 2 - TubeModelGeometry.arctanSinh 12 / π)) (200 * π)))] with B0 hB0
  have hb1 := le_of_max_le_left (le_of_max_le_left hB0)
  have hb2 := le_of_max_le_right (le_of_max_le_left hB0)
  have hb3 := le_of_max_le_left (le_of_max_le_right hB0)
  have hb4 := le_of_max_le_right (le_of_max_le_right hB0)
  have hsub : {p : ℝ × ℝ | B0 - 1 < p.2} ⊆ {p : ℝ × ℝ | B1 < p.2} := by
    intro p hp; exact show B1 < p.2 from by have : B0 - 1 < p.2 := hp; linarith
  have hxi2 : ∀ b B, 0 ≤ b → b ≤ 1 → B0 - 1 < B → ∀ u, 0 < deriv (periodicCollarStretch (puncturePos l0) (l0 / 2) ss b B) u := by
    intro b B h0 h1 hB u; exact (hder b B h0 h1 (by linarith) u).1
  refine ⟨hG, hρ, hψ, hsm, hs1, hA, hs3, hl1, hss, hb1, ⟨isSmoothDiffeoFamily_mono hdif hsub, hxi2⟩, ?_⟩
  intro B hB
  simp only [LengthIndependentData.collarLength, LengthIndependentData.collarMargin, LengthIndependentData.halfBaseModulus, LengthIndependentData.bumpRadius]
  have hπ := Real.pi_pos
  refine ⟨mul_div_pi_le_half_sub_of_div_le rfl hk (hb3.trans hB) (by linarith), by linarith⟩

end MonopoleEquations.CollarStretchConditions

namespace MonopoleEquations.SurfaceDegenerationHypotheses
theorem eventuallyQualitativeConditions [Fact CollarStretchFamilyProperties] [Fact PunctureEstimatesHold] : EventuallyQualitativeConditions :=
  MonopoleEquations.CollarStretchConditions.eventuallyQualitativeConditions_of_collarStretch_of_puncture (Fact.out : CollarStretchFamilyProperties) (Fact.out : PunctureEstimatesHold)
instance instFactEventuallyQualitativeConditions [Fact CollarStretchFamilyProperties] [Fact PunctureEstimatesHold] : Fact EventuallyQualitativeConditions := ⟨eventuallyQualitativeConditions⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
