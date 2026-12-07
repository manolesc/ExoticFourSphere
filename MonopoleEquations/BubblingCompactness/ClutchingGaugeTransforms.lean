import MonopoleEquations.BubblingCompactness.ClutchingRelativeGauge
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingGaugeInterpolation
open PartitionAveragedGauge

variable {r s : ℕ} {ι : Type} {g0 : RealFourSpace → GaugeAmbientAlgebra r s} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {n : ι}

theorem gaugeTransformNearZero_eq_one_of_norm_lt_one [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hG : IsClutchingCloseOnAnnulus g0 g n) {y : RealFourSpace} (hy : ‖y‖ < 1) :
    gaugeTransformNearZero g0 g n y = 1 := by
  unfold gaugeTransformNearZero
  split_ifs with h
  · rfl
  rw [normalizedCutoffRelativeGauge_eq_of_norm_le_one hg0 hG.1 h hy.le, relativeGaugeMap]
  calc g0 y * (star (g0 y) * g n y) * star (g n y)
      = (g0 y * star (g0 y)) * (g n y * star (g n y)) := by simp only [mul_assoc]
    _ = 1 := by rw [Unitary.mul_star_self_of_mem (hg0.2 y h),
        Unitary.mul_star_self_of_mem (hG.1.2 y h), one_mul]

theorem isSmoothUnitaryOn_gaugeTransformNearZero [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hG : IsClutchingCloseOnAnnulus g0 g n) : IsSmoothUnitaryOn (gaugeTransformNearZero g0 g n) univ := by
  refine ⟨contDiffOn_of_locally_contDiffOn fun y _ => ?_, fun y _ => ?_⟩
  · by_cases hy : y = 0
    · refine ⟨ball 0 1, isOpen_ball, by simp [hy], ?_⟩
      exact (contDiffOn_const (c := (1 : GaugeAmbientAlgebra r s))).congr fun z hz =>
        gaugeTransformNearZero_eq_one_of_norm_lt_one hg0 hG (by simpa using hz.2)
    · refine ⟨{0}ᶜ, isOpen_compl_singleton, hy, ?_⟩
      have : ContDiffOn ℝ ∞ (fun z => g0 z * normalizedCutoffRelativeGauge g0 g n z * star (g n z)) {0}ᶜ :=
        (hg0.1.mul (contDiffOn_normalizedCutoffRelativeGauge hg0 hG)).mul ((starCLM r s).contDiff.comp_contDiffOn hG.1.1)
      exact (this.mono inter_subset_right).congr fun z hz => if_neg hz.2
  · unfold gaugeTransformNearZero
    split_ifs with hy
    · exact one_mem _
    · exact mul_mem (mul_mem (hg0.2 y hy) (normalizedCutoffRelativeGauge_mem_unitary hg0 hG hy)) (Unitary.star_mem (hG.1.2 y hy))

theorem gaugeTransformNearInfinity_eq_one_of_norm_lt_half [Fact FactorwiseNormalizeIsSmoothRetraction] (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) {w : RealFourSpace}
    (hw : ‖w‖ < 1 / 2) : gaugeTransformNearInfinity g0 g n w = 1 := by
  unfold gaugeTransformNearInfinity
  split_ifs with h
  · rfl
  apply normalizedCutoffRelativeGauge_eq_one_of_two_le_norm
  rw [norm_quaternionNegInv]
  have hp : 0 < ‖w‖ := norm_pos_iff.2 h
  calc (2 : ℝ) = (1 / 2)⁻¹ := by norm_num
    _ ≤ ‖w‖⁻¹ := inv_anti₀ hp hw.le

theorem isSmoothUnitaryOn_gaugeTransformNearInfinity [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hG : IsClutchingCloseOnAnnulus g0 g n) : IsSmoothUnitaryOn (gaugeTransformNearInfinity g0 g n) univ := by
  refine ⟨contDiffOn_of_locally_contDiffOn fun y _ => ?_, fun y _ => ?_⟩
  · by_cases hy : y = 0
    · refine ⟨ball 0 (1 / 2), isOpen_ball, by simp [hy], ?_⟩
      exact (contDiffOn_const (c := (1 : GaugeAmbientAlgebra r s))).congr fun z hz =>
        gaugeTransformNearInfinity_eq_one_of_norm_lt_half g0 g n (by simpa using hz.2)
    · refine ⟨{0}ᶜ, isOpen_compl_singleton, hy, ?_⟩
      have : ContDiffOn ℝ ∞ (fun z => normalizedCutoffRelativeGauge g0 g n (quaternionNegInv z)) {0}ᶜ :=
        (contDiffOn_normalizedCutoffRelativeGauge hg0 hG).comp contDiffOn_quaternionNegInv (fun _ hz => quaternionNegInv_ne_zero hz)
      exact (this.mono inter_subset_right).congr fun z hz => if_neg hz.2
  · unfold gaugeTransformNearInfinity
    split_ifs with hy
    · exact one_mem _
    · exact normalizedCutoffRelativeGauge_mem_unitary hg0 hG (quaternionNegInv_ne_zero hy)

theorem gaugeTransformNearZero_mul_eq_mul_gaugeTransformNearInfinity [Fact FactorwiseNormalizeIsSmoothRetraction] (hG : IsClutchingCloseOnAnnulus g0 g n) {y : RealFourSpace} (hy : y ≠ 0) :
    gaugeTransformNearZero g0 g n y * g n y = g0 y * gaugeTransformNearInfinity g0 g n (quaternionNegInv y) := by
  rw [gaugeTransformNearZero, if_neg hy, gaugeTransformNearInfinity, if_neg (quaternionNegInv_ne_zero hy), quaternionNegInv_quaternionNegInv, mul_assoc (g0 y * normalizedCutoffRelativeGauge g0 g n y),
    Unitary.star_mul_self_of_mem (hG.1.2 y hy), mul_one]

theorem gaugeTransformNearZero_mul_mul_star_eq [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hG : IsClutchingCloseOnAnnulus g0 g n) {y : RealFourSpace} (hy : y ≠ 0) :
    gaugeTransformNearZero g0 g n y * g n y * star (gaugeTransformNearInfinity g0 g n (quaternionNegInv y)) = g0 y := by
  rw [gaugeTransformNearZero_mul_eq_mul_gaugeTransformNearInfinity hG hy, gaugeTransformNearInfinity, if_neg (quaternionNegInv_ne_zero hy), quaternionNegInv_quaternionNegInv, mul_assoc,
    Unitary.mul_star_self_of_mem (normalizedCutoffRelativeGauge_mem_unitary hg0 hG hy), mul_one]

section
variable {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact FactorwiseNormalizeIsSmoothRetraction]

theorem tendstoSmoothLocally_relativeGaugeMap_one (hg0 : IsClutchingMap g0) (hg : TendstoSmoothLocally (l : Filter ι) {0}ᶜ g g0) :
    TendstoSmoothLocally (l : Filter ι) {0}ᶜ (relativeGaugeMap g0 g) (fun _ => 1) := by
  have h := (tendstoSmoothLocally_const isOpen_compl_singleton ((starCLM r s).contDiff.comp_contDiffOn hg0.1)).bilinear
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hg
  have h' : TendstoSmoothLocally (l : Filter ι) {0}ᶜ (relativeGaugeMap g0 g) (fun y => star (g0 y) * g0 y) :=
    h.congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
  exact tendstoSmoothLocally_congr_limit h' fun y hy => (Unitary.star_mul_self_of_mem (hg0.2 y hy)).symm

theorem tendstoSmoothLocally_cutoffRelativeGaugeMap_one (hg0 : IsClutchingMap g0) (hg : TendstoSmoothLocally (l : Filter ι) {0}ᶜ g g0) :
    TendstoSmoothLocally (l : Filter ι) {0}ᶜ (cutoffRelativeGaugeMap g0 g) (fun _ => 1) := by
  have hb : TendstoSmoothLocally (l : Filter ι) ({0}ᶜ : Set RealFourSpace) (fun _ y => unitBallBump y) (fun y => unitBallBump y) :=
    tendstoSmoothLocally_const isOpen_compl_singleton unitBallBump.contDiff.contDiffOn
  have h := (TendstoSmoothLocally.const isOpen_compl_singleton (1 : GaugeAmbientAlgebra r s)).add
    (hb.smul ((tendstoSmoothLocally_relativeGaugeMap_one hg0 hg).sub (TendstoSmoothLocally.const isOpen_compl_singleton (1 : GaugeAmbientAlgebra r s))))
  have h' : TendstoSmoothLocally (l : Filter ι) {0}ᶜ (cutoffRelativeGaugeMap g0 g) (fun y => 1 + unitBallBump y • ((1 : GaugeAmbientAlgebra r s) - 1)) :=
    h.congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
  exact tendstoSmoothLocally_congr_limit h' fun y _ => by simp

theorem tendstoSmoothLocally_normalizedCutoffRelativeGauge_one (hg0 : IsClutchingMap g0) (hg : TendstoSmoothLocally (l : Filter ι) {0}ᶜ g g0) :
    TendstoSmoothLocally (l : Filter ι) {0}ᶜ (normalizedCutoffRelativeGauge g0 g) (fun _ => 1) := by
  have hN := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have h := TendstoSmoothLocally.comp_contDiffOn (hN.2.2.1 1) hN.2.2.2.1 (tendstoSmoothLocally_cutoffRelativeGaugeMap_one hg0 hg)
    (fun _ _ => (⟨1, one_mem _, by simp⟩ : (1 : GaugeAmbientAlgebra r s) ∈ GaugeAmbientAlgebra.unitaryThickening r s 1))
  have h' : TendstoSmoothLocally (l : Filter ι) {0}ᶜ (normalizedCutoffRelativeGauge g0 g) (fun _ => GaugeAmbientAlgebra.factorwiseNormalize (1 : GaugeAmbientAlgebra r s)) :=
    h.congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
  exact tendstoSmoothLocally_congr_limit h' fun _ _ => (factorwiseNormalize_of_mem_unitary (one_mem _)).symm

theorem tendstoSmoothLocally_gaugeTransformNearZero_one (hg0 : IsClutchingMap g0) (hg : TendstoSmoothLocally (l : Filter ι) {0}ᶜ g g0)
    (hev : ∀ᶠ n in (l : Filter ι), IsClutchingCloseOnAnnulus g0 g n) :
    TendstoSmoothLocally (l : Filter ι) univ (gaugeTransformNearZero g0 g) (fun _ => 1) := by
  refine tendstoSmoothLocally_of_local isOpen_univ fun x _ => ?_
  by_cases hx : x = 0
  · exact ⟨ball 0 1, isOpen_ball, by simp [hx], fun _ _ => 1, TendstoSmoothLocally.const isOpen_ball 1,
      hev.mono fun n hn y hy => gaugeTransformNearZero_eq_one_of_norm_lt_one hg0 hn (by simpa using hy)⟩
  · refine ⟨{0}ᶜ, isOpen_compl_singleton, hx, fun n y => g0 y * normalizedCutoffRelativeGauge g0 g n y * star (g n y), ?_,
      Eventually.of_forall fun n y hy => if_neg hy⟩
    have h := ((tendstoSmoothLocally_const isOpen_compl_singleton hg0.1).bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s))
      (tendstoSmoothLocally_normalizedCutoffRelativeGauge_one hg0 hg)).bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) (hg.continuousLinearMap (starCLM r s))
    have h' : TendstoSmoothLocally (l : Filter ι) {0}ᶜ (fun n y => g0 y * normalizedCutoffRelativeGauge g0 g n y * star (g n y))
        (fun y => g0 y * 1 * star (g0 y)) := h.congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
    exact tendstoSmoothLocally_congr_limit h' fun y hy => by simp [Unitary.mul_star_self_of_mem (hg0.2 y hy)]

theorem tendstoSmoothLocally_gaugeTransformNearInfinity_one (hg0 : IsClutchingMap g0) (hg : TendstoSmoothLocally (l : Filter ι) {0}ᶜ g g0) :
    TendstoSmoothLocally (l : Filter ι) univ (gaugeTransformNearInfinity g0 g) (fun _ => 1) := by
  refine tendstoSmoothLocally_of_local isOpen_univ fun x _ => ?_
  by_cases hx : x = 0
  · exact ⟨ball 0 (1 / 2), isOpen_ball, by simp [hx], fun _ _ => 1, TendstoSmoothLocally.const isOpen_ball 1,
      Eventually.of_forall fun n y hy => gaugeTransformNearInfinity_eq_one_of_norm_lt_half g0 g n (by simpa using hy)⟩
  · refine ⟨{0}ᶜ, isOpen_compl_singleton, hx, fun n w => normalizedCutoffRelativeGauge g0 g n (quaternionNegInv w), ?_,
      Eventually.of_forall fun n y hy => if_neg hy⟩
    exact tendstoSmoothLocally_comp isOpen_compl_singleton contDiffOn_quaternionNegInv (fun _ hw => quaternionNegInv_ne_zero hw) (tendstoSmoothLocally_normalizedCutoffRelativeGauge_one hg0 hg)
end

end ClutchingGaugeInterpolation
end MonopoleEquations
