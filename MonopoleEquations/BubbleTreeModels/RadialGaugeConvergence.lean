import MonopoleEquations.BubbleTreeModels.SmoothLocalConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledLocalModelConvergence

variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

structure AdmissibleDomain (Λ : ChartPotentialData r s V k) (U : Set RealFourSpace) : Prop where
  isOpen : IsOpen U
  convex : Convex ℝ U
  contDiffOn_potential : ContDiffOn ℝ ∞ Λ.potential U
  continuous_outerCutoff : Continuous Λ.outerCutoff
  tsupport_outerCutoff_subset : tsupport Λ.outerCutoff ⊆ U
  abs_outerCutoff_le_one : ∀ x, |Λ.outerCutoff x| ≤ 1

structure LocalModelConvergence (l : Filter ι) (Λ : ι → ChartPotentialData r s V k) (Λ₀ : ChartPotentialData r s V k) (U U' F : Set RealFourSpace) (R : ι → RealFourSpace → RealFourSpace)
    (G : ι → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  finite_exceptional : F.Finite
  eventually_admissibleDomain : ∀ᶠ n in l, AdmissibleDomain (Λ n) U
  admissibleDomain_limit : AdmissibleDomain Λ₀ U'
  unitNear_gauge : EventuallyUnitaryLocally l G (U' \ F)
  tendsto_parallelTransport : ∀ (x y : ι → RealFourSpace) (x₀ y₀ : RealFourSpace), segment ℝ x₀ y₀ ⊆ U' \ F → Tendsto x l (𝓝 x₀) → Tendsto y l (𝓝 y₀) →
    Tendsto (fun n => G n (y n) * segmentParallelTransport (Λ n).potential (R n (x n)) (R n (y n)) * star (G n (x n))) l
      (𝓝 (segmentParallelTransport Λ₀.potential x₀ y₀))
  tendsto_outerCutoff : ∀ (x : ι → RealFourSpace) (x₀ : RealFourSpace), Tendsto x l (𝓝 x₀) → Tendsto (fun n => (Λ n).outerCutoff (R n (x n))) l (𝓝 (Λ₀.outerCutoff x₀))

structure BasePointConvergence (l : Filter ι) (U U' F : Set RealFourSpace) (R : ι → RealFourSpace → RealFourSpace) (G : ι → RealFourSpace → GaugeAmbientAlgebra r s) (y : ι → RealFourSpace)
    (g : ι → GaugeGroup r s) (Y : ι → RealFourSpace) (Y₀ : RealFourSpace) (g₀ : GaugeGroup r s) : Prop where
  eventually_eq_and_mem : ∀ᶠ n in l, y n = R n (Y n) ∧ y n ∈ U
  tendsto_basePoint : Tendsto Y l (𝓝 Y₀)
  mem_diff_exceptional : Y₀ ∈ U' \ F
  tendsto_gauge_mul_frame : Tendsto (fun n => G n (Y n) * (g n).1) l (𝓝 g₀.1)

namespace AdmissibleDomain
variable {Λ : ChartPotentialData r s V k} {U : Set RealFourSpace} (h : AdmissibleDomain Λ U) [Fact SegmentTransportProperties]
include h
theorem segmentParallelTransport_mem_unitary {x y : RealFourSpace} (hx : x ∈ U) (hy : y ∈ U) : segmentParallelTransport Λ.potential x y ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : SegmentTransportProperties) r s U Λ.potential h.isOpen h.convex h.contDiffOn_potential).1 x hx y hy).1
theorem continuousOn_segmentParallelTransport : ContinuousOn (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport Λ.potential w.1 w.2) (U ×ˢ U) :=
  ((Fact.out : SegmentTransportProperties) r s U Λ.potential h.isOpen h.convex h.contDiffOn_potential).2.1.continuousOn
theorem radialGauge_mem_unitary {y u : RealFourSpace} (g : GaugeGroup r s) (hy : y ∈ U) (hu : u ∈ U) : Λ.radialGauge y g u ∈ unitary (GaugeAmbientAlgebra r s) :=
  mul_mem (h.segmentParallelTransport_mem_unitary hy hu) g.2
theorem continuousOn_radialGauge {y : RealFourSpace} (g : GaugeGroup r s) (hy : y ∈ U) : ContinuousOn (Λ.radialGauge y g) U :=
  (h.continuousOn_segmentParallelTransport.comp (f := fun u => (y, u)) (by fun_prop) fun _ hu => ⟨hy, hu⟩).mul continuousOn_const
omit [Fact SegmentTransportProperties] in
theorem mem_of_outerCutoff_ne_zero {u : RealFourSpace} (hu : Λ.outerCutoff u ≠ 0) : u ∈ U := h.tsupport_outerCutoff_subset (subset_tsupport _ hu)

def _root_.MonopoleEquations.RescaledLocalModelConvergence.radialTransportIntegrand (Λ : ChartPotentialData r s V k) (y : RealFourSpace) (g : GaugeGroup r s) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (w : RealFourSpace × RealFourSpace) : ℝ :=
  Λ.outerCutoff w.1 * Λ.outerCutoff w.2 * ℓ (star (Λ.radialGauge y g w.2) * segmentParallelTransport Λ.potential w.1 w.2 * Λ.radialGauge y g w.1)

theorem continuous_radialTransportIntegrand {y : RealFourSpace} (g : GaugeGroup r s) (hy : y ∈ U) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) : Continuous (radialTransportIntegrand Λ y g ℓ) := by
  have hr := h.continuous_outerCutoff
  refine ContinuousOn.continuous_of_tsupport_subset (s := U ×ˢ U) ?_ (h.isOpen.prod h.isOpen) ?_
  · refine ContinuousOn.mul (by fun_prop) (ℓ.continuous.comp_continuousOn ?_)
    exact ((((h.continuousOn_radialGauge g hy).comp continuousOn_snd fun _ hw => hw.2).star).mul h.continuousOn_segmentParallelTransport).mul
      ((h.continuousOn_radialGauge g hy).comp continuousOn_fst fun _ hw => hw.1)
  · refine (closure_minimal (t := tsupport Λ.outerCutoff ×ˢ tsupport Λ.outerCutoff) (fun w hw => ?_)
      ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans (prod_mono h.tsupport_outerCutoff_subset h.tsupport_outerCutoff_subset)
    have := left_ne_zero_of_mul hw
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul this), subset_tsupport _ (right_ne_zero_of_mul this)⟩

theorem abs_radialTransportIntegrand_le {y : RealFourSpace} (g : GaugeGroup r s) (hy : y ∈ U) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (w : RealFourSpace × RealFourSpace) :
    |radialTransportIntegrand Λ y g ℓ w| ≤ |Λ.outerCutoff w.1 * Λ.outerCutoff w.2| * ‖ℓ‖ := by
  by_cases h0 : Λ.outerCutoff w.1 * Λ.outerCutoff w.2 = 0
  · simp [radialTransportIntegrand, h0]
  have h1 := h.mem_of_outerCutoff_ne_zero (left_ne_zero_of_mul h0)
  have h2 := h.mem_of_outerCutoff_ne_zero (right_ne_zero_of_mul h0)
  rw [radialTransportIntegrand, abs_mul]
  refine mul_le_mul_of_nonneg_left ((ℓ.le_opNorm _).trans ?_) (abs_nonneg _)
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_unitary (mul_mem (mul_mem
    (Unitary.star_mem (h.radialGauge_mem_unitary g hy h2)) (h.segmentParallelTransport_mem_unitary h1 h2)) (h.radialGauge_mem_unitary g hy h1)))

theorem abs_radialTransportIntegrand_le_norm {y : RealFourSpace} (g : GaugeGroup r s) (hy : y ∈ U) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (w : RealFourSpace × RealFourSpace) :
    |radialTransportIntegrand Λ y g ℓ w| ≤ ‖ℓ‖ := by
  refine (h.abs_radialTransportIntegrand_le g hy ℓ w).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [abs_mul]
  exact mul_le_one₀ (h.abs_outerCutoff_le_one _) (abs_nonneg _) (h.abs_outerCutoff_le_one _)
end AdmissibleDomain

theorem eventually_mem_unitary_of_tendsto {l : Filter ι} {G : ι → RealFourSpace → GaugeAmbientAlgebra r s} {O : Set RealFourSpace} (h : EventuallyUnitaryLocally l G O) {x : ι → RealFourSpace} {x₀ : RealFourSpace}
    (h₀ : x₀ ∈ O) (hx : Tendsto x l (𝓝 x₀)) : ∀ᶠ n in l, G n (x n) ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨ρ, hρ, H⟩ := h x₀ h₀
  filter_upwards [H, hx (ball_mem_nhds x₀ hρ)] with n hn hb
  exact hn.mem_unitary _ hb

section
variable {l : Filter ι} {Λ : ι → ChartPotentialData r s V k} {Λ₀ : ChartPotentialData r s V k} {U U' F : Set RealFourSpace} {R : ι → RealFourSpace → RealFourSpace}
  {G : ι → RealFourSpace → GaugeAmbientAlgebra r s} {y : ι → RealFourSpace} {g : ι → GaugeGroup r s} {Y : ι → RealFourSpace} {Y₀ : RealFourSpace} {g₀ : GaugeGroup r s}

theorem tendsto_radialGauge (h : LocalModelConvergence l Λ Λ₀ U U' F R G) (b : BasePointConvergence l U U' F R G y g Y Y₀ g₀) {u : ι → RealFourSpace} {u₀ : RealFourSpace}
    (hs : segment ℝ Y₀ u₀ ⊆ U' \ F) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun n => G n (u n) * (Λ n).radialGauge (y n) (g n) (R n (u n))) l (𝓝 (Λ₀.radialGauge Y₀ g₀ u₀)) := by
  refine ((h.tendsto_parallelTransport Y u Y₀ u₀ hs b.tendsto_basePoint hu).mul b.tendsto_gauge_mul_frame).congr' ?_
  filter_upwards [b.eventually_eq_and_mem, eventually_mem_unitary_of_tendsto h.unitNear_gauge b.mem_diff_exceptional b.tendsto_basePoint] with n h1 h2
  simp only [ChartPotentialData.radialGauge, h1.1, mul_assoc]
  rw [← mul_assoc (star _), h2.1, one_mul]

theorem segment_subset_diff_of_disjoint {U' F : Set RealFourSpace} (hc : Convex ℝ U') {x y : RealFourSpace} (hx : x ∈ U') (hy : y ∈ U')
    (hd : Disjoint (segment ℝ x y) F) : segment ℝ x y ⊆ U' \ F := fun _ hw =>
  ⟨hc.segment_subset hx hy hw, disjoint_left.1 hd hw⟩

theorem tendsto_radialTransportIntegrand [Fact SegmentTransportProperties] (h : LocalModelConvergence l Λ Λ₀ U U' F R G) (b : BasePointConvergence l U U' F R G y g Y Y₀ g₀)
    (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) {u v : ι → RealFourSpace} {u₀ v₀ : RealFourSpace} (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    (d1 : Disjoint (segment ℝ Y₀ u₀) F) (d2 : Disjoint (segment ℝ Y₀ v₀) F)
    (d3 : Disjoint (segment ℝ u₀ v₀) F) :
    Tendsto (fun n => radialTransportIntegrand (Λ n) (y n) (g n) ℓ (R n (u n), R n (v n))) l (𝓝 (radialTransportIntegrand Λ₀ Y₀ g₀ ℓ (u₀, v₀))) := by
  have hr := (h.tendsto_outerCutoff u u₀ hu).mul (h.tendsto_outerCutoff v v₀ hv)
  by_cases h0 : Λ₀.outerCutoff u₀ * Λ₀.outerCutoff v₀ = 0
  · have : radialTransportIntegrand Λ₀ Y₀ g₀ ℓ (u₀, v₀) = 0 := by simp [radialTransportIntegrand, h0]
    rw [this]
    have h2 := hr.abs.mul_const ‖ℓ‖
    rw [h0, abs_zero, zero_mul] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h.eventually_admissibleDomain, b.eventually_eq_and_mem] with n d e
    exact d.abs_radialTransportIntegrand_le _ e.2 ℓ _
  have h1 := h.admissibleDomain_limit.mem_of_outerCutoff_ne_zero (left_ne_zero_of_mul h0)
  have h2 := h.admissibleDomain_limit.mem_of_outerCutoff_ne_zero (right_ne_zero_of_mul h0)
  have s1 := segment_subset_diff_of_disjoint h.admissibleDomain_limit.convex b.mem_diff_exceptional.1 h1 d1
  have s2 := segment_subset_diff_of_disjoint h.admissibleDomain_limit.convex b.mem_diff_exceptional.1 h2 d2
  have s3 := segment_subset_diff_of_disjoint h.admissibleDomain_limit.convex h1 h2 d3
  refine hr.mul ((ℓ.continuous.tendsto _).comp ?_)
  refine ((((tendsto_radialGauge h b s2 hv).star).mul (h.tendsto_parallelTransport u v u₀ v₀ s3 hu hv)).mul (tendsto_radialGauge h b s1 hu)).congr' ?_
  filter_upwards [eventually_mem_unitary_of_tendsto h.unitNear_gauge (s3 (left_mem_segment _ _ _)) hu,
    eventually_mem_unitary_of_tendsto h.unitNear_gauge (s3 (right_mem_segment _ _ _)) hv] with n e1 e2
  simp only [star_mul, mul_assoc]
  rw [← mul_assoc (star (G n (v n))), e2.1, one_mul, ← mul_assoc (star (G n (u n))), e1.1, one_mul]
end

theorem tendsto_holonomyPairing [Fact SegmentTransportProperties] [Fact SegmentParallelTransportProperties] [Fact TendstoIntegralOfContinuousConvergence] {l : Ultrafilter ι} {Λ : ι → ChartPotentialData r s V k}
    {Λ₀ : ChartPotentialData r s V k} {U U' F : Set RealFourSpace} {R : ι → RealFourSpace → RealFourSpace}
    {G : ι → RealFourSpace → GaugeAmbientAlgebra r s} {y : ι → RealFourSpace} {g : ι → GaugeGroup r s} {Y : ι → RealFourSpace} {Y₀ : RealFourSpace} {g₀ : GaugeGroup r s}
    (h : LocalModelConvergence l Λ Λ₀ U U' F R G) (b : BasePointConvergence l U U' F R G y g Y Y₀ g₀) {κ : ι → RealFourSpace → RealFourSpace} {κ₀ κi : RealFourSpace → RealFourSpace}
    (hκ : ∀ n, Continuous (κ n)) (hκ₀ : Continuous κ₀) (hi : Differentiable ℝ κi) (hi' : ∀ x, κi (κ₀ x) = x)
    (hl : ∀ (z : ι → RealFourSpace) z₀, Tendsto z l (𝓝 z₀) → ∃ u : ι → RealFourSpace, Tendsto u l (𝓝 (κ₀ z₀)) ∧
      ∀ᶠ n in (l : Filter ι), κ n (z n) = R n (u n))
    {φ : RealFourSpace × RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) :
    Tendsto (fun n => (Λ n).holonomyPairing (y n) (g n) (κ n) φ ℓ) l (𝓝 (Λ₀.holonomyPairing Y₀ g₀ κ₀ φ ℓ)) := by
  obtain ⟨p1, p2, p3⟩ := ((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.2 F h.finite_exceptional
  obtain ⟨p4, p5⟩ := p1 Y₀ b.mem_diff_exceptional.2
  set G1 := {u | Disjoint (segment ℝ Y₀ u) F}
  set G2 := {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F}
  have hN : volume ((G1 ×ˢ G1 ∩ G2)ᶜ) = 0 := by
    refine measure_mono_null (t := (G1ᶜ ×ˢ univ ∪ univ ×ˢ G1ᶜ) ∪ G2ᶜ) (fun w hw => ?_) ?_
    · simp only [mem_compl_iff, mem_inter_iff, mem_prod, mem_union, mem_univ] at hw ⊢
      tauto
    · refine measure_union_null (measure_union_null ?_ ?_) p3 <;>
        rw [Measure.volume_eq_prod, Measure.prod_prod, p5] <;> simp
  refine tendsto_integral_mul_of_continuousConvergence volume l (f := fun n w => radialTransportIntegrand (Λ n) (y n) (g n) ℓ (κ n w.1, κ n w.2))
    (f₀ := fun w => radialTransportIntegrand Λ₀ Y₀ g₀ ℓ (κ₀ w.1, κ₀ w.2)) (C := ‖ℓ‖) hφ.1.continuous hφ.2
    (G := Prod.map κ₀ κ₀ ⁻¹' (G1 ×ˢ G1 ∩ G2)) (((p4.prod p4).inter p2).preimage (hκ₀.prodMap hκ₀)) ?_ ?_ ?_ ?_
  · haveI : (volume : Measure (RealFourSpace × RealFourSpace)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    exact measure_inter_preimage_eq_zero_of_leftInverse volume (f := Prod.map κ₀ κ₀) (g := Prod.map κi κi) (T := univ)
      (Differentiable.differentiableOn ((hi.comp differentiable_fst).prodMk (hi.comp differentiable_snd)))
      (fun x _ => ⟨mem_univ _, Prod.ext (hi' _) (hi' _)⟩) hN
  · exact ((h.admissibleDomain_limit.continuous_radialTransportIntegrand g₀ b.mem_diff_exceptional.1 ℓ).comp (hκ₀.prodMap hκ₀)).continuousOn
  · filter_upwards [h.eventually_admissibleDomain, b.eventually_eq_and_mem] with n d e
    exact ⟨((d.continuous_radialTransportIntegrand _ e.2 ℓ).comp ((hκ n).prodMap (hκ n))).continuousOn, fun _ _ => d.abs_radialTransportIntegrand_le_norm _ e.2 ℓ _⟩
  · intro w w₀ _ hw _ ht
    obtain ⟨u, hu, eu⟩ := hl _ _ ((continuous_fst.tendsto _).comp ht)
    obtain ⟨v, hv, ev⟩ := hl _ _ ((continuous_snd.tendsto _).comp ht)
    refine (tendsto_radialTransportIntegrand h b ℓ hu hv hw.1.1 hw.1.2 hw.2).congr' ?_
    filter_upwards [eu, ev] with n e1 e2
    rw [← e1, ← e2]; rfl

end RescaledLocalModelConvergence
end MonopoleEquations
