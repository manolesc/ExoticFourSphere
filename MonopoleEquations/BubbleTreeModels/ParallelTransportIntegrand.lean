import MonopoleEquations.BubbleTreeModels.VertexChartPoint
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl

variable {r s : ℕ}

def parallelTransportIntegrand (A : GaugePotential r s) (rt : RealFourSpace → ℝ) (y : RealFourSpace) (g : GaugeGroup r s) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (w : RealFourSpace × RealFourSpace) : ℝ :=
  rt w.1 * rt w.2 * ℓ (star (segmentParallelTransport A y w.2 * g.1) * segmentParallelTransport A w.1 w.2 * (segmentParallelTransport A y w.1 * g.1))

theorem continuous_parallelTransportIntegrand [Fact SegmentTransportProperties] {U : Set RealFourSpace} (hUo : IsOpen U) (hUc : Convex ℝ U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {rt : RealFourSpace → ℝ} (hrt : Continuous rt) (hrs : tsupport rt ⊆ U) {y : RealFourSpace} (hy : y ∈ U)
    (g : GaugeGroup r s) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) : Continuous (parallelTransportIntegrand A rt y g ℓ) := by
  have hp := ((Fact.out : SegmentTransportProperties) r s U A hUo hUc hA).2.1.continuousOn
  have hsg : ContinuousOn (fun u => segmentParallelTransport A y u * g.1) U :=
    (hp.comp (f := fun u => (y, u)) (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨hy, hu⟩).mul continuousOn_const
  refine ContinuousOn.continuous_of_tsupport_subset (s := U ×ˢ U) ?_ (hUo.prod hUo) ?_
  · refine ContinuousOn.mul ((hrt.comp continuous_fst).mul (hrt.comp continuous_snd)).continuousOn
      (ℓ.continuous.comp_continuousOn ?_)
    exact (((hsg.comp continuousOn_snd fun _ hw => hw.2).star).mul hp).mul
      (hsg.comp continuousOn_fst fun _ hw => hw.1)
  · refine (closure_minimal (t := tsupport rt ×ˢ tsupport rt) (fun w hw => ?_)
      ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans (prod_mono hrs hrs)
    have := left_ne_zero_of_mul hw
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul this), subset_tsupport _ (right_ne_zero_of_mul this)⟩

theorem add_smul_sub_mem_of_convex {Q : Set RealFourSpace} (hQ : Convex ℝ Q) {p q : RealFourSpace} (hp : p ∈ Q) (hq : q ∈ Q) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) : p + σ • (q - p) ∈ Q := hQ.add_smul_sub_mem hp hq hσ

theorem norm_lineMap_sub_lineMap_le (p q p' q' : RealFourSpace) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ‖(p + σ • (q - p)) - (p' + σ • (q' - p'))‖ ≤ ‖p - p'‖ + ‖q - q'‖ := by
  have e : (p + σ • (q - p)) - (p' + σ • (q' - p')) = (1 - σ) • (p - p') + σ • (q - q') := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.2]),
    abs_of_nonneg hσ.1]
  nlinarith [hσ.1, hσ.2, norm_nonneg (p - p'), norm_nonneg (q - q')]

theorem norm_segmentParallelTransport_sub_le_of_convex [Fact SegmentParallelTransportProperties] {Q : Set RealFourSpace} (hQ : Convex ℝ Q) {A A' : GaugePotential r s} (hAc : ContinuousOn A Q)
    (hAc' : ContinuousOn A' Q) {δ LA M Dm : ℝ} (hLA : 0 ≤ LA)
    (hA : ∀ u ∈ Q, ∀ u' ∈ Q, ‖A u - A' u'‖ ≤ δ + LA * ‖u - u'‖) (hM : ∀ u ∈ Q, ‖A' u‖ ≤ M)
    (hD : ∀ u ∈ Q, ∀ u' ∈ Q, ‖u - u'‖ ≤ Dm) {p q p' q' : RealFourSpace} (hp : p ∈ Q) (hq : q ∈ Q) (hp' : p' ∈ Q)
    (hq' : q' ∈ Q) :
    ‖segmentParallelTransport A p q - segmentParallelTransport A' p' q'‖ ≤ 8 * (Dm * (δ + LA * (‖p - p'‖ + ‖q - q'‖)) + (‖p - p'‖ + ‖q - q'‖) * M) ∧
      segmentParallelTransport A p q ∈ unitary (GaugeAmbientAlgebra r s) ∧ segmentParallelTransport A' p' q' ∈ unitary (GaugeAmbientAlgebra r s) := by
  have s1 : segment ℝ p q ⊆ Q := hQ.segment_subset hp hq
  have s2 : segment ℝ p' q' ⊆ Q := hQ.segment_subset hp' hq'
  have h := norm_segmentParallelTransport_sub_le_of_forall_segment (hAc.mono s1) (hAc'.mono s2) (δ := δ + LA * (‖p - p'‖ + ‖q - q'‖)) (M := M)
    (fun σ hσ => (hA _ (add_smul_sub_mem_of_convex hQ hp hq hσ) _ (add_smul_sub_mem_of_convex hQ hp' hq' hσ)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_lineMap_sub_lineMap_le p q p' q' hσ) hLA)))
    (fun σ hσ => hM _ (add_smul_sub_mem_of_convex hQ hp' hq' hσ))
  refine ⟨h.1.trans ?_, h.2, segmentParallelTransport_mem_unitary (hAc'.mono s2)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p' hp')
  have e1 : ‖q - p‖ ≤ Dm := hD q hq p hp
  have e2 : ‖(q - p) - (q' - p')‖ ≤ ‖p - p'‖ + ‖q - q'‖ := by
    have : (q - p) - (q' - p') = (q - q') - (p - p') := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have hδ0 : 0 ≤ δ + LA * (‖p - p'‖ + ‖q - q'‖) := by
    have := hA p hp p hp
    simp only [sub_self, norm_zero, mul_zero, add_zero] at this
    have := norm_nonneg (A p - A' p)
    nlinarith [norm_nonneg (p - p'), norm_nonneg (q - q')]
  have := mul_le_mul_of_nonneg_right e1 hδ0
  have := mul_le_mul_of_nonneg_right e2 hM0
  nlinarith

theorem norm_star_mul_sub_star_mul_le {a b c : GaugeAmbientAlgebra r s} (hc : ‖c‖ ≤ 1) : ‖star (a * c) - star (b * c)‖ ≤ ‖a - b‖ := by
  rw [← star_sub, norm_star, ← sub_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)

theorem norm_sub_mul_right_le_of_norm_le_one {a b c : GaugeAmbientAlgebra r s} (hc : ‖c‖ ≤ 1) : ‖a * c - b * c‖ ≤ ‖a - b‖ := by
  rw [← sub_mul]; exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)

theorem norm_gaugeGroup_coe_le_one (g : GaugeGroup r s) : ‖g.1‖ ≤ 1 := norm_le_one_of_mem_unitary g.2

theorem norm_mul_mul_sub_mul_mul_le_of_mem_unitary {a b c a' b' c' : GaugeAmbientAlgebra r s} (_ha : a ∈ unitary (GaugeAmbientAlgebra r s)) (hb : b ∈ unitary (GaugeAmbientAlgebra r s))
    (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) (ha' : a' ∈ unitary (GaugeAmbientAlgebra r s)) (hb' : b' ∈ unitary (GaugeAmbientAlgebra r s))
    (_hc' : c' ∈ unitary (GaugeAmbientAlgebra r s)) : ‖a * b * c - a' * b' * c'‖ ≤ ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ := by
  refine (norm_mul_sub_mul_le_add_of_norm_le_one (norm_le_one_of_mem_unitary (mul_mem ha' hb')) (norm_le_one_of_mem_unitary hc)).trans ?_
  have := norm_mul_sub_mul_le_add_of_norm_le_one (a := a) (b := b) (a' := a') (b' := b') (norm_le_one_of_mem_unitary ha') (norm_le_one_of_mem_unitary hb)
  linarith

theorem abs_outerCutoff_prod_sub_le {rt : RealFourSpace → ℝ} (hr1 : ∀ u, |rt u| ≤ 1) {Lr : ℝ}
    (hLr : ∀ u u', |rt u - rt u'| ≤ Lr * ‖u - u'‖) (w w' : RealFourSpace × RealFourSpace) :
    |rt w.1 * rt w.2 - rt w'.1 * rt w'.2| ≤ Lr * (‖w.1 - w'.1‖ + ‖w.2 - w'.2‖) := by
  have e : rt w.1 * rt w.2 - rt w'.1 * rt w'.2 = (rt w.1 - rt w'.1) * rt w.2 + rt w'.1 * (rt w.2 - rt w'.2) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hLr w.1 w'.1) (hr1 w.2) (abs_nonneg _)
    ((abs_nonneg _).trans (hLr w.1 w'.1))
  have h2 := mul_le_mul (hr1 w'.1) (hLr w.2 w'.2) (abs_nonneg _) zero_le_one
  nlinarith

theorem abs_apply_le_opNorm_of_norm_le_one (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) {X : GaugeAmbientAlgebra r s} (hX : ‖X‖ ≤ 1) : |ℓ X| ≤ ‖ℓ‖ := by
  have := ℓ.le_opNorm X
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_of_le_one_right (norm_nonneg _) hX)

theorem abs_parallelTransportIntegrand_sub_le [Fact SegmentParallelTransportProperties] {Q : Set RealFourSpace} (hQ : Convex ℝ Q) {A A' : GaugePotential r s} (hAc : ContinuousOn A Q)
    (hAc' : ContinuousOn A' Q) {δ LA M Dm : ℝ} (hLA : 0 ≤ LA)
    (hA : ∀ u ∈ Q, ∀ u' ∈ Q, ‖A u - A' u'‖ ≤ δ + LA * ‖u - u'‖) (hM : ∀ u ∈ Q, ‖A' u‖ ≤ M)
    (hD : ∀ u ∈ Q, ∀ u' ∈ Q, ‖u - u'‖ ≤ Dm) {rt : RealFourSpace → ℝ} (hr1 : ∀ u, |rt u| ≤ 1) {Lr : ℝ} (hLr0 : 0 ≤ Lr)
    (hLr : ∀ u u', |rt u - rt u'| ≤ Lr * ‖u - u'‖) (hrQ : ∀ u, rt u ≠ 0 → u ∈ Q) {y : RealFourSpace} (hy : y ∈ Q)
    (g : GaugeGroup r s) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (w w' : RealFourSpace × RealFourSpace) :
    |parallelTransportIntegrand A rt y g ℓ w - parallelTransportIntegrand A' rt y g ℓ w'| ≤
      ‖ℓ‖ * (Lr * (‖w.1 - w'.1‖ + ‖w.2 - w'.2‖) + 3 * (8 * (Dm * (δ + LA * (‖w.1 - w'.1‖ + ‖w.2 - w'.2‖)) +
        (‖w.1 - w'.1‖ + ‖w.2 - w'.2‖) * M))) := by
  set ε := ‖w.1 - w'.1‖ + ‖w.2 - w'.2‖ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  have hD0 : 0 ≤ Dm := (norm_nonneg _).trans (hD y hy y hy)
  have hδ0 : 0 ≤ δ := by
    have := hA y hy y hy; simp only [sub_self, norm_zero, mul_zero, add_zero] at this
    exact (norm_nonneg _).trans this
  have hℓ := norm_nonneg ℓ
  set B := 8 * (Dm * (δ + LA * ε) + ε * M) with hB
  have hB0 : 0 ≤ B := by positivity
  have ha := abs_outerCutoff_prod_sub_le hr1 hLr w w'
  set a := rt w.1 * rt w.2
  set a' := rt w'.1 * rt w'.2
  have ha1 : |a'| ≤ 1 := by
    simp only [a', abs_mul]; exact mul_le_one₀ (hr1 _) (abs_nonneg _) (hr1 _)
  set X := star (segmentParallelTransport A y w.2 * g.1) * segmentParallelTransport A w.1 w.2 * (segmentParallelTransport A y w.1 * g.1)
  set X' := star (segmentParallelTransport A' y w'.2 * g.1) * segmentParallelTransport A' w'.1 w'.2 * (segmentParallelTransport A' y w'.1 * g.1)
  have eT : parallelTransportIntegrand A rt y g ℓ w = a * ℓ X := rfl
  have eT' : parallelTransportIntegrand A' rt y g ℓ w' = a' * ℓ X' := rfl
  rw [eT, eT']
  have hpos : 0 ≤ ‖ℓ‖ * (Lr * ε + 3 * B) := by positivity
  have uP : ∀ {A₁ : GaugePotential r s}, ContinuousOn A₁ Q → ∀ {p q : RealFourSpace}, p ∈ Q → q ∈ Q →
      segmentParallelTransport A₁ p q ∈ unitary (GaugeAmbientAlgebra r s) := fun hA₁ _ _ hp hq => segmentParallelTransport_mem_unitary (hA₁.mono (hQ.segment_subset hp hq))
  have uX : ∀ {A₁ : GaugePotential r s}, ContinuousOn A₁ Q → ∀ {p q : RealFourSpace}, p ∈ Q → q ∈ Q →
      ‖star (segmentParallelTransport A₁ y q * g.1) * segmentParallelTransport A₁ p q * (segmentParallelTransport A₁ y p * g.1)‖ ≤ 1 := fun hA₁ _ _ hp hq =>
    norm_le_one_of_mem_unitary (mul_mem (mul_mem (Unitary.star_mem (mul_mem (uP hA₁ hy hq) g.2)) (uP hA₁ hp hq))
      (mul_mem (uP hA₁ hy hp) g.2))
  by_cases h0 : a = 0 <;> by_cases h0' : a' = 0
  · rw [h0, h0']; simpa using hpos
  · have hX' := uX hAc' (hrQ _ (left_ne_zero_of_mul h0')) (hrQ _ (right_ne_zero_of_mul h0'))
    rw [h0, zero_mul, zero_sub, abs_neg, abs_mul]
    have e1 := mul_le_mul ha1 (abs_apply_le_opNorm_of_norm_le_one ℓ hX') (abs_nonneg _) zero_le_one
    rw [h0, zero_sub, abs_neg] at ha
    have e3 := mul_le_mul (ha) (abs_apply_le_opNorm_of_norm_le_one ℓ hX') (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg (ℓ X'), abs_nonneg a']
  · have m1 := hrQ _ (left_ne_zero_of_mul h0)
    have m2 := hrQ _ (right_ne_zero_of_mul h0)
    have hX := uX hAc m1 m2
    rw [h0', zero_mul, sub_zero, abs_mul]
    rw [h0', sub_zero] at ha
    have e3 := mul_le_mul ha (abs_apply_le_opNorm_of_norm_le_one ℓ hX) (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg (ℓ X), abs_nonneg a]
  · have m1 := hrQ _ (left_ne_zero_of_mul h0)
    have m2 := hrQ _ (right_ne_zero_of_mul h0)
    have m1' := hrQ _ (left_ne_zero_of_mul h0')
    have m2' := hrQ _ (right_ne_zero_of_mul h0')
    have mono : ∀ e, e ≤ ε → 8 * (Dm * (δ + LA * e) + e * M) ≤ B := fun e he => by
      have := mul_le_mul_of_nonneg_left he hLA
      have := mul_le_mul_of_nonneg_left this hD0
      have := mul_le_mul_of_nonneg_right he hM0
      simp only [hB]; nlinarith
    have d1 := norm_segmentParallelTransport_sub_le_of_convex hQ hAc hAc' hLA hA hM hD hy m2 hy m2'
    have d2 := norm_segmentParallelTransport_sub_le_of_convex hQ hAc hAc' hLA hA hM hD m1 m2 m1' m2'
    have d3 := norm_segmentParallelTransport_sub_le_of_convex hQ hAc hAc' hLA hA hM hD hy m1 hy m1'
    simp only [sub_self, norm_zero, zero_add] at d1 d3
    have b1 := d1.1.trans (mono _ (by simp only [hε]; linarith [norm_nonneg (w.1 - w'.1)]))
    have b2 := d2.1.trans (mono _ le_rfl)
    have b3 := d3.1.trans (mono _ (by simp only [hε]; linarith [norm_nonneg (w.2 - w'.2)]))
    have hXX : ‖X - X'‖ ≤ 3 * B := by
      have := norm_mul_mul_sub_mul_mul_le_of_mem_unitary (Unitary.star_mem (mul_mem d1.2.1 g.2)) d2.2.1 (mul_mem d3.2.1 g.2)
        (Unitary.star_mem (mul_mem d1.2.2 g.2)) d2.2.2 (mul_mem d3.2.2 g.2)
      have s1 := norm_star_mul_sub_star_mul_le (a := segmentParallelTransport A y w.2) (b := segmentParallelTransport A' y w'.2) (norm_gaugeGroup_coe_le_one g)
      have s3 := norm_sub_mul_right_le_of_norm_le_one (a := segmentParallelTransport A y w.1) (b := segmentParallelTransport A' y w'.1) (norm_gaugeGroup_coe_le_one g)
      linarith
    have hX := uX hAc m1 m2
    have e : a * ℓ X - a' * ℓ X' = (a - a') * ℓ X + a' * ℓ (X - X') := by rw [map_sub]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := mul_le_mul ha (abs_apply_le_opNorm_of_norm_le_one ℓ hX) (abs_nonneg _) (by positivity)
    have e2 : |ℓ (X - X')| ≤ ‖ℓ‖ * (3 * B) := by
      have := ℓ.le_opNorm (X - X'); rw [Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_left hXX hℓ)
    have e3 := mul_le_mul ha1 e2 (abs_nonneg _) zero_le_one
    nlinarith

end MonopoleEquations.CoordinateDistControl
