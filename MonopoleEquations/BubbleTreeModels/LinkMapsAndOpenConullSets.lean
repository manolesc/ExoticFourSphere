import MonopoleEquations.BubbleTreeModels.LocalSmoothConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ}

def linkAtScaledPoint (A : GaugePotential r s) (e : Frame) (rt : RealFourSpace → ℝ) (y : RealFourSpace) (lam : ℝ) (h : ℍ) (g : GaugeAmbientAlgebra r s) (py : RealFourSpace)
    (pg : GaugeAmbientAlgebra r s) (sc : ℝ) (z : RealFourSpace) : GaugeAmbientAlgebra r s :=
  rt (y + (lam • (e y ∘L leftRightMulCLM h 1)) (sc • z)) •
    (star (segmentParallelTransport A y (y + (lam • (e y ∘L leftRightMulCLM h 1)) (sc • z)) * g) *
      (segmentParallelTransport A py (y + (lam • (e y ∘L leftRightMulCLM h 1)) (sc • z)) * pg))

def linkAtPoint (A : GaugePotential r s) (rt : RealFourSpace → ℝ) (y : RealFourSpace) (g : GaugeAmbientAlgebra r s) (py : RealFourSpace) (pg : GaugeAmbientAlgebra r s) (u : RealFourSpace) : GaugeAmbientAlgebra r s :=
  rt u • (star (segmentParallelTransport A y u * g) * (segmentParallelTransport A py u * pg))

theorem linkAtScaledPoint_eq (A : GaugePotential r s) (e : Frame) (rt : RealFourSpace → ℝ) (y : RealFourSpace) (lam : ℝ) (h : ℍ) (g : GaugeAmbientAlgebra r s) (py : RealFourSpace)
    (pg : GaugeAmbientAlgebra r s) (sc : ℝ) (z : RealFourSpace) :
    linkAtScaledPoint A e rt y lam h g py pg sc z = linkAtPoint A rt y g py pg (y + (lam • (e y ∘L leftRightMulCLM h 1)) (sc • z)) := rfl

theorem continuous_linkAtPoint_and_norm_le [Fact SegmentTransportProperties] {U : Set RealFourSpace} {A : GaugePotential r s} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ A U) {rt : RealFourSpace → ℝ} (hrt : Continuous rt) (hts : tsupport rt ⊆ U)
    (hb : ∀ x, 0 ≤ rt x ∧ rt x ≤ 1) {y py : RealFourSpace} (hy : y ∈ U) (hpy : py ∈ U) {g pg : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (hpg : pg ∈ unitary (GaugeAmbientAlgebra r s)) :
    Continuous (linkAtPoint A rt y g py pg) ∧ ∀ u, ‖linkAtPoint A rt y g py pg u‖ ≤ |rt u| := by
  have H := (Fact.out : SegmentTransportProperties) r s U A hU hUc hA
  have hc : ∀ x ∈ U, ContinuousOn (fun w => segmentParallelTransport A x w) U := fun x hx =>
    H.2.1.continuousOn.comp (f := fun w => (x, w)) (by fun_prop) fun w hw => ⟨hx, hw⟩
  refine ⟨?_, fun u => ?_⟩
  · refine ContinuousOn.continuous_of_tsupport_subset ?_ hU
      ((tsupport_smul_subset_left _ _).trans hts)
    exact hrt.continuousOn.smul ((((hc y hy).mul continuousOn_const).star).mul
      ((hc py hpy).mul continuousOn_const))
  · by_cases hu : u ∈ U
    · unfold linkAtPoint
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      have h1 := norm_le_one_of_mem_unitary (mul_mem (H.1 y hy u hu).1 hg)
      have h2 := norm_le_one_of_mem_unitary (mul_mem (H.1 py hpy u hu).1 hpg)
      nlinarith [norm_nonneg (segmentParallelTransport A y u * g), norm_nonneg (segmentParallelTransport A py u * pg)]
    · have : rt u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (hts h)
      simp [linkAtPoint, this]

theorem star_mul_mul_mul_eq_insert_unitary_factors {R : Type} [Ring R] [StarRing R] (a b g pg Gy Gu Gp : R) (h1 : star Gy * Gy = 1)
    (h2 : star Gu * Gu = 1) (h3 : star Gp * Gp = 1) :
    star g * a * b * pg = star (Gy * g) * ((Gy * a * star Gu) * (Gu * b * star Gp)) * (Gp * pg) := by
  simp only [star_mul, mul_assoc]
  rw [← mul_assoc (star Gy) Gy, h1, one_mul, ← mul_assoc (star Gu) Gu, h2, one_mul,
    ← mul_assoc (star Gp) Gp, h3, one_mul]

theorem star_mul_mul_mul_eq_insert_unitary_ends {R : Type} [Ring R] [StarRing R] (a b g pg Gy Gp : R) (h1 : star Gy * Gy = 1)
    (h3 : star Gp * Gp = 1) :
    star g * a * b * pg = star (Gy * g) * (Gy * a * b * star Gp) * (Gp * pg) := by
  simp only [star_mul, mul_assoc]
  rw [← mul_assoc (star Gy) Gy, h1, one_mul, ← mul_assoc (star Gp) Gp, h3, one_mul]

def IsOpenConull (G : Set RealFourSpace) : Prop := IsOpen G ∧ volume Gᶜ = 0

theorem isOpenConull_inter {G G' : Set RealFourSpace} (h : IsOpenConull G) (h' : IsOpenConull G') : IsOpenConull (G ∩ G') :=
  ⟨h.1.inter h'.1, by rw [compl_inter]; exact measure_union_null h.2 h'.2⟩

theorem isOpenConull_preimage {f g : RealFourSpace → RealFourSpace} (hf : Continuous f) (hg : Differentiable ℝ g) (hgf : ∀ z, g (f z) = z)
    {W : Set RealFourSpace} (hW : IsOpenConull W) : IsOpenConull (f ⁻¹' W) := by
  refine ⟨hW.1.preimage hf, measure_mono_null (t := g '' Wᶜ) (fun z hz => ⟨f z, hz, hgf z⟩) ?_⟩
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg.differentiableOn hW.2

theorem isOpenConull_setOf_disjoint_segment [Fact SegmentParallelTransportProperties] {F : Set RealFourSpace} (hF : F.Finite) {y : RealFourSpace} (hy : y ∉ F) :
    IsOpenConull {u | Disjoint (segment ℝ y u) F} := by
  have := ((Fact.out : SegmentParallelTransportProperties) 0 0).2.2.2.2 F hF
  exact ⟨(this.1 y hy).1, (this.1 y hy).2⟩

theorem isOpenConull_compl_span_singleton (d : RealFourSpace) : IsOpenConull {w | w ∉ Submodule.span ℝ {d}} := by
  refine ⟨(Submodule.closed_of_finiteDimensional _).isOpen_compl, ?_⟩
  have : ({w | w ∉ Submodule.span ℝ {d}}ᶜ : Set RealFourSpace) = (Submodule.span ℝ {d} : Set RealFourSpace) := by
    ext w; simp
  rw [this]
  refine Measure.addHaar_submodule volume _ fun h => ?_
  have h1 := finrank_span_le_card (R := ℝ) ({d} : Set RealFourSpace)
  rw [h, finrank_top, finrank_euclideanSpace] at h1
  simp at h1

theorem isOpenConull_preimage_affine {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) (b : RealFourSpace) {W : Set RealFourSpace} (hW : IsOpenConull W) :
    IsOpenConull ((fun z => b + L z) ⁻¹' W) := by
  refine isOpenConull_preimage (g := fun w => L.inverse (w - b)) (by fun_prop) (by fun_prop) (fun z => ?_) hW
  simp [hL.inverse_apply_self]

theorem tendsto_integral_mul_of_isOpenConull [Fact TendstoIntegralOfContinuousConvergence] {ι : Type} (l : Ultrafilter ι) {φ : RealFourSpace → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {G : Set RealFourSpace} (hG : IsOpenConull G)
    {f : ι → RealFourSpace → ℝ} {f₀ : RealFourSpace → ℝ} {C : ℝ} (hf₀ : ContinuousOn f₀ (tsupport φ ∩ G))
    (hf : ∀ᶠ n in (l : Filter ι), Continuous (f n) ∧ ∀ θ, |f n θ| ≤ C)
    (hl : ∀ (θ : ι → RealFourSpace) (θ₀ : RealFourSpace), θ₀ ∈ tsupport φ → θ₀ ∈ G → (∀ n, θ n ∈ tsupport φ) →
      Tendsto θ l (𝓝 θ₀) → Tendsto (fun n => f n (θ n)) l (𝓝 (f₀ θ₀))) :
    Tendsto (fun n => ∫ θ, φ θ * f n θ) l (𝓝 (∫ θ, φ θ * f₀ θ)) := by
  obtain ⟨D, hD⟩ := hφ.bounded_above_of_compact_support hc
  have e : ∀ u : RealFourSpace → ℝ, ∫ θ in tsupport φ, φ θ * u θ = ∫ θ, φ θ * u θ := fun u =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have h0 : volume (tsupport φ \ G) = 0 := measure_mono_null (fun x hx => hx.2) hG.2
  have := (Fact.out : TendstoIntegralOfContinuousConvergence) ι RealFourSpace ℝ volume l (tsupport φ) G (fun n θ => φ θ * f n θ) (fun θ => φ θ * f₀ θ)
    (D * C) hc hG.1 h0 (hφ.continuousOn.mul hf₀) ?_ ?_
  · simpa only [e] using this
  · filter_upwards [hf] with n hn
    refine ⟨(hφ.mul hn.1).aestronglyMeasurable, fun θ _ => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hD θ) (hn.2 θ) (norm_nonneg _) ((norm_nonneg _).trans (hD θ))
  · intro θ θ₀ h1 h2 h3
    exact ((hφ.tendsto _).comp h3).mul (hl θ θ₀ h1.1 h1.2 h2 h3)

end NeckTransitionConvergence
end MonopoleEquations
