import MonopoleEquations.BubbleTreeModels.AffineChangeOfVariablesConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem continuous_mul_cutoff_comp_affine {φ rt : RealFourSpace → ℝ} {H : RealFourSpace → ℝ} (hφ : Continuous φ) (hH : Continuous fun u => rt u * H u)
    (c : ℝ) (b : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) :
    Continuous fun z => φ z * (c * rt (b + L z) * H (b + L z)) := by
  have hk : Continuous fun z => b + L z := continuous_const.add L.continuous
  have h2 : Continuous fun z => rt (b + L z) * H (b + L z) := hH.comp hk
  have h : Continuous fun z => φ z * (c * (rt (b + L z) * H (b + L z))) :=
    hφ.mul (continuous_const.mul h2)
  refine h.congr fun z => ?_
  ring

theorem norm_mul_cutoff_comp_affine_le {φ rt : RealFourSpace → ℝ} {H : RealFourSpace → ℝ} {Mφ : ℝ} (hMφ : ∀ z, ‖φ z‖ ≤ Mφ) {Y : RealFourSpace → ℝ} {a : ℝ}
    (hH : ∀ u, |rt u * H u| ≤ a * Y u) (ha : 0 ≤ a) (hY : ∀ u, 0 ≤ Y u) (c : ℝ) (b : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (z : RealFourSpace) :
    |φ z * (c * rt (b + L z) * H (b + L z))| ≤ Mφ * |c| * a * Y (b + L z) := by
  have e : φ z * (c * rt (b + L z) * H (b + L z)) = φ z * c * (rt (b + L z) * H (b + L z)) := by ring
  rw [e, abs_mul, abs_mul]
  have h1 : |φ z| ≤ Mφ := by rw [← Real.norm_eq_abs]; exact hMφ z
  have h2 := hH (b + L z)
  have h3 : |φ z| * |c| ≤ Mφ * |c| := mul_le_mul_of_nonneg_right h1 (abs_nonneg c)
  have h4 : 0 ≤ Mφ * |c| := mul_nonneg ((abs_nonneg _).trans h1) (abs_nonneg c)
  calc |φ z| * |c| * |rt (b + L z) * H (b + L z)| ≤ Mφ * |c| * (a * Y (b + L z)) :=
        mul_le_mul h3 h2 (abs_nonneg _) h4
    _ = _ := by ring

variable (P : QuaternionicRepresentation r s V)

theorem tendsto_integral_transported_section_comp_affine [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality]
    (hP : P.IsQuaternionicUnitary) {ι : Type} (l : Ultrafilter ι)
    {U : Set RealFourSpace} (hU : IsOpen U) (hUc : Convex ℝ U) (F : Finset RealFourSpace)
    {e : ι → Frame} {e₀ : Frame} (he₀ : e₀.IsSmoothOn U) (he : TendstoSmoothLocally (l : Filter ι) U e e₀)
    (hen : ∀ᶠ n in (l : Filter ι), (e n).IsSmoothOn U)
    {A : ι → GaugePotential r s} {A₀ : GaugePotential r s} (hAn : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) U)
    (hA₀ : ContDiffOn ℝ ∞ A₀ U)
    {h : ι → RealFourSpace → GaugeAmbientAlgebra r s} (hh : EventuallyUnitaryLocally (l : Filter ι) h (U \ (F : Set RealFourSpace)))
    (hA : TendstoSmoothLocally (l : Filter ι) (U \ (F : Set RealFourSpace)) (fun n => gaugeTransform (e n) (h n) (A n)) A₀)
    {χ : ι → RealFourSpace → V} {χ₀ : RealFourSpace → V} (hχn : ∀ᶠ n in (l : Filter ι), ContinuousOn (χ n) U)
    (hχ₀ : ContinuousOn χ₀ U)
    (hχ : TendstoSmoothLocally (l : Filter ι) (U \ (F : Set RealFourSpace)) (fun n x => P.groupAction (h n x) (χ n x)) χ₀)
    {rt : RealFourSpace → ℝ} (hrt : Continuous rt) (hrtc : HasCompactSupport rt) (hrtU : tsupport rt ⊆ U)
    (hrt0 : ∀ x, 0 ≤ rt x)
    {B : ℝ} (hL2 : ∀ᶠ n in (l : Filter ι), ∫ x, rt x ^ 2 * ‖χ n x‖ ^ 2 ≤ B)
    (hL2₀ : ∫ x, rt x ^ 2 * ‖χ₀ x‖ ^ 2 ≤ B)
    {y : ι → RealFourSpace} {y₀ : RealFourSpace} (hy₀ : y₀ ∈ U) (hy₀F : y₀ ∉ F) (hy : Tendsto y l (𝓝 y₀))
    {g : ι → GaugeAmbientAlgebra r s} {g₀ : GaugeAmbientAlgebra r s} (hgu : ∀ n, g n ∈ unitary (GaugeAmbientAlgebra r s)) (hg₀ : g₀ ∈ unitary (GaugeAmbientAlgebra r s))
    (hg : Tendsto (fun n => h n (y n) * g n) l (𝓝 g₀))
    {b : ι → RealFourSpace} {b₀ : RealFourSpace} (hb : Tendsto b l (𝓝 b₀)) {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hL₀ : L₀.IsInvertible) (hL : Tendsto L l (𝓝 L₀)) {c : ι → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀))
    {φ : RealFourSpace → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (v : V) :
    Tendsto (fun n => ∫ z, φ z * (c n * rt (b n + L n z) *
      ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential (e n) (A n)) (y n) (b n + L n z) * g n)) (χ n (b n + L n z))⟫)) l
      (𝓝 (∫ z, φ z * (c₀ * rt (b₀ + L₀ z) *
        ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential e₀ A₀) y₀ (b₀ + L₀ z) * g₀)) (χ₀ (b₀ + L₀ z))⟫))) := by
  classical
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hφc
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hO : IsOpen (U \ (F : Set RealFourSpace)) := hU.sdiff F.finite_toSet.isClosed
  have hLinv := eventually_isInvertible_of_tendsto hL₀ hL
  have hAf₀ : ContDiffOn ℝ ∞ (coordinatePotential e₀ A₀) U := contDiffOn_coordinatePotential he₀ hA₀
  have hev : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (coordinatePotential (e n) (A n)) U ∧ y n ∈ U ∧
      ContinuousOn (χ n) U ∧ (L n).IsInvertible ∧ ∫ x, rt x ^ 2 * ‖χ n x‖ ^ 2 ≤ B := by
    filter_upwards [hen, hAn, hy (hU.mem_nhds hy₀), hχn, hLinv, hL2] with n h1 h2 h3 h4 h5 h6
    exact ⟨contDiffOn_coordinatePotential h1 h2, h3, h4, h5, h6⟩
  obtain ⟨hGo1, hGn1⟩ := (((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.2 (F : Set RealFourSpace) F.finite_toSet).1 y₀ hy₀F
  set G : Set RealFourSpace := {z | b₀ + L₀ z ∉ tsupport rt} ∪
    {z | b₀ + L₀ z ∈ U ∧ Disjoint (segment ℝ y₀ (b₀ + L₀ z)) (F : Set RealFourSpace)} with hGdef
  have hk₀ : Continuous fun z => b₀ + L₀ z := continuous_const.add L₀.continuous
  have hGo : IsOpen G :=
    ((isClosed_tsupport rt).isOpen_compl.preimage hk₀).union ((hU.inter hGo1).preimage hk₀)
  have hKG : volume (tsupport φ \ G) = 0 := by
    obtain ⟨E₀, hE₀⟩ := hL₀
    refine measure_mono_null ?_ (volume_preimage_affine_eq_zero E₀ b₀ hGn1)
    intro z hz
    simp only [mem_diff, hGdef, mem_union, mem_setOf_eq, not_or, not_not, not_and] at hz
    simp only [mem_preimage, mem_compl_iff, mem_setOf_eq]
    have := hz.2.2 (hrtU hz.2.1)
    rwa [← hE₀] at this
  have hdet : Continuous fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det := ContinuousLinearMap.continuous_det
  have hdet₀ : L₀.det ≠ 0 := by
    obtain ⟨E₀, hE₀⟩ := hL₀
    rw [← hE₀]
    exact (LinearEquiv.isUnit_det' E₀.toLinearEquiv).ne_zero
  set Q : ι → ℝ := fun n => (Mφ * |c n| * ‖v‖) ^ 2 * |(L n).det⁻¹| with hQ
  set Q₀ : ℝ := (Mφ * |c₀| * ‖v‖) ^ 2 * |L₀.det⁻¹| with hQ₀
  have hQt : Tendsto Q l (𝓝 Q₀) := by
    refine ((((tendsto_const_nhds.mul hc.abs).mul tendsto_const_nhds).pow 2).mul ?_)
    exact (((hdet.tendsto L₀).comp hL).inv₀ hdet₀).abs
  have hQev : ∀ᶠ n in (l : Filter ι), Q n ≤ Q₀ + 1 :=
    (hQt.eventually (gt_mem_nhds (by linarith : Q₀ < Q₀ + 1))).mono fun n hn => hn.le
  have hQ₀0 : 0 ≤ Q₀ := by positivity
  have hGfun : ∀ {χ' : RealFourSpace → V}, ContinuousOn χ' U →
      Continuous (fun u => rt u ^ 2 * ‖χ' u‖ ^ 2) ∧ HasCompactSupport (fun u => rt u ^ 2 * ‖χ' u‖ ^ 2) := by
    intro χ' hχ'
    have hs : tsupport (fun u => rt u ^ 2) ⊆ tsupport rt :=
      tsupport_comp_subset (g := fun x : ℝ => x ^ 2) (by norm_num) rt
    refine ⟨continuous_mul_of_tsupport_subset hU (hrt.pow 2) (hs.trans hrtU) ((continuous_norm.comp_continuousOn hχ').pow 2), ?_⟩
    exact (hrtc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)).mul_right
  have hL2gen : ∀ {χ' : RealFourSpace → V} {c' : ℝ} {b' : RealFourSpace} {L' : RealFourSpace →L[ℝ] RealFourSpace}, ContinuousOn χ' U → L'.IsInvertible →
      ∫ x, rt x ^ 2 * ‖χ' x‖ ^ 2 ≤ B →
      IntegrableOn (fun z => (Mφ * |c'| * ‖v‖ * (rt (b' + L' z) * ‖χ' (b' + L' z)‖)) ^ 2) (tsupport φ) ∧
      ∫ z in tsupport φ, (Mφ * |c'| * ‖v‖ * (rt (b' + L' z) * ‖χ' (b' + L' z)‖)) ^ 2 ≤
        (Mφ * |c'| * ‖v‖) ^ 2 * |L'.det⁻¹| * max B 0 := by
    intro χ' c' b' L' hχ' hL' hB'
    obtain ⟨hG1, hG2⟩ := hGfun hχ'
    obtain ⟨hi, he⟩ := integrable_integral_comp_affine_of_hasCompactSupport hL' b' hG1 hG2
    have e1 : (fun z => (Mφ * |c'| * ‖v‖ * (rt (b' + L' z) * ‖χ' (b' + L' z)‖)) ^ 2) =
        fun z => (Mφ * |c'| * ‖v‖) ^ 2 * (rt (b' + L' z) ^ 2 * ‖χ' (b' + L' z)‖ ^ 2) := by
      funext z; ring
    rw [e1]
    have hi2 := hi.const_mul ((Mφ * |c'| * ‖v‖) ^ 2)
    refine ⟨hi2.integrableOn, ?_⟩
    calc ∫ z in tsupport φ, (Mφ * |c'| * ‖v‖) ^ 2 * (rt (b' + L' z) ^ 2 * ‖χ' (b' + L' z)‖ ^ 2)
        ≤ ∫ z, (Mφ * |c'| * ‖v‖) ^ 2 * (rt (b' + L' z) ^ 2 * ‖χ' (b' + L' z)‖ ^ 2) :=
          setIntegral_le_integral hi2 (Eventually.of_forall fun z => by positivity)
      _ = (Mφ * |c'| * ‖v‖) ^ 2 * (|L'.det⁻¹| * ∫ u, rt u ^ 2 * ‖χ' u‖ ^ 2) := by
          rw [integral_const_mul, he]
      _ ≤ (Mφ * |c'| * ‖v‖) ^ 2 * (|L'.det⁻¹| * max B 0) := by
          gcongr; exact hB'.trans (le_max_left _ _)
      _ = _ := by ring
  refine tendsto_integral_of_integral_sq_le_of_tendsto_off_finset l hφc (F.image fun x => L₀.inverse (x - b₀)) hGo hKG
    (w := fun n z => Mφ * |c n| * ‖v‖ * (rt (b n + L n z) * ‖χ n (b n + L n z)‖))
    (w₀ := fun z => Mφ * |c₀| * ‖v‖ * (rt (b₀ + L₀ z) * ‖χ₀ (b₀ + L₀ z)‖)) (B := (Q₀ + 1) * max B 0)
    ?hfK ?hf₀K ?hm ?hm₀ ?hw ?hw₀ ?hL2 ?hL2₀ ?hloc ?hc₀ ?hconv
  case hfK => exact Eventually.of_forall fun n z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  case hf₀K => exact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  case hm =>
    filter_upwards [hev] with n hn
    exact (continuous_mul_cutoff_comp_affine hφ (continuous_cutoff_mul_inner_groupAction P hP hU hUc hn.1 hn.2.1 hn.2.2.1 hrt hrtU (g n) v) (c n) (b n)
      (L n)).aestronglyMeasurable
  case hm₀ =>
    exact (continuous_mul_cutoff_comp_affine hφ (continuous_cutoff_mul_inner_groupAction P hP hU hUc hAf₀ hy₀ hχ₀ hrt hrtU g₀ v) c₀ b₀ L₀).aestronglyMeasurable
  case hw =>
    filter_upwards [hev] with n hn
    exact Eventually.of_forall fun z => norm_mul_cutoff_comp_affine_le (H := fun u => ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential (e n) (A n))
      (y n) u * g n)) (χ n u)⟫) (Y := fun u => rt u * ‖χ n u‖) hMφ
      (abs_cutoff_mul_inner_transport_le P hP hU hUc hn.1 hn.2.1 hrtU hrt0 (hgu n) (χ n) v) (norm_nonneg v)
      (fun u => mul_nonneg (hrt0 u) (norm_nonneg _)) (c n) (b n) (L n) z
  case hw₀ =>
    exact Eventually.of_forall fun z => norm_mul_cutoff_comp_affine_le (H := fun u => ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential e₀ A₀)
      y₀ u * g₀)) (χ₀ u)⟫) (Y := fun u => rt u * ‖χ₀ u‖) hMφ
      (abs_cutoff_mul_inner_transport_le P hP hU hUc hAf₀ hy₀ hrtU hrt0 hg₀ χ₀ v) (norm_nonneg v)
      (fun u => mul_nonneg (hrt0 u) (norm_nonneg _)) c₀ b₀ L₀ z
  case hL2 =>
    filter_upwards [hev, hQev] with n hn hQn
    obtain ⟨h1, h2⟩ := hL2gen (c' := c n) (b' := b n) hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hQn (le_max_right _ _))⟩
  case hL2₀ =>
    obtain ⟨h1, h2⟩ := hL2gen (c' := c₀) (b' := b₀) hχ₀ hL₀ hL2₀
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _))⟩
  case hc₀ =>
    exact (continuous_mul_cutoff_comp_affine hφ (continuous_cutoff_mul_inner_groupAction P hP hU hUc hAf₀ hy₀ hχ₀ hrt hrtU g₀ v) c₀ b₀ L₀).continuousOn
  case hloc =>
    intro η hη
    obtain ⟨E₀, hE₀⟩ := hL₀
    subst hE₀
    have hinv : (E₀ : RealFourSpace →L[ℝ] RealFourSpace).inverse = (E₀.symm : RealFourSpace →L[ℝ] RealFourSpace) := ContinuousLinearMap.inverse_equiv E₀
    set Ni := ‖(E₀.symm : RealFourSpace →L[ℝ] RealFourSpace)‖
    set ηu := η / (Ni + 1) with hηudef
    have hNi : 0 ≤ Ni := norm_nonneg _
    have hηu : 0 < ηu := div_pos hη (by positivity)
    set K' := tsupport rt ∩ farFromFinset F (ηu / 2)
    have hK' : IsCompact K' := hrtc.inter_right (isClosed_farFromFinset F _)
    have hK'O : K' ⊆ U \ (F : Set RealFourSpace) := by
      intro u hu
      refine ⟨hrtU hu.1, fun huF => ?_⟩
      have := hu.2 u huF
      rw [dist_self] at this
      linarith
    obtain ⟨Mχ, hMχ⟩ := exists_norm_le_of_tendstoSmoothLocally hχ hK' hK'O
    have hunit : ∀ᶠ n in (l : Filter ι), ∀ u ∈ K', h n u ∈ unitary (GaugeAmbientAlgebra r s) :=
      eventually_forall_mem_of_isCompact hK' fun x hx => by
        obtain ⟨ρ, hρ, H⟩ := hh x (hK'O hx)
        exact ⟨ρ, hρ, H.mono fun n hn u hu => hn.mem_unitary u hu⟩
    obtain ⟨Mrt, hMrt⟩ := hrt.bounded_above_of_compact_support hrtc
    have hMc : ∀ᶠ n in (l : Filter ι), |c n| ≤ |c₀| + 1 :=
      (hc.abs.eventually (gt_mem_nhds (by linarith : |c₀| < |c₀| + 1))).mono fun n hn => hn.le
    refine ⟨Mφ * (|c₀| + 1) * ‖v‖ * (|Mrt| * |Mχ|), ?_⟩
    filter_upwards [hev, hunit, hMχ, hMc, eventually_forall_mem_dist_affine_lt hφc hb hL (half_pos hηu)] with n hn hun hMn hcn haff z hz
    have hb1 := norm_mul_cutoff_comp_affine_le (H := fun u => ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential (e n) (A n))
      (y n) u * g n)) (χ n u)⟫) (Y := fun u => rt u * ‖χ n u‖) hMφ
      (abs_cutoff_mul_inner_transport_le P hP hU hUc hn.1 hn.2.1 hrtU hrt0 (hgu n) (χ n) v) (norm_nonneg v)
      (fun u => mul_nonneg (hrt0 u) (norm_nonneg _)) (c n) (b n) (L n) z
    refine hb1.trans ?_
    have hY : rt (b n + L n z) * ‖χ n (b n + L n z)‖ ≤ |Mrt| * |Mχ| := by
      by_cases hr : rt (b n + L n z) = 0
      · rw [hr, zero_mul]; positivity
      have hmem : b n + L n z ∈ K' := by
        refine ⟨subset_tsupport _ hr, fun x hx => ?_⟩
        have h1 := hz.2 ((E₀ : RealFourSpace →L[ℝ] RealFourSpace).inverse (x - b₀)) (Finset.mem_image_of_mem _ hx)
        rw [hinv] at h1
        have e : z - (E₀.symm : RealFourSpace →L[ℝ] RealFourSpace) (x - b₀) = (E₀.symm : RealFourSpace →L[ℝ] RealFourSpace) (b₀ + E₀ z - x) := by
          simp only [ContinuousLinearEquiv.coe_coe, map_sub, map_add, ContinuousLinearEquiv.symm_apply_apply]
          abel
        rw [dist_eq_norm, e] at h1
        have h2 := (E₀.symm : RealFourSpace →L[ℝ] RealFourSpace).le_opNorm (b₀ + E₀ z - x)
        have h3 : ηu ≤ dist (b₀ + E₀ z) x := by
          rw [dist_eq_norm, hηudef, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (b₀ + E₀ z - x)]
        have h4 := haff z hz.1
        simp only [ContinuousLinearEquiv.coe_coe] at h4
        have h5 := dist_triangle (b₀ + E₀ z) (b n + L n z) x
        rw [dist_comm] at h4
        linarith
      have hχb : ‖χ n (b n + L n z)‖ ≤ Mχ := by
        have := hMn _ hmem
        rwa [norm_groupAction_of_mem_unitary P hP (hun _ hmem)] at this
      have hrb : rt (b n + L n z) ≤ |Mrt| := by
        have := hMrt (b n + L n z)
        rw [Real.norm_eq_abs] at this
        exact (le_abs_self _).trans (this.trans (le_abs_self _))
      calc rt (b n + L n z) * ‖χ n (b n + L n z)‖ ≤ |Mrt| * Mχ :=
            mul_le_mul hrb hχb (norm_nonneg _) (abs_nonneg _)
        _ ≤ |Mrt| * |Mχ| := mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    have hc' : Mφ * |c n| * ‖v‖ ≤ Mφ * (|c₀| + 1) * ‖v‖ := by gcongr
    exact mul_le_mul hc' hY (mul_nonneg (hrt0 _) (norm_nonneg _)) (by positivity)
  case hconv =>
    intro zs z₀ hz₀ hzK hzt
    have hu : Tendsto (fun n => b n + L n (zs n)) l (𝓝 (b₀ + L₀ z₀)) := hb.add (tendsto_apply_of_tendsto_baseSpace hL hzt)
    have hφt : Tendsto (fun n => φ (zs n)) l (𝓝 (φ z₀)) := (hφ.tendsto _).comp hzt
    have hrtt : Tendsto (fun n => rt (b n + L n (zs n))) l (𝓝 (rt (b₀ + L₀ z₀))) := (hrt.tendsto _).comp hu
    rcases hz₀.2 with hout | ⟨hin, hdisj⟩
    · have hev0 : ∀ᶠ n in (l : Filter ι), b n + L n (zs n) ∉ tsupport rt :=
        hu ((isClosed_tsupport rt).isOpen_compl.mem_nhds hout)
      have h0 : rt (b₀ + L₀ z₀) = 0 := image_eq_zero_of_notMem_tsupport hout
      simp only [h0, mul_zero, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev0] with n hn
      simp [image_eq_zero_of_notMem_tsupport hn]
    · set u₀ := b₀ + L₀ z₀
      have hseg : segment ℝ y₀ u₀ ⊆ U \ (F : Set RealFourSpace) := fun w hw =>
        ⟨hUc.segment_subset hy₀ hin hw, fun hwF => Set.disjoint_left.1 hdisj hw hwF⟩
      have hu₀O : u₀ ∈ U \ (F : Set RealFourSpace) := hseg (right_mem_segment ℝ y₀ u₀)
      have hy₀O : y₀ ∈ U \ (F : Set RealFourSpace) := hseg (left_mem_segment ℝ y₀ u₀)
      have he₀O : e₀.IsSmoothOn (U \ (F : Set RealFourSpace)) := ⟨hO, he₀.contDiffOn.mono diff_subset, fun x hx => he₀.isInvertible x hx.1⟩
      have hQ := ((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.1 ι l (U \ (F : Set RealFourSpace)) e e₀ A A₀ h y
        (fun n => b n + L n (zs n)) y₀ u₀ he₀O (tendstoSmoothLocally_mono he hO diff_subset) hA hh hseg hy hu
      have hχt := tendsto_apply_of_tendstoSmoothLocally hχ hu₀O hu
      obtain ⟨ρ1, hρ1, H1⟩ := hh y₀ hy₀O
      obtain ⟨ρ2, hρ2, H2⟩ := hh u₀ hu₀O
      have hact : Continuous P.groupAction := hP.contDiff_groupAction.continuous
      have hA1 : Tendsto (fun n => P.groupAction (star (h n (y n) * g n))) l (𝓝 (P.groupAction (star g₀))) :=
        (hact.tendsto _).comp ((continuous_star.tendsto _).comp hg)
      have hA2 : Tendsto (fun n => P.groupAction (star (h n (b n + L n (zs n)) * segmentParallelTransport (coordinatePotential (e n) (A n)) (y n)
          (b n + L n (zs n)) * star (h n (y n))))) l (𝓝 (P.groupAction (star (segmentParallelTransport (coordinatePotential e₀ A₀) y₀ u₀)))) :=
        (hact.tendsto _).comp ((continuous_star.tendsto _).comp hQ)
      have hin := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) (tendsto_apply_of_tendsto_representationSpace hA1 (tendsto_apply_of_tendsto_representationSpace hA2 hχt))
      have hlim := hφt.mul ((hc.mul hrtt).mul hin)
      have e0 : φ z₀ * (c₀ * rt u₀ * ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential e₀ A₀) y₀ u₀ * g₀)) (χ₀ u₀)⟫) =
          φ z₀ * (c₀ * rt u₀ * ⟪v, P.groupAction (star g₀) (P.groupAction (star (segmentParallelTransport (coordinatePotential e₀ A₀) y₀ u₀)) (χ₀ u₀))⟫) := by
        rw [star_mul, hP.groupAction_mul, ContinuousLinearMap.mul_apply]
      rw [e0]
      refine hlim.congr' ?_
      filter_upwards [H1, H2, hy (ball_mem_nhds y₀ hρ1), hu (ball_mem_nhds u₀ hρ2)] with n h1 h2 h3 h4
      rw [groupAction_star_mul_eq_comp P hP (p := segmentParallelTransport (coordinatePotential (e n) (A n)) (y n) (b n + L n (zs n))) (g := g n)
        (h1.mem_unitary _ h3) (h2.mem_unitary _ h4) (χ n (b n + L n (zs n)))]

end SampleFunctionalConvergence
end MonopoleEquations
