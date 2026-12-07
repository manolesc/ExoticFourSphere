import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter
noncomputable section
namespace MonopoleEquations.StripHeightCoordinates
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem torusLattice_add (g : GluingData) (j k j' k' : ℤ) : g.torusLattice j k + g.torusLattice j' k' = g.torusLattice (j + j') (k + k') := by
  simp only [GluingData.torusLattice]; push_cast; ring

theorem torusLattice_zero_zero (g : GluingData) : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]

theorem exists_secondComplexCoord_eq_add_torusLattice {g : GluingData} {x x' : RealFourSpace} (h : IsDeckRelated g x x') : ∃ j k : ℤ, secondComplexCoordinate x' = secondComplexCoordinate x + g.torusLattice j k := by
  obtain ⟨j, k, m, e⟩ := h
  exact ⟨j, k, by simp only [secondComplexCoordinate, e]⟩

theorem apply_zero_eq_of_isDeckRelated {g : GluingData} {x x' : RealFourSpace} (h : IsDeckRelated g x x') : x' 0 = x 0 := by
  obtain ⟨j, k, m, e⟩ := h
  have := congrArg (fun p : ℂ × ℂ => p.1.re) e
  simpa [realFourSpaceToComplexPair] using this

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]

theorem complexPairToRealFourSpace_apply_zero (z w : ℂ) : complexPairToRealFourSpace (z, w) 0 = z.re := by simp [complexPairToRealFourSpace]

theorem contDiff_secondComplexCoord : ContDiff ℝ ∞ (fun x : RealFourSpace => secondComplexCoordinate x) := by
  have e : (fun x : RealFourSpace => secondComplexCoordinate x) = fun x => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
  rw [e]
  have h2 : ContDiff ℝ ∞ (fun x : RealFourSpace => x 2) := by fun_prop
  have h3 : ContDiff ℝ ∞ (fun x : RealFourSpace => x 3) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h2).add ((Complex.ofRealCLM.contDiff.comp h3).mul contDiff_const)

theorem widthParameter_one_and_foldValue_one {a : DeformationData} (sch : ScheduleProperties a) : DeformationData.widthParameter 1 = -1 ∧ a.foldValue 1 = a.deformationTime + 1 ∧ 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs⟩ := sch
  obtain ⟨hy, -, -, -, h46, h56, -⟩ := hs 1
  exact ⟨(h46 (by norm_num)).1, (h56 (by norm_num)).1, hy⟩

theorem contDiffOn_geometricChart_one_and_deck_invariant {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) :
    IsOpen (chartCuspComplement a.constantData.gluing) ∧ ContDiffOn ℝ ∞ (a.pathGeometricChart 1) (chartCuspComplement a.constantData.gluing) ∧
      ∀ x ∈ chartCuspComplement a.constantData.gluing, ∀ x', IsDeckRelated a.constantData.gluing x x' → a.pathGeometricChart 1 x' 0 = a.pathGeometricChart 1 x 0 := by
  have ok := hB.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hk⟩ := ok.constant_bounds
  have hk1 : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth := hB.2.2.2.2.2.1
  obtain ⟨hO, hC, hy⟩ := ok.depth_estimate a.stepFunctions a.constantData.kappa hk1 (by linarith)
  obtain ⟨-, hx⟩ := hy _ (widthParameter_one_and_foldValue_one sch).2.2
  refine ⟨hO, ?_, fun x hx' x' hd => ?_⟩
  · have : ContDiffOn ℝ ∞ (fun x : RealFourSpace => ((a.constantData.widthExponent (DeformationData.widthParameter 1)), x)) (chartCuspComplement a.constantData.gluing) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have h2 : ContDiffOn ℝ ∞ ((fun p : ℝ × RealFourSpace => geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa p.1 p.2) ∘
        (fun x : RealFourSpace => ((a.constantData.widthExponent (DeformationData.widthParameter 1)), x))) (chartCuspComplement a.constantData.gluing) := hC.comp this (fun x hx => ⟨mem_univ _, hx⟩)
    exact h2
  · obtain ⟨-, -, -, -, hsh, -⟩ := hx x hx'
    have e2 : geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter 1)) x' =
        geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter 1)) x + (x' - x) := hsh x' hd
    show geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter 1)) x' 0 =
      geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter 1)) x 0
    rw [e2, PiLp.add_apply, PiLp.sub_apply, apply_zero_eq_of_isDeckRelated hd, sub_self, add_zero]

def heightOfDepth (M t : ℝ) : ℝ := -Real.log (Real.tan (π * t / (2 * M)))

theorem widthAt_neg_one {a : DeformationData} (geo : GeometricProperties a) (x : RealFourSpace) : a.constantData.widthAt (-1) x = a.constantData.fullWidth := by
  obtain ⟨-, -, -, -, -, -, -, -, g9, -⟩ := geo
  exact g9 _ _ (by norm_num)

theorem geometricHeight_neg_one_eq {a : DeformationData} (geo : GeometricProperties a) (x : RealFourSpace) : a.geometricHeight (-1) x = heightOfDepth a.constantData.fullWidth (BubblingData.height x) := by
  unfold DeformationData.geometricHeight heightOfDepth; rw [widthAt_neg_one geo]

theorem geometricHeight_geometricChart_one_of_isDeckRelated {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) {x x' : RealFourSpace}
    (hx : x ∈ chartCuspComplement a.constantData.gluing) (hd : IsDeckRelated a.constantData.gluing x x') : a.geometricHeight (-1) (a.pathGeometricChart 1 x') = a.geometricHeight (-1) (a.pathGeometricChart 1 x) := by
  rw [geometricHeight_neg_one_eq geo, geometricHeight_neg_one_eq geo]
  unfold BubblingData.height
  rw [(contDiffOn_geometricChart_one_and_deck_invariant hB sch).2.2 x hx x' hd]

theorem eq_mul_sub_arctanSinh_heightOfDepth (gd : ArctanSinhProperties) {M t : ℝ} (hM : 0 < M) (ht0 : 0 < t) (ht1 : t < M) :
    t = M * (1 / 2 - TubeModelGeometry.arctanSinh (heightOfDepth M t) / π) := by
  obtain ⟨-, -, -, -, H, -⟩ := gd
  have hu0 : 0 < t / M := div_pos ht0 hM
  have hu1 : t / M < 1 := (div_lt_one hM).2 ht1
  have e := (H (t / M) hu0 hu1).1
  have e2 : π * (t / M) / 2 = π * t / (2 * M) := by field_simp
  rw [e2] at e
  unfold heightOfDepth; rw [e]; field_simp

theorem lt_heightOfDepth (gd : ArctanSinhProperties) {M t h₀ : ℝ} (hM : 0 < M) (ht0 : 0 < t) (ht1 : t < M)
    (hlt : t < M * (1 / 2 - TubeModelGeometry.arctanSinh h₀ / π)) : h₀ < heightOfDepth M t := by
  have mono := gd.2.1
  by_contra hc
  push Not at hc
  have h1 : TubeModelGeometry.arctanSinh (heightOfDepth M t) ≤ TubeModelGeometry.arctanSinh h₀ := mono.monotone hc
  have e := eq_mul_sub_arctanSinh_heightOfDepth gd hM ht0 ht1
  have hp := Real.pi_pos
  have : M * (1 / 2 - TubeModelGeometry.arctanSinh h₀ / π) ≤ M * (1 / 2 - TubeModelGeometry.arctanSinh (heightOfDepth M t) / π) := by
    apply mul_le_mul_of_nonneg_left _ hM.le
    have : TubeModelGeometry.arctanSinh h₀ / π ≥ TubeModelGeometry.arctanSinh (heightOfDepth M t) / π := div_le_div_of_nonneg_right h1 hp.le
    linarith
  linarith

theorem heightOfDepth_sub (gd : ArctanSinhProperties) {M t : ℝ} (hM : 0 < M) (ht0 : 0 < t) (ht1 : t < M) :
    heightOfDepth M (M - t) = -heightOfDepth M t := by
  obtain ⟨-, -, -, -, H, -⟩ := gd
  have hu0 : 0 < t / M := div_pos ht0 hM
  have hu1 : t / M < 1 := (div_lt_one hM).2 ht1
  have e := (H (t / M) hu0 hu1).2.2
  have e1 : π * (1 - t / M) / 2 = π * (M - t) / (2 * M) := by field_simp
  have e2 : π * (t / M) / 2 = π * t / (2 * M) := by field_simp
  rw [e1, e2] at e
  unfold heightOfDepth; rw [e]; ring

theorem contDiffAt_heightOfDepth_comp {M : ℝ} {f : RealFourSpace → ℝ} {x : RealFourSpace} (hM : 0 < M) (hf : ContDiffAt ℝ ∞ f x) (h0 : 0 < f x)
    (h1 : f x < M) : ContDiffAt ℝ ∞ (fun y => heightOfDepth M (f y)) x := by
  have hp := Real.pi_pos
  have hu0 : 0 < π * f x / (2 * M) := by positivity
  have hu1 : π * f x / (2 * M) < π / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hc : Real.cos (π * f x / (2 * M)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hu1⟩).ne'
  have ht : Real.tan (π * f x / (2 * M)) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two hu0 hu1).ne'
  have hg : ContDiffAt ℝ ∞ (fun y => π * f y / (2 * M)) x := (contDiffAt_const.mul hf).div_const _
  have htan : ContDiffAt ℝ ∞ (Real.tan ∘ fun y => π * f y / (2 * M)) x :=
    (Real.contDiffAt_tan.2 hc).comp x hg
  exact (htan.log ht).neg

theorem lt_abs_arsinhTanHalf_of_nonneg (gd : ArctanSinhProperties) {l m t N : ℝ} (hl : 0 < l) (hN : 0 ≤ N) (hm : l * (m + 1) ≤ Real.exp (-N))
    (ht : 0 ≤ t) (h1 : π / l - m - 1 ≤ t) (h2 : t < π / l) : N < |BubblingData.arsinhTanHalf l t| := by
  obtain ⟨-, -, H, H2, -⟩ := gd
  have hp := Real.pi_pos
  have hu1 : l * t / 2 < π / 2 := by
    have : l * t < π := by rw [lt_div_iff₀ hl] at h2; linarith
    linarith
  have hu0 : 0 ≤ l * t / 2 := by positivity
  have hlo : π / 2 - l * (m + 1) / 2 ≤ l * t / 2 := by
    have : π - l * (m + 1) ≤ l * t := by
      have h1' : π / l - (m + 1) ≤ t := by linarith
      have := mul_le_mul_of_nonneg_left h1' hl.le
      rw [mul_sub, mul_div_cancel₀ _ hl.ne'] at this
      linarith
    linarith
  obtain ⟨hgd, -⟩ := H2 (l * t / 2) (by rw [abs_of_nonneg hu0]; exact hu1)
  set n := Real.arsinh (Real.tan (l * t / 2)) with hn
  have hn0 : 0 ≤ n := by
    rw [hn, Real.arsinh_nonneg_iff]
    exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two hu0 hu1.le
  have he := ((H n).2.2.2.2 hn0).1
  rw [hgd] at he
  have hNe : Real.exp (-n) < Real.exp (-N) := by
    have : 0 < Real.exp (-N) := Real.exp_pos _
    linarith
  have : N < n := by have := Real.exp_lt_exp.1 hNe; linarith
  have e : BubblingData.arsinhTanHalf l t = n := rfl
  rw [e, abs_of_nonneg hn0]; exact this

theorem lt_abs_arsinhTanHalf (gd : ArctanSinhProperties) {l m t N : ℝ} (hl : 0 < l) (hN : 0 ≤ N) (hm : l * (m + 1) ≤ Real.exp (-N))
    (h1 : π / l - m - 1 ≤ |t|) (h2 : |t| < π / l) : N < |BubblingData.arsinhTanHalf l t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h1 h2; exact lt_abs_arsinhTanHalf_of_nonneg gd hl hN hm ht h1 h2
  · rw [abs_of_neg ht] at h1 h2
    have := lt_abs_arsinhTanHalf_of_nonneg gd hl hN hm (by linarith) h1 h2
    have e := gd.2.2.2.2.2 l (-t)
    rw [neg_neg] at e
    rw [e, abs_neg]
    exact this

end MonopoleEquations.StripHeightCoordinates
