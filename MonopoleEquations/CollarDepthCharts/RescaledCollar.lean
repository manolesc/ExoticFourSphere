import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RescaledCollar
open MonopoleEquations.BubbleGluing

lemma arctanSinh_neg (n : ℝ) : TubeModelGeometry.arctanSinh (-n) = -TubeModelGeometry.arctanSinh n := by
  simp [TubeModelGeometry.arctanSinh, Real.sinh_neg, Real.arctan_neg]

lemma arctanSinh_strictMono : StrictMono TubeModelGeometry.arctanSinh := Real.arctan_strictMono.comp Real.sinh_strictMono

lemma abs_arctanSinh_le_of_abs_le {n : ℝ} (h : |n| ≤ 12) : |TubeModelGeometry.arctanSinh n| ≤ TubeModelGeometry.arctanSinh 12 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a := arctanSinh_strictMono.monotone h1
  have b := arctanSinh_strictMono.monotone h2
  rw [arctanSinh_neg] at a
  exact abs_le.2 ⟨by linarith, b⟩

lemma invTubeRadius_pos : (0 : ℝ) < TubeModelGeometry.invTubeRadius := by unfold TubeModelGeometry.invTubeRadius; norm_num

lemma abs_invTubeRadius_mul_lt {n : ℝ} (h : |n| < 1) : |TubeModelGeometry.invTubeRadius * n| < 12 := by
  rw [abs_mul, abs_of_pos invTubeRadius_pos]; unfold TubeModelGeometry.invTubeRadius; nlinarith [abs_nonneg n]

lemma mem_cuspComplement_of_mem_cuspComplementBoundedLog {g : GluingData} {z : ℂ} (h : z ∈ g.cuspComplementBoundedLog) : z ∈ g.cuspComplement := h.1

variable {c : ConstantChoice} {g : GluingData} {D : ℝ × ℝ → ℂ} {B : BaseDataFamily} {C : ℝ}

lemma depth_eq_zero_of_abs_lt (hB : BaseGeometry c g D B C) (θ n : ℝ) (hn : |n| < 12) : B.depth (D (θ, n)) = 0 := by
  have hd : B.deformationTime ≤ B.deformationTime := le_refl _
  have hz : D (θ, n) ∈ g.cuspComplement := mem_cuspComplement_of_mem_cuspComplementBoundedLog (hB.collar.mem_cuspComplementBoundedLog θ n hn)
  obtain ⟨hcol, h12⟩ := hB.coord_collar_eq B.deformationTime hd
  have hell := (hB.length_bounds_and_period B.deformationTime hd).1
  refine ((hB.coord_surjOn_strip B.deformationTime hd).2 _ hz ?_).1
  rw [hcol θ n hn]
  have e : (2 * (((TubeModelGeometry.arctanSinh n / B.periodScale B.deformationTime : ℝ) : ℂ) + ((θ + 2 / 3 * TubeModelGeometry.argStep n : ℝ) : ℂ) * Complex.I)).re =
      2 * (TubeModelGeometry.arctanSinh n / B.periodScale B.deformationTime) := by simp
  rw [e]
  have hg := abs_arctanSinh_le_of_abs_le hn.le
  calc |2 * (TubeModelGeometry.arctanSinh n / B.periodScale B.deformationTime)| = 2 * |TubeModelGeometry.arctanSinh n| / B.periodScale B.deformationTime := by
        rw [abs_mul, abs_div, abs_of_pos hell]; norm_num; ring
    _ ≤ 2 * TubeModelGeometry.arctanSinh 12 / B.periodScale B.deformationTime := by gcongr
    _ = TubeModelGeometry.arctanSinh 12 * 2 / B.periodScale B.deformationTime := by ring
    _ ≤ _ := h12

lemma isAdmissibleBaseDepth_depth (hB : BaseGeometry c g D B C) : IsAdmissibleBaseDepth c g B.depth :=
  ⟨hB.isOpen_cuspComplement, hB.mem_sheet_or_mem_latticeDisk, hB.contDiffOn_depth_contDiff_length_coeff.1, fun j k z hz => ⟨(hB.lattice_translate_coord_add 0 j k z hz).1, (hB.lattice_translate_coord_add 0 j k z hz).2.2.2.1⟩,
    hB.depth_eq_zero_of_mem_deckBase, hB.depth_eq_triangularEndDepthSum_of_mem, hB.depth_eq_of_isReflection⟩

lemma exists_scale_eq_inv_depth (hB : BaseGeometry c g D B C) (hA : 1 ≤ c.lengthOffset) (hL : 1000 * c.lengthOffset ≤ g.depth) (hC : C ≤ g.depth) :
    ∃ σ₁ ∈ Icc B.deformationTime (B.deformationTime + 1), B.periodScale σ₁ = g.depth⁻¹ := by
  have hC1 : 1 ≤ C := le_trans hB.threshold_margin_bounds.2.2.1 hB.threshold_margin_bounds.2.2.2
  have hL1 : 1000 ≤ g.depth := by linarith
  have hcont : ContinuousOn B.periodScale (Icc B.deformationTime (B.deformationTime + 1)) := hB.contDiffOn_depth_contDiff_length_coeff.2.1.continuous.continuousOn
  have h1 : B.periodScale (B.deformationTime + 1) ≤ g.depth⁻¹ := by
    rw [hB.antitoneOn_length.2.2]
    apply inv_anti₀ (by positivity)
    exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : g.depth⁻¹ ≤ B.periodScale B.deformationTime := le_trans (inv_anti₀ (by linarith) hC) hB.antitoneOn_length.2.1
  obtain ⟨σ, hσ, he⟩ := intermediate_value_Icc' (show B.deformationTime ≤ B.deformationTime + 1 by linarith) hcont ⟨h1, h2⟩
  exact ⟨σ, hσ, he⟩

def scaleSecondEquiv : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1, TubeModelGeometry.invTubeRadius * p.2)
  invFun p := (p.1, p.2 / TubeModelGeometry.invTubeRadius)
  left_inv p := by simp [mul_div_cancel_left₀ _ invTubeRadius_pos.ne']
  right_inv p := by simp [mul_div_cancel₀ _ invTubeRadius_pos.ne']

def scaleSecondDiffeomorph : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toEquiv := scaleSecondEquiv
  contMDiff_toFun := by
    have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, TubeModelGeometry.invTubeRadius * p.2)) := by fun_prop
    exact this.contMDiff
  contMDiff_invFun := by
    have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, p.2 / TubeModelGeometry.invTubeRadius)) := by fun_prop
    exact this.contMDiff

end MonopoleEquations.RescaledCollar

namespace MonopoleEquations.RescaledCollar
open MonopoleEquations.BubbleGluing
variable {c : ConstantChoice} {g : GluingData} {D : ℝ × ℝ → ℂ} {B : BaseDataFamily} {C : ℝ}

def rescaledCollar [Fact CollarHeightSpec] (hB : BaseGeometry c g D B C) (hA : 1 ≤ c.lengthOffset) (hL : 1000 * c.lengthOffset ≤ g.depth) : FixedCurveCollar g where
  collarMap p := D (p.1, TubeModelGeometry.invTubeRadius * p.2)
  heightFunction h := collarHeight c g.depth (TubeModelGeometry.invTubeRadius * h)
  isLocalDiffeomorphAt θ n hn := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ scaleSecondDiffeomorph (θ, n) := scaleSecondDiffeomorph.isLocalDiffeomorph _
    have h2 := hB.collar.isLocalDiffeomorphAt θ (TubeModelGeometry.invTubeRadius * n) (abs_invTubeRadius_mul_lt hn)
    exact h1.comp (hg := h2)
  map_add_two_pi θ n hn := hB.collar.periodic θ (TubeModelGeometry.invTubeRadius * n) (abs_invTubeRadius_mul_lt hn)
  eq_of_collarMap_eq_add_torusLattice θ n θ' n' j k hn hn' h := by
    obtain ⟨e, m⟩ := hB.collar.eq_of_eq_add_torusLattice θ (TubeModelGeometry.invTubeRadius * n) θ' (TubeModelGeometry.invTubeRadius * n') j k (abs_invTubeRadius_mul_lt hn) (abs_invTubeRadius_mul_lt hn') h
    exact ⟨mul_left_cancel₀ invTubeRadius_pos.ne' e, m⟩
  reflection_map_neg θ n hn := by
    have := hB.collar.isReflection_neg θ (TubeModelGeometry.invTubeRadius * n) (abs_invTubeRadius_mul_lt hn)
    show g.IsReflection (D (θ, TubeModelGeometry.invTubeRadius * n)) (D (θ, TubeModelGeometry.invTubeRadius * -n))
    rw [mul_neg]; exact this
  map_mem_awayFromCusps θ n hn := mem_cuspComplement_of_mem_cuspComplementBoundedLog (hB.collar.mem_cuspComplementBoundedLog θ _ (abs_invTubeRadius_mul_lt hn))
  strictMono_im_map_zero := by
    show StrictMono fun θ => (D (θ, TubeModelGeometry.invTubeRadius * 0)).im
    simp only [mul_zero]; exact hB.collar.strictMono_im
  areaTwist_pos_of_pos θ n h0 h1 := by
    have hp := mul_pos invTubeRadius_pos h0
    have := abs_invTubeRadius_mul_lt (n := n) (by rw [abs_of_pos h0]; exact h1)
    rw [abs_of_pos hp] at this
    exact hB.collar.side_pos θ (TubeModelGeometry.invTubeRadius * n) hp this
  contDiffOn_height := by
    have := ((Fact.out : CollarHeightSpec) c g.depth hA hL).1
    exact (this.comp (contDiff_const.mul contDiff_id)).contDiffOn
  deriv_height_pos h _ := by
    have hH := (Fact.out : CollarHeightSpec) c g.depth hA hL
    have e : deriv (fun h => collarHeight c g.depth (TubeModelGeometry.invTubeRadius * h)) h = TubeModelGeometry.invTubeRadius * deriv (collarHeight c g.depth) (TubeModelGeometry.invTubeRadius * h) := by
      rw [← smul_eq_mul]; exact deriv_comp_mul_left TubeModelGeometry.invTubeRadius (collarHeight c g.depth) h
    show 0 < deriv (fun h => collarHeight c g.depth (TubeModelGeometry.invTubeRadius * h)) h
    rw [e]; exact mul_pos invTubeRadius_pos (hH.2.1 _).1
  height_neg h := by
    have hH := (Fact.out : CollarHeightSpec) c g.depth hA hL
    show collarHeight c g.depth (TubeModelGeometry.invTubeRadius * -h) = -collarHeight c g.depth (TubeModelGeometry.invTubeRadius * h)
    rw [mul_neg]; exact (hH.2.1 _).2.1
  abs_height_lt_heightUnit h hh := by
    have hH := (Fact.out : CollarHeightSpec) c g.depth hA hL
    have := (hH.2.1 h).2.2.1 hh
    unfold GluingData.heightUnit; exact this

lemma abs_lt_twelve_of_abs_lt_eleven {n : ℝ} (h : |n| < 11) : |n| < 12 := by linarith

def extendedCollarOfBaseGeometry [Fact CollarHeightSpec] (hB : BaseGeometry c g D B C) (hA : 1 ≤ c.lengthOffset) (hL : 1000 * c.lengthOffset ≤ g.depth) : ExtendedCollar g where
  collar := rescaledCollar hB hA hL
  collarMap := D
  heightFunction := collarHeight c g.depth
  collar_collarMap_eq _ _ _ := rfl
  collar_heightFunction_eq _ _ := rfl
  isLocalDiffeomorphAt_collarMap θ n hn := hB.collar.isLocalDiffeomorphAt θ n (abs_lt_twelve_of_abs_lt_eleven hn)
  collarMap_add_two_pi θ n hn := hB.collar.periodic θ n (abs_lt_twelve_of_abs_lt_eleven hn)
  eq_of_collarMap_eq_add_torusLattice θ n θ' n' j k hn hn' h := hB.collar.eq_of_eq_add_torusLattice θ n θ' n' j k (abs_lt_twelve_of_abs_lt_eleven hn) (abs_lt_twelve_of_abs_lt_eleven hn') h
  isReflection_collarMap_neg θ n hn := hB.collar.isReflection_neg θ n (abs_lt_twelve_of_abs_lt_eleven hn)
  contDiffOn_heightFunction := ((Fact.out : CollarHeightSpec) c g.depth hA hL).1.contDiffOn
  deriv_heightFunction_pos h _ := (((Fact.out : CollarHeightSpec) c g.depth hA hL).2.1 h).1
  heightFunction_neg h := (((Fact.out : CollarHeightSpec) c g.depth hA hL).2.1 h).2.1

end MonopoleEquations.RescaledCollar

namespace MonopoleEquations.BubbleGluing

theorem existsWideCollar_of_collarHeightSpec [Fact CollarHeightSpec] : ExistsWideCollar := by
  intro c g D B C hA hL hB hC
  refine ⟨RescaledCollar.isAdmissibleBaseDepth_depth hB, ⟨RescaledCollar.extendedCollarOfBaseGeometry hB hA hL, rfl, rfl, fun θ n hn => ?_⟩, RescaledCollar.exists_scale_eq_inv_depth hB hA hL hC⟩
  exact ⟨hB.collar.mem_cuspComplementBoundedLog θ n (RescaledCollar.abs_lt_twelve_of_abs_lt_eleven hn), RescaledCollar.depth_eq_zero_of_abs_lt hB θ n (RescaledCollar.abs_lt_twelve_of_abs_lt_eleven hn)⟩

instance instFactExtendedCollarExists [Fact CollarHeightSpec] : Fact ExistsWideCollar := ⟨existsWideCollar_of_collarHeightSpec⟩

end MonopoleEquations.BubbleGluing
