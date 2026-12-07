import MonopoleEquations.LinearizationLimits.MollifiedCutoffConvergence
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace MollifiedCutoffConvergence

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem jetNormSq_zero (f : RealFourSpace → W) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem exists_eventually_integralJetNormSq_smul_le [hJ : Fact LocalJetEstimates] {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → W} {K1 V : Set RealFourSpace}
    (hK1 : IsCompact K1) (hV : IsOpen V) (hK1V : K1 ⊆ V) {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hfV : ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) V) {C2 : ℝ} (hC2 : ∀ᶠ n in l, integralJetNormSq K1 1 (f n) ≤ C2) :
    ∃ B, ∀ᶠ n in l, integralJetNormSq K1 1 (fun x => χ x • f n x) ≤ B := by
  obtain ⟨Cj, hCj⟩ := (hJ.out W W W K1 V 1 hK1 hV hK1V).1
    (fun y => χ y • ContinuousLinearMap.id ℝ W) (hχ.smul contDiff_const).contDiffOn
  refine ⟨max Cj 0 * C2, ?_⟩
  filter_upwards [hfV, hC2] with n hn hn2
  have hcont := ((hJ.out W W W K1 V 1 hK1 hV hK1V).2.2.2.2 (f n) (f n) hn hn).1
  have hgV : ContDiffOn ℝ ∞ (fun x => χ x • f n x) V := hχ.contDiffOn.smul hn
  have hcg := ((hJ.out W W W K1 V 1 hK1 hV hK1V).2.2.2.2 _ _ hgV hgV).1
  have heq : (fun y => (χ y • ContinuousLinearMap.id ℝ W) (f n y)) = fun x => χ x • f n x := by
    funext y; simp
  calc integralJetNormSq K1 1 (fun x => χ x • f n x) ≤ ∫ x in K1, max Cj 0 * jetNormSq 1 (f n) x := by
        unfold integralJetNormSq
        refine setIntegral_mono_on ((hcg.mono hK1V).integrableOn_compact hK1)
          (((hcont.mono hK1V).integrableOn_compact hK1).const_mul _) hK1.measurableSet
          (fun x hx => ?_)
        have := hCj (f n) hn x hx
        rw [heq] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormSq_nonneg _ _ _))
    _ = max Cj 0 * integralJetNormSq K1 1 (f n) := by unfold integralJetNormSq; rw [integral_const_mul]
    _ ≤ max Cj 0 * C2 := mul_le_mul_of_nonneg_left hn2 (le_max_right _ _)

end MollifiedCutoffConvergence

open MollifiedCutoffConvergence in
theorem locallyNullOfBoundedWeaklyNull_of_jetEstimates [hC : Fact MollifierConvolutionEstimates] [hJ : Fact LocalJetEstimates] : LocallyNullOfBoundedWeaklyNull := by
  intro W _ _ _ ι l U f hU hsm hbd hw K hKU hK
  obtain ⟨K1, hK1, hKK1, hK1U⟩ := exists_compact_between hK hU hKU
  obtain ⟨V, hV, hK1V, hfV⟩ := exists_isOpen_superset_eventually_contDiffOn hsm hK1 hK1U
  obtain ⟨χ, hχ, hχ1, hχK1⟩ := exists_smooth_cutoff hK hK1 hKK1
  have hχc : HasCompactSupport χ := hK1.of_isClosed_subset (isClosed_tsupport χ) hχK1
  obtain ⟨C2, hC2⟩ := hbd K1 hK1U hK1
  obtain ⟨B, hB⟩ := exists_eventually_integralJetNormSq_smul_le hK1 hV hK1V hχ hfV hC2
  set g : ι → RealFourSpace → W := fun n x => χ x • f n x with hgdef
  obtain ⟨ρ, hρ⟩ := exists_isMollifierProfile
  obtain ⟨c1, -, -, ⟨C3, c4⟩, -⟩ := hC.out W ρ K1 hρ hK1
  have hgs : ∀ᶠ n in l, ContDiff ℝ ∞ (g n) :=
    hfV.mono fun n hn => contDiff_smul_of_tsupport_subset hχ hV (hχK1.trans hK1V) hn
  have hgt : ∀ n, tsupport (g n) ⊆ K1 := fun n => (tsupport_smul_subset_left _ _).trans hχK1
  have hgc : ∀ n, HasCompactSupport (g n) := fun n =>
    hK1.of_isClosed_subset (isClosed_tsupport _) (hgt n)
  set c0 := ∫ x in K1, (1 : ℝ) with hc0
  have hM : ∀ᶠ n in l, ∫ y, ‖g n y‖ ≤ c0 + B := by
    filter_upwards [hgs, hB] with n hn hBn
    have hzero : ∀ y ∉ K1, ‖g n y‖ = 0 := fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hgt n h)), norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hI2 : IntegrableOn (fun y => ‖g n y‖ ^ 2) K1 := (integrable_norm_sq_of_hasCompactSupport hn.continuous (hgc n)).integrableOn
    have hI1 : IntegrableOn (fun _ => (1 : ℝ)) K1 := continuousOn_const.integrableOn_compact hK1
    have h01 := ((hJ.out W W W K1 univ 0 hK1 isOpen_univ (subset_univ _)).2.2.2.2 (g n) (g n)
      hn.contDiffOn hn.contDiffOn).2.2.2.2
    have h0 : integralJetNormSq K1 0 (g n) = ∫ y in K1, ‖g n y‖ ^ 2 := by simp only [integralJetNormSq, jetNormSq_zero]
    calc ∫ y in K1, ‖g n y‖ ≤ ∫ y in K1, (1 + ‖g n y‖ ^ 2) := by
          refine setIntegral_mono_on
            ((hn.continuous.norm.integrable_of_hasCompactSupport (hgc n).norm).integrableOn)
            (hI1.add hI2) hK1.measurableSet (fun y _ => ?_)
          nlinarith [sq_nonneg (‖g n y‖ - 1)]
      _ = c0 + ∫ y in K1, ‖g n y‖ ^ 2 := integral_add hI1 hI2
      _ ≤ c0 + B := by linarith
  have hpt : ∀ (j : ℕ) x, Tendsto (fun n => convolve (rescaledMollifier ρ j) (g n) x) l (𝓝 0) := fun j x =>
    tendsto_convolve_cutoff_smul_nhds_zero hw hχ hχc (hχK1.trans hK1U) (contDiff_rescaledMollifier hρ j) (hgs.mono fun n hn => hn.continuous) x
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (setIntegral_nonneg hK.measurableSet fun x _ => by positivity), fun ε hε => ?_⟩
  have ht : Tendsto (fun j : ℕ => 2 * (max C3 0 * max B 0) * (1 / ((j : ℝ) + 1)) ^ 2) atTop
      (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (2 * (max C3 0 * max B 0))
    simpa using this
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  set L := cthickening (1 / ((j : ℝ) + 1)) K1 with hLdef
  have hL : IsCompact L := hK1.cthickening
  set cL := ∫ x in L, (1 : ℝ) with hcLdef
  have hcL : 0 ≤ cL := setIntegral_nonneg hL.measurableSet (fun _ _ => zero_le_one)
  set δ := min 1 (ε / (4 * (cL + 1))) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (4 * (cL + 1)) := min_le_right _ _
  have hUn := eventually_forall_norm_convolve_le (contDiff_rescaledMollifier hρ j).continuous (hasCompactSupport_rescaledMollifier hρ j) (M := c0 + B) (g := g)
    (by filter_upwards [hgs, hM] with n hn hMn; exact ⟨hn.continuous, hgc n, hMn⟩)
    (fun x => hpt j x) hL hδ
  filter_upwards [hgs, hB, hUn] with n hn hBn hUn
  set h := convolve (rescaledMollifier ρ j) (g n) with hhdef
  obtain ⟨hhs, hhL⟩ := c1 j (g n) hn (hgt n)
  have hhc : HasCompactSupport h := hL.of_isClosed_subset (isClosed_tsupport _) hhL
  have hI1 : Integrable (fun x => ‖h x - g n x‖ ^ 2) :=
    integrable_norm_sq_of_hasCompactSupport (h := fun x => h x - g n x) (hhs.continuous.sub hn.continuous) (hhc.sub (hgc n))
  have hI2 : Integrable (fun x => ‖h x‖ ^ 2) := integrable_norm_sq_of_hasCompactSupport hhs.continuous hhc
  have E1 : ∫ x in K, ‖f n x‖ ^ 2 ≤ 2 * (∫ x, ‖h x - g n x‖ ^ 2) + 2 * ∫ x, ‖h x‖ ^ 2 := by
    calc ∫ x in K, ‖f n x‖ ^ 2 = ∫ x in K, ‖g n x‖ ^ 2 :=
          setIntegral_congr_fun hK.measurableSet (fun x hx => by simp [hgdef, hχ1 x hx])
      _ ≤ ∫ x, ‖g n x‖ ^ 2 := setIntegral_le_integral (integrable_norm_sq_of_hasCompactSupport hn.continuous (hgc n))
          (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)
      _ ≤ ∫ x, (2 * ‖h x - g n x‖ ^ 2 + 2 * ‖h x‖ ^ 2) := by
          refine integral_mono (integrable_norm_sq_of_hasCompactSupport hn.continuous (hgc n)) ((hI1.const_mul 2).add
            (hI2.const_mul 2)) (fun x => ?_)
          have h1 := norm_sub_le (h x) (h x - g n x)
          rw [sub_sub_cancel] at h1
          nlinarith [norm_nonneg (g n x), norm_nonneg (h x), norm_nonneg (h x - g n x),
            sq_nonneg (‖h x - g n x‖ - ‖h x‖)]
      _ = 2 * (∫ x, ‖h x - g n x‖ ^ 2) + 2 * ∫ x, ‖h x‖ ^ 2 := by
          have := integral_add (hI1.const_mul 2) (hI2.const_mul 2)
          rw [integral_const_mul, integral_const_mul] at this
          exact this
  have E2 : ∫ x, ‖h x - g n x‖ ^ 2 ≤ max C3 0 * max B 0 * (1 / ((j : ℝ) + 1)) ^ 2 := by
    have c4' := c4 j (g n) hn (hgt n)
    have hfn0 : integralJetNormSq univ 0 (h - g n) = ∫ x, ‖h x - g n x‖ ^ 2 := by
      simp only [integralJetNormSq, jetNormSq_zero, Measure.restrict_univ, Pi.sub_apply]
    have hnn : 0 ≤ integralJetNormSq K1 1 (g n) :=
      setIntegral_nonneg hK1.measurableSet (fun x _ => jetNormSq_nonneg _ _ _)
    rw [← hfn0]
    calc integralJetNormSq univ 0 (h - g n) ≤ C3 / ((j : ℝ) + 1) ^ 2 * integralJetNormSq K1 1 (g n) := c4'
      _ ≤ max C3 0 / ((j : ℝ) + 1) ^ 2 * integralJetNormSq K1 1 (g n) :=
          mul_le_mul_of_nonneg_right (by gcongr; exact le_max_left _ _) hnn
      _ ≤ max C3 0 / ((j : ℝ) + 1) ^ 2 * max B 0 :=
          mul_le_mul_of_nonneg_left (hBn.trans (le_max_left _ _))
            (div_nonneg (le_max_right _ _) (by positivity))
      _ = max C3 0 * max B 0 * (1 / ((j : ℝ) + 1)) ^ 2 := by rw [div_pow, one_pow]; ring
  have E3 : ∫ x, ‖h x‖ ^ 2 ≤ δ ^ 2 * cL := by
    have hz : ∀ x ∉ L, ‖h x‖ ^ 2 = 0 := fun x hx => by
      rw [show h x = 0 from image_eq_zero_of_notMem_tsupport (fun h' => hx (hhL h')), norm_zero]
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc ∫ x in L, ‖h x‖ ^ 2 ≤ ∫ x in L, δ ^ 2 :=
          setIntegral_mono_on hI2.integrableOn (continuousOn_const.integrableOn_compact hL)
            hL.measurableSet (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hUn x hx) 2)
      _ = ∫ x in L, δ ^ 2 * (1 : ℝ) := by simp
      _ = δ ^ 2 * cL := integral_const_mul _ _
  have E4' : δ ^ 2 * cL < ε / 4 := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : ε / (4 * (cL + 1)) * cL < ε / 4 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc δ ^ 2 * cL ≤ δ * cL := mul_le_mul_of_nonneg_right h1 hcL
      _ ≤ ε / (4 * (cL + 1)) * cL := mul_le_mul_of_nonneg_right hδ2 hcL
      _ < ε / 4 := h2
  have hj' : 2 * (max C3 0 * max B 0) * (1 / ((j : ℝ) + 1)) ^ 2 < ε / 2 := hj
  show ∫ x in K, ‖f n x‖ ^ 2 < ε
  linarith

instance instFactWeakLimitVanishing [Fact MollifierConvolutionEstimates] [Fact LocalJetEstimates] : Fact LocallyNullOfBoundedWeaklyNull :=
  ⟨locallyNullOfBoundedWeaklyNull_of_jetEstimates⟩

end MonopoleEquations
