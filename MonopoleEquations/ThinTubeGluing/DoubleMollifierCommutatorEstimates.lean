import MonopoleEquations.ThinTubeGluing.MollifierJetEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace MollifierEllipticRegularity
open JetNormCompactness

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

structure CompactSmoothCoefficients (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') : Prop where
  contDiff_firstOrder : ContDiff ℝ ∞ a
  hasCompactSupport_firstOrder : HasCompactSupport a
  contDiff_zerothOrder : ContDiff ℝ ∞ b
  hasCompactSupport_zerothOrder : HasCompactSupport b

def doubleMollify (ρ : RealFourSpace → ℝ) (n : ℕ) (u : RealFourSpace → W) : RealFourSpace → W := mollify ρ n (mollify ρ n u)

variable {ρ : RealFourSpace → ℝ} {K : Set RealFourSpace} {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'}

theorem IsSmoothSupportedIn.isSmoothSupportedIn_doubleMollify (hρ : IsMollifierProfile ρ) (n : ℕ) {u : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) :
    IsSmoothSupportedIn (cthickening 1 (cthickening 1 K)) (doubleMollify ρ n u) := (hu.isSmoothSupportedIn_mollify hρ n).isSmoothSupportedIn_mollify hρ n

theorem doubleMollify_sub (hρ : IsMollifierProfile ρ) (n : ℕ) {u v : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (hv : IsSmoothSupportedIn K v) :
    doubleMollify ρ n (u - v) = doubleMollify ρ n u - doubleMollify ρ n v := by
  unfold doubleMollify
  rw [mollify_sub hρ n hu.contDiff hv.contDiff, mollify_sub hρ n (hu.isSmoothSupportedIn_mollify hρ n).contDiff (hv.isSmoothSupportedIn_mollify hρ n).contDiff]

theorem exists_integralJetNormSq_doubleMollify_le (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ n (u : RealFourSpace → W), IsSmoothSupportedIn K u → integralJetNormSq univ k (doubleMollify ρ n u) ≤ C * integralJetNormSq univ k u := by
  obtain ⟨C1, h1, H1⟩ := exists_integralJetNormSq_mollify_le (W := W) hρ hK k
  obtain ⟨C2, h2, H2⟩ := exists_integralJetNormSq_mollify_le (W := W) hρ (hK.cthickening (r := 1)) k
  refine ⟨C2 * C1, by positivity, fun n u hu => (H2 n _ (hu.isSmoothSupportedIn_mollify hρ n)).trans ?_⟩
  rw [mul_assoc]; gcongr; exact H1 n u hu

theorem exists_integralJetNormSq_doubleMollify_le_order_zero (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (n k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : RealFourSpace → W), IsSmoothSupportedIn K u → integralJetNormSq univ k (doubleMollify ρ n u) ≤ C * integralJetNormSq univ 0 u := by
  obtain ⟨C1, h1, H1⟩ := exists_integralJetNormSq_mollify_le (W := W) hρ hK 0
  obtain ⟨C2, h2, H2⟩ := exists_integralJetNormSq_mollify_le_order_zero (W := W) hρ (hK.cthickening (r := 1)) n k
  refine ⟨C2 * C1, by positivity, fun u hu => (H2 _ (hu.isSmoothSupportedIn_mollify hρ n)).trans ?_⟩
  rw [mul_assoc]; gcongr; exact H1 n u hu

theorem exists_integralJetNormSq_doubleMollify_sub_self_le (hρ : IsMollifierProfile ρ) (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ n (u : RealFourSpace → W), IsSmoothSupportedIn K u →
      integralJetNormSq univ 0 (doubleMollify ρ n u - u) ≤ 1 / ((n : ℝ) + 1) ^ 2 * (C * integralJetNormSq univ 1 u) := by
  have hK1 := hK.cthickening (r := 1)
  obtain ⟨C0, h0, H0⟩ := exists_integralJetNormSq_mollify_le (W := W) hρ hK 1
  obtain ⟨C1, h1, H1⟩ := exists_integralJetNormSq_mollify_sub_self_le (W := W) hρ hK
  obtain ⟨C2, h2, H2⟩ := exists_integralJetNormSq_mollify_sub_self_le (W := W) hρ hK1
  refine ⟨2 * C2 * C0 + 2 * C1, by positivity, fun n u hu => ?_⟩
  have hv := hu.isSmoothSupportedIn_mollify hρ n
  have s1 : K ⊆ cthickening 1 K := self_subset_cthickening _
  have s2 : cthickening 1 K ⊆ cthickening 1 (cthickening 1 K) := self_subset_cthickening _
  have := IsSmoothSupportedIn.integralJetNormSq_add_le (hK1.cthickening (r := 1)) 0 ((hu.isSmoothSupportedIn_doubleMollify hρ n).sub (hv.mono s2))
    ((hv.sub (hu.mono s1)).mono s2)
  rw [sub_add_sub_cancel] at this
  have e1 := H1 n u hu
  have e2 := H2 n _ hv
  have e0 := H0 n u hu
  have ht : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
  have e3 : 1 / ((n : ℝ) + 1) ^ 2 * (C2 * integralJetNormSq univ 1 (mollify ρ n u)) ≤
      1 / ((n : ℝ) + 1) ^ 2 * (C2 * (C0 * integralJetNormSq univ 1 u)) := by gcongr
  change integralJetNormSq univ 0 (doubleMollify ρ n u - mollify ρ n u) ≤ _ at e2
  nlinarith

theorem exists_integralJetNormSq_commutator_doubleMollify_le (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (k : ℕ) (hc : CompactSmoothCoefficients a b) :
    ∃ C, 0 ≤ C ∧ ∀ n (u : RealFourSpace → W), IsSmoothSupportedIn K u →
      integralJetNormSq univ k (firstOrderOp a b (doubleMollify ρ n u) - doubleMollify ρ n (firstOrderOp a b u)) ≤ C * integralJetNormSq univ k u := by
  have hK1 := hK.cthickening (r := 1)
  obtain ⟨C0, h0, H0⟩ := exists_integralJetNormSq_mollify_le (W := W) hρ hK k
  obtain ⟨C1, h1, H1⟩ := exists_integralJetNormSq_commutator_mollify_le hρ hK k hc.contDiff_firstOrder hc.hasCompactSupport_firstOrder hc.contDiff_zerothOrder hc.hasCompactSupport_zerothOrder
  obtain ⟨C2, h2, H2⟩ := exists_integralJetNormSq_commutator_mollify_le hρ hK1 k hc.contDiff_firstOrder hc.hasCompactSupport_firstOrder hc.contDiff_zerothOrder hc.hasCompactSupport_zerothOrder
  obtain ⟨C3, h3, H3⟩ := exists_integralJetNormSq_mollify_le (W := W') hρ hK1 k
  refine ⟨2 * C2 * C0 + 2 * C3 * C1, by positivity, fun n u hu => ?_⟩
  have hv := hu.isSmoothSupportedIn_mollify hρ n
  have hTv := hv.isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder
  have hw := (hu.isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder).isSmoothSupportedIn_mollify hρ n
  have := IsSmoothSupportedIn.integralJetNormSq_add_le (hK1.cthickening (r := 1)) k (((hu.isSmoothSupportedIn_doubleMollify hρ n).isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder).sub (hTv.isSmoothSupportedIn_mollify hρ n))
    ((hTv.isSmoothSupportedIn_mollify hρ n).sub (hw.isSmoothSupportedIn_mollify hρ n))
  rw [sub_add_sub_cancel, ← mollify_sub hρ n hTv.contDiff hw.contDiff] at this
  have e3 := H3 n _ (hTv.sub hw)
  have e2 := H2 n _ hv
  have e1 := mul_le_mul_of_nonneg_left (H1 n u hu) h3
  have e0 := mul_le_mul_of_nonneg_left (H0 n u hu) h2
  change integralJetNormSq univ k (firstOrderOp a b (doubleMollify ρ n u) - doubleMollify ρ n (firstOrderOp a b u)) ≤ _ at this
  change integralJetNormSq univ k (firstOrderOp a b (doubleMollify ρ n u) - _) ≤ _ at e2
  nlinarith

theorem exists_integralJetNormSq_doubleMollify_firstOrderOp_le (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (n k : ℕ) (hc : CompactSmoothCoefficients a b) :
    ∃ C, 0 ≤ C ∧ ∀ (u : RealFourSpace → W), IsSmoothSupportedIn K u → integralJetNormSq univ k (doubleMollify ρ n (firstOrderOp a b u)) ≤ C * integralJetNormSq univ 0 u := by
  have hK1 := hK.cthickening (r := 1)
  obtain ⟨C0, h0, H0⟩ := exists_integralJetNormSq_mollify_le_order_zero (W := W) hρ hK n 1
  obtain ⟨C1, h1, H1⟩ := exists_integralJetNormSq_commutator_mollify_le hρ hK 0 hc.contDiff_firstOrder hc.hasCompactSupport_firstOrder hc.contDiff_zerothOrder hc.hasCompactSupport_zerothOrder
  obtain ⟨C2, h2, H2⟩ := exists_integralJetNormSq_firstOrderOp_le hK1 0 hc.contDiff_firstOrder hc.contDiff_zerothOrder
  obtain ⟨C3, h3, H3⟩ := exists_integralJetNormSq_mollify_le_order_zero (W := W') hρ hK1 n k
  refine ⟨C3 * (2 * (C2 * C0) + 2 * C1), by positivity, fun u hu => ?_⟩
  have hv := hu.isSmoothSupportedIn_mollify hρ n
  have hTv := hv.isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder
  have hw := (hu.isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder).isSmoothSupportedIn_mollify hρ n
  have := IsSmoothSupportedIn.integralJetNormSq_sub_le hK1 0 hTv (hTv.sub hw)
  rw [sub_sub_cancel] at this
  have e2 := H2 _ hv.contDiff
  rw [hv.integralJetNormSq_eq_univ, hTv.integralJetNormSq_eq_univ] at e2
  have e1 := H1 n u hu
  have e0 := mul_le_mul_of_nonneg_left (H0 u hu) h2
  refine (H3 _ hw).trans ?_
  rw [mul_assoc]; gcongr
  simp only [zero_add] at e2
  nlinarith

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem exists_smul_commutator_firstOrderOp_eq_apply (ha : ContDiff ℝ ∞ a) {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃ c : RealFourSpace → W →L[ℝ] W', ContDiff ℝ ∞ c ∧ ∀ w : RealFourSpace → W, ContDiff ℝ ∞ w →
      (fun y => χ y • firstOrderOp a b w y) - firstOrderOp a b (fun y => χ y • w y) = fun y => c y (w y) := by
  refine ⟨fun x => -((a x).comp (ContinuousLinearMap.smulRightL ℝ RealFourSpace W (fderiv ℝ χ x))), ?_, ?_⟩
  · exact (ha.clm_comp ((ContinuousLinearMap.smulRightL ℝ RealFourSpace W).contDiff.comp
      (hχ.fderiv_right FirstOrderOperatorEstimate.infty_add_one_le))).neg
  · intro w hw
    funext x
    simp only [firstOrderOp, Pi.sub_apply]
    rw [show (fun y => χ y • w y) = χ • w from rfl,
      fderiv_smul (hχ.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    simp

theorem exists_integralJetNormSq_doubleMollify_smul_firstOrderOp_le (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (hc : CompactSmoothCoefficients a b) {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ K) (n k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ F h : RealFourSpace → W, ContDiff ℝ ∞ F → ContDiff ℝ ∞ h →
      integralJetNormSq univ k (doubleMollify ρ n (fun y => χ y • firstOrderOp a b h y)) ≤
        C * (integralJetNormSq K 0 (firstOrderOp a b F) + integralJetNormSq K 0 (h - F)) := by
  obtain ⟨c, hcc, Hc⟩ := exists_smul_commutator_firstOrderOp_eq_apply (b := b) hc.contDiff_firstOrder hχ
  obtain ⟨C1, h1, H1⟩ := exists_integralJetNormSq_doubleMollify_firstOrderOp_le hρ hK n k hc
  obtain ⟨C2, h2, H2⟩ := exists_integralJetNormSq_doubleMollify_le_order_zero (W := W') hρ hK n k
  obtain ⟨C3, h3, H3⟩ := exists_integralJetNormSq_smul_le (W := W) hK 0 hχ
  obtain ⟨C4, h4, H4⟩ := exists_integralJetNormSq_smul_le (W := W') hK 0 hχ
  obtain ⟨C5, h5, H5⟩ := exists_integralJetNormSq_clm_apply_le hK 0 hcc
  refine ⟨2 * C1 * C3 + 2 * C2 * (2 * C5 + 2 * C4), by positivity, fun F h hF hh => ?_⟩
  have hd : ContDiff ℝ ∞ (h - F) := hh.sub hF
  set d := h - F with hd'
  have s1 : IsSmoothSupportedIn K (fun y => χ y • d y) := IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs hd
  have s2 := s1.isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder
  have s3 : IsSmoothSupportedIn K (fun y => c y (d y)) := Hc d hd ▸ (IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs (contDiff_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder hd)).sub s2
  have s4 : IsSmoothSupportedIn K (fun y => χ y • firstOrderOp a b F y) := IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs (contDiff_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder hF)
  have s5 : IsSmoothSupportedIn K (fun y => χ y • firstOrderOp a b h y) := IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs (contDiff_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder hh)
  have id1 : (fun y => χ y • firstOrderOp a b h y) - firstOrderOp a b (fun y => χ y • d y) =
      (fun y => c y (d y)) + fun y => χ y • firstOrderOp a b F y := by
    rw [← Hc d hd, hd', firstOrderOp_sub a b hh hF]
    funext y; simp only [Pi.sub_apply, Pi.add_apply, smul_sub]; abel
  have t := IsSmoothSupportedIn.integralJetNormSq_add_le ((hK.cthickening (r := 1)).cthickening (r := 1)) k
    ((s5.isSmoothSupportedIn_doubleMollify hρ n).sub (s2.isSmoothSupportedIn_doubleMollify hρ n)) (s2.isSmoothSupportedIn_doubleMollify hρ n)
  rw [sub_add_cancel, ← doubleMollify_sub hρ n s5 s2, id1] at t
  have e1 := H1 _ s1
  have e2 := H2 _ (s3.add s4)
  have e3 := IsSmoothSupportedIn.integralJetNormSq_add_le hK 0 s3 s4
  rw [← s1.integralJetNormSq_eq_univ] at e1
  rw [← s3.integralJetNormSq_eq_univ, ← s4.integralJetNormSq_eq_univ] at e3
  have e4 := mul_le_mul_of_nonneg_left (H3 d hd) h1
  have e5 := H4 _ (contDiff_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder hF)
  have e6 := H5 d hd
  have p1 := integralJetNormSq_nonneg K 0 d
  have p2 := integralJetNormSq_nonneg K 0 (firstOrderOp a b F)
  have e7 : C2 * integralJetNormSq univ 0 ((fun y => c y (d y)) + fun y => χ y • firstOrderOp a b F y) ≤
      C2 * ((2 * C5 + 2 * C4) * (integralJetNormSq K 0 (firstOrderOp a b F) + integralJetNormSq K 0 d)) := by
    gcongr; nlinarith [mul_nonneg h5 p2, mul_nonneg h4 p1]
  nlinarith [mul_nonneg (mul_nonneg h1 h3) p2]

theorem exists_integralJetNormSq_firstOrderOp_doubleMollify_smul_le (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (hc : CompactSmoothCoefficients a b) {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ K) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ n, ∃ C', 0 ≤ C' ∧ ∀ F h : RealFourSpace → W,
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ h → integralJetNormSq univ k (firstOrderOp a b (doubleMollify ρ n (fun y => χ y • h y))) ≤
        C * integralJetNormSq K k h + C' * (integralJetNormSq K 0 (firstOrderOp a b F) + integralJetNormSq K 0 (h - F)) := by
  have hK2 := (hK.cthickening (r := 1)).cthickening (r := 1)
  obtain ⟨c, hcc, Hc⟩ := exists_smul_commutator_firstOrderOp_eq_apply (b := b) hc.contDiff_firstOrder hχ
  obtain ⟨C1, h1, H1⟩ := exists_integralJetNormSq_commutator_doubleMollify_le hρ hK k hc
  obtain ⟨C2, h2, H2⟩ := exists_integralJetNormSq_doubleMollify_le (W := W') hρ hK k
  obtain ⟨C3, h3, H3⟩ := exists_integralJetNormSq_smul_le (W := W) hK k hχ
  obtain ⟨C5, h5, H5⟩ := exists_integralJetNormSq_clm_apply_le hK k hcc
  refine ⟨2 * C1 * C3 + 4 * C2 * C5, by positivity, fun n => ?_⟩
  obtain ⟨C6, h6, H6⟩ := exists_integralJetNormSq_doubleMollify_smul_firstOrderOp_le hρ hK hc hχ hs n k
  refine ⟨4 * C6, by positivity, fun F h hF hh => ?_⟩
  have s1 : IsSmoothSupportedIn K (fun y => χ y • h y) := IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs hh
  have s2 := s1.isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder
  have s5 : IsSmoothSupportedIn K (fun y => χ y • firstOrderOp a b h y) := IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs (contDiff_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder hh)
  have s3 : IsSmoothSupportedIn K (fun y => c y (h y)) := Hc h hh ▸ s5.sub s2
  have t1 := IsSmoothSupportedIn.integralJetNormSq_add_le hK2 k (((s1.isSmoothSupportedIn_doubleMollify hρ n).isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder).sub (s2.isSmoothSupportedIn_doubleMollify hρ n)) (s2.isSmoothSupportedIn_doubleMollify hρ n)
  rw [sub_add_cancel] at t1
  have t2 := IsSmoothSupportedIn.integralJetNormSq_sub_le hK2 k (s5.isSmoothSupportedIn_doubleMollify hρ n) ((s5.isSmoothSupportedIn_doubleMollify hρ n).sub (s2.isSmoothSupportedIn_doubleMollify hρ n))
  rw [sub_sub_cancel, ← doubleMollify_sub hρ n s5 s2, Hc h hh] at t2
  have e1 := H1 n _ s1
  have e2 := H2 n _ s3
  rw [← s1.integralJetNormSq_eq_univ] at e1
  rw [← s3.integralJetNormSq_eq_univ] at e2
  have e4 := mul_le_mul_of_nonneg_left (H3 h hh) h1
  have e5 := mul_le_mul_of_nonneg_left (H5 h hh) h2
  have e6 := H6 F h hF hh
  nlinarith

end MollifierEllipticRegularity
end MonopoleEquations
