import MonopoleEquations.WeightedAnalysis.ScaledJetNormSumComparison
open scoped Topology ContDiff
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane PlanarMollifierCommutator

theorem mollifierCommutatorSmall_of_properties [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact FlatConvolutionProperties] : MollifierCommutatorSmall := by
  intro W _ _ _ W' _ _ _ K B m m' p k hK hKO hB hm hm' δ hδ
  have hCv : FlatConvolutionProperties := Fact.out
  have hJ : ScaledJetCalculus := Fact.out
  obtain ⟨-, -, hG, -, -, hell, hrho, -⟩ := (Fact.out : ScaleFunctionsProperties)
  have hr1 : ∀ z, 1 ≤ slowWeight z := fun z => (hG z).2.2.1
  have hrpos : ∀ z, 0 < slowWeight z := fun z => lt_of_lt_of_le one_pos (hr1 z)
  obtain ⟨ε₁, hε₁, hsub⟩ := hK.exists_cthickening_subset_open isOpen_puncturedPlane hKO
  have hK1 : IsCompact (cthickening ε₁ K) := hK.cthickening
  obtain ⟨χ, hχs, hχc, hχO, hχ1⟩ := exists_smooth_cutoff_eq_one_on _ hK1 hsub
  set Bt : ℂ → W →L[ℝ] W' := fun z => χ z • B z with hBt_def
  have hBt : ContDiff ℝ ∞ Bt := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ originComplement
    · exact hχs.contDiffAt.smul (hB.contDiffAt (isOpen_puncturedPlane.mem_nhds hz))
    · have hz' : z ∉ tsupport χ := fun h => hz (hχO h)
      have hev : Bt =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
        simp [Bt, hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hBtc : HasCompactSupport Bt := hχc.smul_right
  have hBeq : ∀ z ∈ cthickening ε₁ K, Bt z = B z := fun z hz => by simp [Bt, hχ1 z hz]
  choose C hC0 hC using fun j => integral_sq_norm_iteratedFDeriv_mollifyCommutator_le hCv j Bt hBt hBtc
  set Ck := ∑ j ∈ Finset.range (k + 1), C j with hCk_def
  have hCk0 : 0 ≤ Ck := Finset.sum_nonneg fun j _ => hC0 j
  obtain ⟨Cm, hCm⟩ := (hJ W' W' W' k).2.2.2.2.2.2 m hm
  obtain ⟨Cm', hCm'⟩ := (hJ W W W k).2.2.2.2.2.2 m' hm'
  have hrhoC : ContinuousOn (fun z => slowWeight z ^ (2 * p)) originComplement :=
    hrho.contDiffOn.continuousOn.rpow_const fun z _ => Or.inl (hrpos z).ne'
  have hellC : ContinuousOn lengthScale originComplement := hell.contDiffOn.continuousOn
  have hell2 : ∀ z, lengthScale z ^ 2 ≠ 0 := fun z => pow_ne_zero 2 (hG z).1.ne'
  have hcontU : ContinuousOn (fun z => slowWeight z ^ (2 * p) * (|Cm| * m z ^ 2) / lengthScale z ^ 2) originComplement :=
    (hrhoC.mul (continuousOn_const.mul (hm.contDiffOn.continuousOn.pow 2))).div (hellC.pow 2)
      fun z _ => hell2 z
  obtain ⟨M1, hM1⟩ := hK1.exists_bound_of_continuousOn (hcontU.mono hsub)
  set M := max M1 0 with hM_def
  have hM0 : 0 ≤ M := le_max_right _ _
  set Cx := max Cm' 1 with hCx_def
  have hCx : 0 < Cx := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcontL : ContinuousOn
      (fun z => slowWeight z ^ (2 * p) * m' z ^ 2 * lengthScale z ^ (2 * k) / (Cx * lengthScale z ^ 2)) originComplement :=
    ((hrhoC.mul (hm'.contDiffOn.continuousOn.pow 2)).mul (hellC.pow (2 * k))).div
      (continuousOn_const.mul (hellC.pow 2)) fun z _ => mul_ne_zero hCx.ne' (hell2 z)
  have hLpos : ∀ z ∈ originComplement, 0 < slowWeight z ^ (2 * p) * m' z ^ 2 * lengthScale z ^ (2 * k) / (Cx * lengthScale z ^ 2) :=
    fun z hz => div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (hrpos z) _) (pow_pos (hm'.pos z hz) 2))
      (pow_pos (hG z).1 _)) (mul_pos hCx (pow_pos (hG z).1 2))
  obtain ⟨c0, hc0, hc0K⟩ : ∃ c0 > (0 : ℝ), ∀ z ∈ K,
      c0 ≤ slowWeight z ^ (2 * p) * m' z ^ 2 * lengthScale z ^ (2 * k) / (Cx * lengthScale z ^ 2) := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, by simp [hKe]⟩
    · obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hKne (hcontL.mono hKO)
      exact ⟨_, hLpos z0 (hKO hz0), fun z hz => isMinOn_iff.1 hmin z hz⟩
  set X := M * Ck / c0 with hX_def
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg hM0 hCk0) hc0.le
  refine ⟨min ε₁ (min 1 (δ / (X + 1))), lt_min hε₁ (lt_min one_pos (div_pos hδ (by linarith))),
    fun ε hε hεle f hf => ?_⟩
  have hε1 : ε ≤ ε₁ := hεle.trans (min_le_left _ _)
  have hε1' : ε ≤ 1 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : ε ≤ δ / (X + 1) := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hfs, hfc, hfK⟩ := hf
  have hcf := ((hCv W ε hε K).1 f ⟨hfs, hfc, hfK⟩).1
  have hKK1 : cthickening ε K ⊆ cthickening ε₁ K := cthickening_mono hε1 K
  have hBf : (fun w => B w (f w)) = (fun w => Bt w (f w)) := by
    funext w
    by_cases hw : w ∈ K
    · rw [hBeq w (self_subset_cthickening K hw)]
    · have : f w = 0 := image_eq_zero_of_notMem_tsupport (fun h => hw (hfK h))
      simp [this]
  have hgeq : (fun z => m z • (B z (mollify ε f z) - mollify ε (fun w => B w (f w)) z)) =
      fun z => m z • mollifyCommutator ε Bt f z := by
    funext z
    rw [hBf]
    have e : B z (mollify ε f z) = Bt z (mollify ε f z) := by
      by_cases hz : z ∈ cthickening ε₁ K
      · rw [hBeq z hz]
      · have : mollify ε f z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hz (hKK1 (hcf.2.2 h)))
        simp [this]
    show m z • (B z (mollify ε f z) - mollify ε (fun w => Bt w (f w)) z) =
      m z • (Bt z (mollify ε f z) - mollify ε (fun w => Bt w (f w)) z)
    rw [e]
  have hhs := contDiff_mollifyCommutator_and_hasCompactSupport hCv hε Bt hBt f hfs hfc
  have hBtfK : IsSmoothSupportedIn K (fun w => Bt w (f w)) := by
    refine ⟨(contDiff_apply_and_hasCompactSupport Bt hBt f hfs hfc).1, (contDiff_apply_and_hasCompactSupport Bt hBt f hfs hfc).2, ?_⟩
    refine (closure_mono fun w hw => ?_).trans hfK
    exact Function.mem_support.2 (fun h0 => (Function.mem_support.1 hw) (by simp [h0]))
  have hcBf := ((hCv W' ε hε K).1 _ hBtfK).1
  have hvan : ∀ z, z ∉ cthickening ε K → mollifyCommutator ε Bt f =ᶠ[𝓝 z] 0 := by
    intro z hz
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hz] with w hw
    have hw1 : mollify ε f w = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hw (hcf.2.2 h'))
    have hw2 : mollify ε (fun w => Bt w (f w)) w = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h' => hw (hcBf.2.2 h'))
    show Bt w (mollify ε f w) - mollify ε (fun w => Bt w (f w)) w = 0
    rw [hw1, hw2]; simp
  have hS0 : ∀ (g : ℂ → W') z, 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j g z‖ ^ 2 :=
    fun g z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hup : ∀ z, weightedNormIntegrand p k (fun z => m z • mollifyCommutator ε Bt f z) z ≤
      M * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (mollifyCommutator ε Bt f) z‖ ^ 2 := by
    intro z
    by_cases hz : z ∈ cthickening ε K
    · have hz1 := hKK1 hz
      have hzO : z ∈ originComplement := hsub hz1
      have hu := (hCm (mollifyCommutator ε Bt f) hhs.1.contDiffOn z hzO).1
      have hjl := scaledJetNormSq_le_sum (hG z).1.le (hG z).2.1 k (mollifyCommutator ε Bt f)
      have hjl0 := scaledJetNormSq_nonneg k (mollifyCommutator ε Bt f) z
      have hU := hM1 z hz1
      rw [Real.norm_eq_abs] at hU
      have hr : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (hrpos z).le _
      have hl : 0 < lengthScale z ^ 2 := pow_pos (hG z).1 2
      have hmj : 0 ≤ m z ^ 2 * scaledJetNormSq k (mollifyCommutator ε Bt f) z := mul_nonneg (sq_nonneg _) hjl0
      unfold weightedNormIntegrand
      calc slowWeight z ^ (2 * p) * scaledJetNormSq k (fun z => m z • mollifyCommutator ε Bt f z) z / lengthScale z ^ 2
          ≤ slowWeight z ^ (2 * p) * (|Cm| * m z ^ 2 * scaledJetNormSq k (mollifyCommutator ε Bt f) z) / lengthScale z ^ 2 := by
            gcongr
            refine hu.trans ?_
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hmj
        _ = (slowWeight z ^ (2 * p) * (|Cm| * m z ^ 2) / lengthScale z ^ 2) * scaledJetNormSq k (mollifyCommutator ε Bt f) z := by ring
        _ ≤ M * scaledJetNormSq k (mollifyCommutator ε Bt f) z :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hU.trans (le_max_left _ _))) hjl0
        _ ≤ _ := mul_le_mul_of_nonneg_left hjl hM0
    · have hev : (fun z => m z • mollifyCommutator ε Bt f z) =ᶠ[𝓝 z] 0 :=
        (hvan z hz).mono fun w hw => by simp only [Pi.zero_apply] at hw ⊢; simp [hw]
      have h0 : scaledJetNormSq k (fun z => m z • mollifyCommutator ε Bt f z) z = 0 := scaledJetNormSq_eq_zero_of_eventuallyEq_zero hJ k _ z hev
      simp only [weightedNormIntegrand, h0, mul_zero, zero_div]
      exact mul_nonneg hM0 (hS0 _ z)
  have hupI : weightedNormSq p k (fun z => m z • mollifyCommutator ε Bt f z) ≤ M * (ε ^ 2 * Ck * sumSqNormIteratedFDeriv f k) := by
    unfold weightedNormSq
    have hI : ∀ j ∈ Finset.range (k + 1),
        Integrable (fun z => ‖iteratedFDeriv ℝ j (mollifyCommutator ε Bt f) z‖ ^ 2) :=
      fun j _ => integrable_sq_norm_iteratedFDeriv _ hhs.1 hhs.2 j
    calc ∫ z, weightedNormIntegrand p k (fun z => m z • mollifyCommutator ε Bt f z) z
        ≤ ∫ z, M * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (mollifyCommutator ε Bt f) z‖ ^ 2 :=
          integral_mono_of_nonneg (ae_of_all _ fun z => weightedNormIntegrand_nonneg hr1 p k _ z)
            ((integrable_finset_sum _ hI).const_mul M) (ae_of_all _ hup)
      _ = M * ∑ j ∈ Finset.range (k + 1), ∫ z, ‖iteratedFDeriv ℝ j (mollifyCommutator ε Bt f) z‖ ^ 2 := by
          rw [integral_const_mul, integral_finset_sum _ hI]
      _ ≤ M * ∑ j ∈ Finset.range (k + 1), ε ^ 2 * C j * sumSqNormIteratedFDeriv f k := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hM0
          refine (hC j ε hε f hfs hfc).trans ?_
          refine mul_le_mul_of_nonneg_left (sumSqNormIteratedFDeriv_mono f ?_) (mul_nonneg (sq_nonneg ε) (hC0 j))
          simp at hj; omega
      _ = M * (ε ^ 2 * Ck * sumSqNormIteratedFDeriv f k) := by
          congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hlo : ∀ z, c0 * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f z‖ ^ 2 ≤
      weightedNormIntegrand p k (fun z => m' z • f z) z := by
    intro z
    have hSf : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hz : z ∈ K
    · have hzO := hKO hz
      have hl := (hCm' f hfs.contDiffOn z hzO).2
      have hsl := lengthScale_pow_mul_sum_le_scaledJetNormSq (hG z).1.le (hG z).2.1 k f
      have hc := hc0K z hz
      have hJ0 := scaledJetNormSq_nonneg k (fun z => m' z • f z) z
      have hr : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (hrpos z).le _
      have hl2 : 0 < lengthScale z ^ 2 := pow_pos (hG z).1 2
      have hQ : 0 ≤ slowWeight z ^ (2 * p) / (Cx * lengthScale z ^ 2) := div_nonneg hr (mul_pos hCx hl2).le
      unfold weightedNormIntegrand
      calc c0 * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f z‖ ^ 2
          ≤ (slowWeight z ^ (2 * p) * m' z ^ 2 * lengthScale z ^ (2 * k) / (Cx * lengthScale z ^ 2)) *
              ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hc hSf
        _ = (slowWeight z ^ (2 * p) / (Cx * lengthScale z ^ 2)) * m' z ^ 2 *
              (lengthScale z ^ (2 * k) * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f z‖ ^ 2) := by ring
        _ ≤ (slowWeight z ^ (2 * p) / (Cx * lengthScale z ^ 2)) * m' z ^ 2 * scaledJetNormSq k f z :=
            mul_le_mul_of_nonneg_left hsl (mul_nonneg hQ (sq_nonneg _))
        _ = (slowWeight z ^ (2 * p) / (Cx * lengthScale z ^ 2)) * (m' z ^ 2 * scaledJetNormSq k f z) := by ring
        _ ≤ (slowWeight z ^ (2 * p) / (Cx * lengthScale z ^ 2)) * (Cx * scaledJetNormSq k (fun z => m' z • f z) z) :=
            mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ0)) hQ
        _ = slowWeight z ^ (2 * p) * scaledJetNormSq k (fun z => m' z • f z) z / lengthScale z ^ 2 := by
            field_simp
    · have h0 : ∀ j, iteratedFDeriv ℝ j f z = 0 := fun j =>
        Function.notMem_support.1 (fun h' => hz (hfK (support_iteratedFDeriv_subset j h')))
      simp only [h0, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      exact weightedNormIntegrand_nonneg hr1 p k _ z
  have hwdI : Integrable (weightedNormIntegrand p k (fun z => m' z • f z)) := by
    have hsm : ContDiffOn ℝ ∞ (fun z => m' z • f z) originComplement := hm'.contDiffOn.smul hfs.contDiffOn
    have hjc := ((hJ W W W k).1 _ hsm).1
    have hcont : ContinuousOn (weightedNormIntegrand p k (fun z => m' z • f z)) originComplement :=
      (hrhoC.mul hjc).div (hellC.pow 2) fun z _ => hell2 z
    have hI : IntegrableOn (weightedNormIntegrand p k (fun z => m' z • f z)) K := (hcont.mono hKO).integrableOn_compact hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 hI
    intro z hz
    by_contra hzK
    apply Function.mem_support.1 hz
    have hev : (fun z => m' z • f z) =ᶠ[𝓝 z] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun h => hzK (hfK h))] with w hw
      simp only [Pi.zero_apply] at hw ⊢; simp [hw]
    simp [weightedNormIntegrand, scaledJetNormSq_eq_zero_of_eventuallyEq_zero hJ k _ z hev]
  have hloI : c0 * sumSqNormIteratedFDeriv f k ≤ weightedNormSq p k (fun z => m' z • f z) := by
    unfold weightedNormSq
    have hI : ∀ j ∈ Finset.range (k + 1), Integrable (fun z => ‖iteratedFDeriv ℝ j f z‖ ^ 2) :=
      fun j _ => integrable_sq_norm_iteratedFDeriv f hfs hfc j
    calc c0 * sumSqNormIteratedFDeriv f k = ∫ z, c0 * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f z‖ ^ 2 := by
          rw [integral_const_mul, integral_finset_sum _ hI]; rfl
      _ ≤ _ := integral_mono_of_nonneg
          (ae_of_all _ fun z => mul_nonneg hc0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hwdI
          (ae_of_all _ hlo)
  rw [hgeq]
  have hSk := sumSqNormIteratedFDeriv_nonneg f k
  set wn' := weightedNormSq p k (fun z => m' z • f z)
  have hwn0 : 0 ≤ wn' := le_trans (mul_nonneg hc0.le hSk) hloI
  have hS : sumSqNormIteratedFDeriv f k ≤ wn' / c0 := by rw [le_div_iff₀ hc0]; linarith
  have hεX : ε ^ 2 * X ≤ δ := by
    have e2 : ε ^ 2 ≤ ε := by nlinarith
    have e3 : ε * (X + 1) ≤ δ := by rwa [le_div_iff₀ (by linarith)] at hεd
    nlinarith [mul_le_mul_of_nonneg_right e2 hX0]
  calc weightedNormSq p k (fun z => m z • mollifyCommutator ε Bt f z) ≤ M * (ε ^ 2 * Ck * sumSqNormIteratedFDeriv f k) := hupI
    _ ≤ M * (ε ^ 2 * Ck * (wn' / c0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (mul_nonneg (sq_nonneg ε) hCk0)) hM0
    _ = (ε ^ 2 * X) * wn' := by rw [hX_def]; field_simp
    _ ≤ δ * wn' := mul_le_mul_of_nonneg_right hεX hwn0

instance instFactMollifierCommutatorSmall [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact FlatConvolutionProperties] :
    Fact MollifierCommutatorSmall := ⟨mollifierCommutatorSmall_of_properties⟩

end MonopoleEquations
