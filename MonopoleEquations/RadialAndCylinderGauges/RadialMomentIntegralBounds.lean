import MonopoleEquations.RadialAndCylinderGauges.RadialMomentIntegralDifferentiability
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace RadialMomentIntegral
open PlanarFieldEquations

lemma radialMomentIntegral_add_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {ρ a : ℝ} {k : ℕ} {f : ℂ → A} (hρ : 0 < ρ) (hak : -1 < a + k) (hf : ScaledDerivBigONearOrigin a ρ f) {z : ℂ}
    (hz : z ∈ puncturedDisc (2 * ρ)) (c : A) :
    radialMomentIntegral k (fun x => f x + c) z = radialMomentIntegral k f z + ((k : ℝ) + 1)⁻¹ • c := by
  have hint := intervalIntegrable_pow_smul_comp_smul hρ hak hf hz
  have hc : IntervalIntegrable (fun s : ℝ => s ^ k • c) volume 0 1 :=
    ((continuous_pow k).smul continuous_const).intervalIntegrable 0 1
  unfold radialMomentIntegral
  simp only [smul_add]
  rw [intervalIntegral.integral_add hint hc, intervalIntegral.integral_smul_const, integral_pow]
  simp

theorem contDiffOn_radialMomentIntegral_and_deriv_bound [Fact ScaledDerivBigOCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) : ∀ (a : ℝ) (k : ℕ) (f : ℂ → A), -1 < a + k → ScaledDerivBigONearOrigin a ρ f →
    ContDiffOn ℝ j (radialMomentIntegral k f) (puncturedDisc (2 * ρ)) ∧
    ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖z‖ ^ j * iteratedFDerivNorm j (radialMomentIntegral k f) z ≤ C * ‖z‖ ^ a := by
  haveI : CompleteSpace A := FiniteDimensional.complete ℝ A
  induction j with
  | zero =>
    intro a k f hak hf
    refine ⟨contDiffOn_zero.2 fun z hz => (hasFDerivAt_radialMomentIntegral hρ hak hf hz).continuousAt.continuousWithinAt, ?_⟩
    obtain ⟨⟨C0, h0⟩, -⟩ := exists_norm_le_rpow_and_norm_fderiv_le hf
    refine ⟨C0 * ∫ s in (0 : ℝ)..1, s ^ ((k : ℝ) + a), fun z hz hzρ => ?_⟩
    have e : iteratedFDerivNorm 0 (radialMomentIntegral k f) z = ‖radialMomentIntegral k f z‖ := norm_iteratedFDeriv_zero
    rw [pow_zero, one_mul, e]
    exact norm_radialMomentIntegral_le hak h0 hz hzρ
  | succ j ih =>
    intro a k f hak hf
    have oc := ((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f hf
    have hak' : -1 < (a - 1) + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨ht1, Ct, hCt⟩ := ih (a - 1) (k + 1) (derivAlongReal f) hak' oc.2.2.1
    obtain ⟨hh1, Ch, hCh⟩ := ih (a - 1) (k + 1) (derivAlongImag f) hak' oc.2.2.2.1
    have hopen := isOpen_puncturedDisc (2 * ρ)
    set R1 := radialMomentIntegral (k + 1) (derivAlongReal f) with hR1
    set R2 := radialMomentIntegral (k + 1) (derivAlongImag f) with hR2
    set G : ℂ → (ℂ →L[ℝ] A) := ((smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R1) + ((smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R2)
      with hG
    have hGc : ContDiffOn ℝ j G (puncturedDisc (2 * ρ)) :=
      ((smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A)).contDiff.comp_contDiffOn ht1).add
        ((smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A)).contDiff.comp_contDiffOn hh1)
    have hfd : ∀ z ∈ puncturedDisc (2 * ρ), fderiv ℝ (radialMomentIntegral k f) z = G z := fun z hz =>
      (hasFDerivAt_radialMomentIntegral hρ hak hf hz).fderiv
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun z hz => (hasFDerivAt_radialMomentIntegral hρ hak hf hz).differentiableAt.differentiableWithinAt, by simp,
        hGc.congr hfd⟩
    · refine ⟨‖(smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * Ct + ‖(smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * Ch,
        fun z hz hzρ => ?_⟩
      have hzp : z ∈ puncturedDisc (2 * ρ) := mem_puncturedDisc.2 ⟨hz, by linarith⟩
      have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hev : fderiv ℝ (radialMomentIntegral k f) =ᶠ[𝓝 z] G := eventually_of_mem (hopen.mem_nhds hzp) hfd
      have e1 : iteratedFDerivNorm (j + 1) (radialMomentIntegral k f) z = ‖iteratedFDeriv ℝ j G z‖ := by
        show ‖iteratedFDeriv ℝ (j + 1) (radialMomentIntegral k f) z‖ = _
        rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ j).eq_of_nhds]
      have hta : ContDiffAt ℝ j R1 z := ht1.contDiffAt (hopen.mem_nhds hzp)
      have hha : ContDiffAt ℝ j R2 z := hh1.contDiffAt (hopen.mem_nhds hzp)
      have e2 : iteratedFDeriv ℝ j G z =
          iteratedFDeriv ℝ j ((smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R1) z +
            iteratedFDeriv ℝ j ((smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R2) z :=
        iteratedFDeriv_add_apply
          ((smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A)).contDiff.contDiffAt.comp z hta)
          ((smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A)).contDiff.contDiffAt.comp z hha)
      have n1 := (smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A)).norm_iteratedFDeriv_comp_left hta le_rfl
      have n2 := (smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A)).norm_iteratedFDeriv_comp_left hha le_rfl
      have b1 : ‖z‖ ^ j * ‖iteratedFDeriv ℝ j R1 z‖ ≤ Ct * ‖z‖ ^ (a - 1) := hCt z hz hzρ
      have b2 : ‖z‖ ^ j * ‖iteratedFDeriv ℝ j R2 z‖ ≤ Ch * ‖z‖ ^ (a - 1) := hCh z hz hzρ
      rw [e1, e2]
      have hn := norm_add_le (iteratedFDeriv ℝ j ((smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R1) z)
        (iteratedFDeriv ℝ j ((smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R2) z)
      have hra : ‖z‖ * ‖z‖ ^ (a - 1) = ‖z‖ ^ a := by
        rw [Real.rpow_sub_one hp.ne']; field_simp
      have hLt := norm_nonneg (smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A))
      have hLh := norm_nonneg (smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A))
      calc ‖z‖ ^ (j + 1) * ‖iteratedFDeriv ℝ j ((smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R1) z +
            iteratedFDeriv ℝ j ((smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A)) ∘ R2) z‖
          ≤ ‖z‖ ^ (j + 1) * (‖(smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * ‖iteratedFDeriv ℝ j R1 z‖ +
              ‖(smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * ‖iteratedFDeriv ℝ j R2 z‖) :=
            mul_le_mul_of_nonneg_left (hn.trans (add_le_add n1 n2)) (by positivity)
        _ = ‖z‖ * (‖(smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * (‖z‖ ^ j * ‖iteratedFDeriv ℝ j R1 z‖) +
              ‖(smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * (‖z‖ ^ j * ‖iteratedFDeriv ℝ j R2 z‖)) := by ring
        _ ≤ ‖z‖ * (‖(smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * (Ct * ‖z‖ ^ (a - 1)) +
              ‖(smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * (Ch * ‖z‖ ^ (a - 1))) := by gcongr
        _ = (‖(smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * Ct + ‖(smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A))‖ * Ch) *
              (‖z‖ * ‖z‖ ^ (a - 1)) := by ring
        _ = _ := by rw [hra]

end RadialMomentIntegral

open PlanarFieldEquations RadialMomentIntegral

theorem radialMomentIntegralBounds [Fact ScaledDerivBigOCalculus] : RadialMomentIntegralBounds := by
  intro A _ _ _ a ρ k f hρ hak hf
  haveI : CompleteSpace A := FiniteDimensional.complete ℝ A
  refine ⟨⟨contDiffOn_infty.2 fun n => (contDiffOn_radialMomentIntegral_and_deriv_bound hρ n a k f hak hf).1, fun j => (contDiffOn_radialMomentIntegral_and_deriv_bound hρ j a k f hak hf).2⟩,
    fun z hz => ⟨?_, ?_, fun c => radialMomentIntegral_add_const hρ hak hf hz c⟩, ?_⟩
  · show fderiv ℝ (radialMomentIntegral k f) z 1 = _
    rw [(hasFDerivAt_radialMomentIntegral hρ hak hf hz).fderiv]
    simp [smulReCLM_apply, smulImCLM_apply]
  · show fderiv ℝ (radialMomentIntegral k f) z Complex.I = _
    rw [(hasFDerivAt_radialMomentIntegral hρ hak hf hz).fderiv]
    simp [smulReCLM_apply, smulImCLM_apply]
  · funext z
    simp [radialIntegral, radialMomentIntegral]

instance instFactRadialMomentIntegralBounds [Fact ScaledDerivBigOCalculus] : Fact RadialMomentIntegralBounds := ⟨radialMomentIntegralBounds⟩

end MonopoleEquations
