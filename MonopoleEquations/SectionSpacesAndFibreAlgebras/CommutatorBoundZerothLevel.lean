import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierCommutatorComponents
open scoped Topology ContDiff
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderMollifierCommutator

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
variable [Fact MollifierConvolutionEstimates] [Fact DerivCommutatorL2Estimate] {ρ : RealFourSpace → ℝ} {K : Set RealFourSpace}

lemma commutatorBoundAtLevel_zero (hρ : IsMollifierProfile ρ) (hK : IsCompact K) : CommutatorBoundAtLevel W W' ρ K 0 := by
  intro a b ha has hb hbs
  have hFF := fun m : Fin 4 => (Fact.out : DerivCommutatorL2Estimate) W W' ρ K (coefficientComponent a m) (coordVector m) hρ hK
    (contDiff_coefficientComponent ha m) (hasCompactSupport_coefficientComponent has m)
  choose CF hCF using hFF
  obtain ⟨Nb, hNb⟩ := hb.continuous.bounded_above_of_compact_support hbs
  have hNb0 : 0 ≤ Nb := (norm_nonneg _).trans (hNb 0)
  obtain ⟨Cc, hCc⟩ := ((Fact.out : MollifierConvolutionEstimates) W ρ K hρ hK).2.1 0
  obtain ⟨Cd, hCd⟩ := ((Fact.out : MollifierConvolutionEstimates) W' ρ K hρ hK).2.1 0
  have hCd' : ∀ n (g : RealFourSpace → W'), ContDiff ℝ ∞ g → tsupport g ⊆ K →
      integralJetNormSq Set.univ 0 (convolve (rescaledMollifier ρ n) g) ≤ max Cd 0 * integralJetNormSq K 0 g := fun n g hg hs =>
    (hCd n g hg hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (integralJetNormSq_nonneg _ _ _))
  have hCc' : ∀ n (g : RealFourSpace → W), ContDiff ℝ ∞ g → tsupport g ⊆ K →
      integralJetNormSq Set.univ 0 (convolve (rescaledMollifier ρ n) g) ≤ max Cc 0 * integralJetNormSq K 0 g := fun n g hg hs =>
    (hCc n g hg hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (integralJetNormSq_nonneg _ _ _))
  refine ⟨8 * (∑ m, max (CF m) 0) + 4 * (Nb ^ 2 * max Cc 0) + 4 * (max Cd 0 * Nb ^ 2),
    by positivity, fun n f hf hs => ?_⟩
  set Fk := integralJetNormSq K 0 f
  have hFk : 0 ≤ Fk := integralJetNormSq_nonneg _ _ _
  have hc := (contDiff_rescaledMollifier hρ n).continuous
  have hJ := contDiff_and_hasCompactSupport_convolve hρ hK n hf hs
  have hh : ∀ m, ContDiff ℝ ∞ (fun y => coefficientComponent a m y (fderiv ℝ f y (coordVector m))) := fun m =>
    (contDiff_coefficientComponent ha m).clm_apply (contDiff_coordDeriv hf m)
  have hhK : ∀ m, tsupport (fun y => coefficientComponent a m y (fderiv ℝ f y (coordVector m))) ⊆ K := fun m =>
    (tsupport_subset_of_forall_eq_zero_imp (g := coordDeriv m f) fun y h => by
      change coefficientComponent a m y (coordDeriv m f y) = 0; rw [h]; simp).trans ((tsupport_coordDeriv_subset f m).trans hs)
  have hJh := fun m => contDiff_and_hasCompactSupport_convolve hρ hK n (hh m) (hhK m)
  have hbf : ContDiff ℝ ∞ (fun y => b y (f y)) := hb.clm_apply hf
  have hbfK : tsupport (fun y => b y (f y)) ⊆ K :=
    (tsupport_subset_of_forall_eq_zero_imp (g := f) fun y h => by simp [h]).trans hs
  have hJbf := contDiff_and_hasCompactSupport_convolve hρ hK n hbf hbfK
  have IT : ∀ m, Integrable (fun x => ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2) := fun m =>
    integrable_norm_sq (((contDiff_coefficientComponent ha m).continuous.clm_apply
      ((contDiff_fderiv_of_contDiff hJ.1).continuous.clm_apply continuous_const)).sub (hJh m).1.continuous)
      ((hasCompactSupport_of_forall_eq_zero_imp (hasCompactSupport_coefficientComponent has m) fun x h => by simp [h]).sub (hJh m).2)
  have IB1 : Integrable (fun x => ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ^ 2) :=
    integrable_norm_sq (hb.continuous.clm_apply hJ.1.continuous) (hasCompactSupport_of_forall_eq_zero_imp hbs fun x h => by simp [h])
  have IB2 : Integrable (fun x => ‖convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x‖ ^ 2) :=
    integrable_norm_sq hJbf.1.continuous hJbf.2
  have iS : Integrable (fun x => ∑ m, ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2) :=
    integrable_finsetSum _ fun m _ => IT m
  have hT : ∀ m, ∫ x, ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2 ≤ max (CF m) 0 * Fk := fun m =>
    (hCF m n f hf hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hFk)
  have eJ : ∀ g : RealFourSpace → W, ∫ x, ‖g x‖ ^ 2 = integralJetNormSq Set.univ 0 g := fun g => by
    rw [integralJetNormSq_univ]; simp_rw [jetNormSq_zero]
  have eJ' : ∀ g : RealFourSpace → W', ∫ x, ‖g x‖ ^ 2 = integralJetNormSq Set.univ 0 g := fun g => by
    rw [integralJetNormSq_univ]; simp_rw [jetNormSq_zero]
  have I1 : Integrable (fun x => 8 * (∑ m, ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2) +
      4 * ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ^ 2) := (iS.const_mul 8).add (IB1.const_mul 4)
  have hB1 : ∫ x, ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ^ 2 ≤ Nb ^ 2 * (max Cc 0 * Fk) := by
    have hpt : ∀ x, ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ^ 2 ≤ Nb ^ 2 * ‖convolve (rescaledMollifier ρ n) f x‖ ^ 2 := by
      intro x
      have h1 : ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ≤ Nb * ‖convolve (rescaledMollifier ρ n) f x‖ :=
        ((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hNb x) (norm_nonneg _))
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc _ ≤ ∫ x, Nb ^ 2 * ‖convolve (rescaledMollifier ρ n) f x‖ ^ 2 :=
          integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
            ((integrable_norm_sq hJ.1.continuous hJ.2).const_mul _) (ae_of_all _ hpt)
      _ = Nb ^ 2 * integralJetNormSq Set.univ 0 (convolve (rescaledMollifier ρ n) f) := by rw [integral_const_mul, eJ]
      _ ≤ _ := by gcongr; exact hCc' n f hf hs
  have hB2 : ∫ x, ‖convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x‖ ^ 2 ≤ max Cd 0 * (Nb ^ 2 * Fk) := by
    rw [eJ']
    refine (hCd' n _ hbf hbfK).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    show ∫ x in K, jetNormSq 0 (fun y => b y (f y)) x ≤ Nb ^ 2 * ∫ x in K, jetNormSq 0 f x
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => jetNormSq_nonneg _ _ _)
      (((continuous_jetNormSq hf 0).continuousOn.integrableOn_compact hK).const_mul _)
      (ae_of_all _ fun x => ?_)
    simp only [jetNormSq_zero]
    have h1 : ‖b x (f x)‖ ≤ Nb * ‖f x‖ :=
      ((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hNb x) (norm_nonneg _))
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [integralJetNormSq_univ]
  simp_rw [jetNormSq_zero]
  calc _ ≤ ∫ x, (8 * (∑ m, ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2) + 4 * ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ^ 2 +
        4 * ‖convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x‖ ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          (((iS.const_mul 8).add (IB1.const_mul 4)).add (IB2.const_mul 4))
          (ae_of_all _ fun x => sq_norm_mollifierCommutator_le hρ hK n ha has hb hf hs x)
    _ = 8 * (∑ m, ∫ x, ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2) + 4 * (∫ x, ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ^ 2) +
        4 * (∫ x, ‖convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x‖ ^ 2) := by
      rw [integral_add I1 (IB2.const_mul 4),
        integral_add (iS.const_mul 8) (IB1.const_mul 4), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun m _ => IT m]
    _ ≤ 8 * (∑ m, max (CF m) 0 * Fk) + 4 * (Nb ^ 2 * (max Cc 0 * Fk)) +
        4 * (max Cd 0 * (Nb ^ 2 * Fk)) := by
      gcongr with m _
      · exact hT m
    _ = _ := by rw [← Finset.sum_mul]; ring

end
end FirstOrderMollifierCommutator
end MonopoleEquations
