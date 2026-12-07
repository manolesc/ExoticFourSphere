import MonopoleEquations.SectionSpacesAndFibreAlgebras.InnerBilinearBound
open scoped RealInnerProductSpace ContDiff
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderIntegralEstimate

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem exists_integralJetNormSq_one_le (K U : Set RealFourSpace) (e : Frame) (γ : Fin 4 → W →L[ℝ] W')
    (hK : IsCompact K) (hKU : K ⊆ U) (he : e.IsSmoothOn U)
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) :
    ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      integralJetNormSq K 1 f ≤ C * ((∫ x in K, ‖∑ i, γ i (e.directionalDeriv i f x)‖ ^ 2) + integralJetNormSq K 0 f) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_sq_le_mul_sum_apply_frame (W := W) e hK hKU he
  set a : Fin 4 → Fin 4 → RealFourSpace → ℝ := fun i m x => e x (basisVector i) m with ha_def
  have ha : ∀ i m, ContDiffOn ℝ ∞ (a i m) U := fun i m =>
    (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (he.contDiffOn.clm_apply contDiffOn_const)
  set c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RealFourSpace → ℝ :=
    fun i j m n x => if i = j then 0 else a i m x * a j n x with hc_def
  have hc : ∀ i j m n, ContDiffOn ℝ ∞ (c i j m n) U := by
    intro i j m n
    by_cases h : i = j
    · simp only [hc_def, if_pos h]; exact contDiffOn_const
    · simp only [hc_def, if_neg h]; exact (ha i m).mul (ha j n)
  have hc'K : ∀ i j m n, ContinuousOn (fun x => fderiv ℝ (c i j m n) x (basisVector m)) K := fun i j m n =>
    (((hc i j m n).continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply
      continuousOn_const).mono hKU
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (f := fun x =>
      ∑ i, ∑ j, ∑ m, ∑ n, |fderiv ℝ (c i j m n) x (basisVector m)|)
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun n _ => (hc'K i j m n).abs)
  set G := (∑ k, ‖γ k‖) with hG
  set M := max M0 0 * G ^ 2 with hM
  have hM0' : 0 ≤ M := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  refine ⟨2 * A + (A * M) ^ 2 + 1, fun f hf hfK => ?_⟩
  have hoff : ∀ x ∉ K, x ∉ tsupport f := fun x hx h => hx (hfK h)
  have hf0 : ∀ x ∉ K, f x = 0 := fun x hx => apply_eq_zero_of_notMem_tsupport (hoff x hx)
  have hDf0 : ∀ x ∉ K, fderiv ℝ f x = 0 := fun x hx => fderiv_eq_zero_of_notMem_tsupport (hoff x hx)
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hDfv : ∀ v, Continuous (fun x => fderiv ℝ f x v) := fun v => hDf.clm_apply continuous_const
  have hD2 : ∀ n m : Fin 4, Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (basisVector n)) x (basisVector m)) :=
    fun n m => (((contDiff_fderiv hf).clm_apply contDiff_const).continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hed : ∀ i x, e.directionalDeriv i f x = fderiv ℝ f x (e x (basisVector i)) := fun i x => rfl
  set P : RealFourSpace → W' := fun x => ∑ i, γ i (e.directionalDeriv i f x) with hP
  set X : RealFourSpace → ℝ := fun x => ∑ i, ∑ j, ∑ m, ∑ n,
    c i j m n x * ⟪γ i (fderiv ℝ f x (basisVector m)), γ j (fderiv ℝ f x (basisVector n))⟫ with hX
  set Rr : RealFourSpace → ℝ := fun x => ∑ i, ∑ j, ∑ m, ∑ n,
    fderiv ℝ (c i j m n) x (basisVector m) * ⟪γ i (f x), γ j (fderiv ℝ f x (basisVector n))⟫ with hRr
  have E1 : ∀ x, ‖P x‖ ^ 2 = ∑ i, ‖fderiv ℝ f x (e x (basisVector i))‖ ^ 2 + X x := by
    intro x
    have h := norm_sum_sq_eq_add_cross_terms γ hγ (fun i => fderiv ℝ f x (e x (basisVector i)))
    rw [cross_terms_eq_sum_coords γ (fderiv ℝ f x) (fun i => e x (basisVector i))] at h
    simp only [hP, hed]
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    by_cases hij : i = j
    · simp [hc_def, hij]
    · simp only [hc_def, ha_def, if_neg hij]
  set TS : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RealFourSpace → ℝ := fun i j m n x =>
    c i j m n x * (⟪γ i (fderiv ℝ f x (basisVector m)), γ j (fderiv ℝ f x (basisVector n))⟫ +
      ⟪γ i (f x), γ j (fderiv ℝ (fun y => fderiv ℝ f y (basisVector n)) x (basisVector m))⟫) with hTS
  set Rt : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RealFourSpace → ℝ := fun i j m n x =>
    fderiv ℝ (c i j m n) x (basisVector m) * ⟪γ i (f x), γ j (fderiv ℝ f x (basisVector n))⟫ with hRt
  have hTSi : ∀ i j m n, Integrable (TS i j m n) := fun i j m n =>
    integrable_mul_of_continuousOn hK ((hc i j m n).continuousOn.mono hKU)
      ((((γ i).continuous.comp (hDfv _)).inner ((γ j).continuous.comp (hDfv _))).add
        (((γ i).continuous.comp hf.continuous).inner ((γ j).continuous.comp (hD2 n m))))
      (fun x hx => by simp [hf0 x hx, hDf0 x hx])
  have hRti : ∀ i j m n, Integrable (Rt i j m n) := fun i j m n =>
    integrable_mul_of_continuousOn hK (hc'K i j m n)
      (((γ i).continuous.comp hf.continuous).inner ((γ j).continuous.comp (hDfv _)))
      (fun x hx => by simp [hf0 x hx])
  have hibp : ∀ i j m n, ∫ x, TS i j m n x = -∫ x, Rt i j m n x := by
    intro i j m n
    have key := integral_mul_fderiv_bilinear_eq_neg hK he.isOpen hKU (hc i j m n) hf hfK (innerCompBilinear γ i j) (basisVector m) (basisVector n)
    simp only [innerCompBilinear_apply] at key
    exact key
  have hS0 : ∀ x, ∑ i, ∑ j, ∑ m, ∑ n, TS i j m n x = X x := by
    intro x
    have hz := sum_cross_terms_symmetric_eq_zero γ hγ (fun i m => a i m x) (f x)
      (fun m n => fderiv ℝ (fun y => fderiv ℝ f y (basisVector n)) x (basisVector m))
      (fun m n => fderiv_fderiv_apply_comm hf x (basisVector n) (basisVector m))
    have hz' : ∑ i, ∑ j, ∑ m, ∑ n, c i j m n x *
        ⟪γ i (f x), γ j (fderiv ℝ (fun y => fderiv ℝ f y (basisVector n)) x (basisVector m))⟫ = 0 := by
      rw [← hz]
      simp only [hc_def, ite_mul, zero_mul]
    simp only [hTS, mul_add, Finset.sum_add_distrib, hz', add_zero]
    all_goals rfl
  have e2 : Rr = fun x => ∑ i, ∑ j, ∑ m, ∑ n, Rt i j m n x := rfl
  have h1 := integrable_and_integral_sum_sum_sum_sum TS hTSi
  have h2 := integrable_and_integral_sum_sum_sum_sum Rt hRti
  have e1 : (fun x => ∑ i, ∑ j, ∑ m, ∑ n, TS i j m n x) = X := funext hS0
  rw [e1] at h1
  rw [← e2] at h2
  have XInt : Integrable X := h1.1
  have RrInt : Integrable Rr := h2.1
  have E2 : ∫ x, X x = -∫ x, Rr x := by
    rw [h1.2, h2.2]
    simp only [hibp, Finset.sum_neg_distrib]
  have E3 : ∀ x, ‖fderiv ℝ f x‖ ^ 2 ≤ A * (‖P x‖ ^ 2 - X x) := by
    intro x
    rw [E1 x, add_sub_cancel_right]
    by_cases hx : x ∈ K
    · exact hA x hx _
    · have := hDf0 x hx
      simp [this]
  have E4a : ∀ x, |Rr x| ≤ M * (‖f x‖ * ‖fderiv ℝ f x‖) := by
    intro x
    by_cases hx : x ∈ K
    · have hb : ∀ i j m n, |Rt i j m n x| ≤
          |fderiv ℝ (c i j m n) x (basisVector m)| * (G ^ 2 * (‖f x‖ * ‖fderiv ℝ f x‖)) := by
        intro i j m n
        simp only [hRt]
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (abs_innerCompBilinear_apply_le γ i j _ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (norm_apply_basisVector_le _ n) (norm_nonneg _)
      have e2x : Rr x = ∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4, Rt k.1 k.2.1 k.2.2.1 k.2.2.2 x :=
        sum_sum_sum_sum_eq_sum_prod (fun i j m n => Rt i j m n x)
      have hnn : 0 ≤ ∑ i, ∑ j, ∑ m, ∑ n, |fderiv ℝ (c i j m n) x (basisVector m)| :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => abs_nonneg _
      have hM0x : ∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4,
          |fderiv ℝ (c k.1 k.2.1 k.2.2.1 k.2.2.2) x (basisVector k.2.2.1)| ≤ max M0 0 := by
        rw [← sum_sum_sum_sum_eq_sum_prod (fun i j m n => |fderiv ℝ (c i j m n) x (basisVector m)|)]
        have := hM0 x hx
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at this
        exact this.trans (le_max_left _ _)
      have hQ : 0 ≤ G ^ 2 * (‖f x‖ * ‖fderiv ℝ f x‖) := by positivity
      calc |Rr x| = |∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4, Rt k.1 k.2.1 k.2.2.1 k.2.2.2 x| := by
            rw [e2x]
        _ ≤ ∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4, |Rt k.1 k.2.1 k.2.2.1 k.2.2.2 x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              |fderiv ℝ (c k.1 k.2.1 k.2.2.1 k.2.2.2) x (basisVector k.2.2.1)| *
                (G ^ 2 * (‖f x‖ * ‖fderiv ℝ f x‖)) :=
            Finset.sum_le_sum fun k _ => hb _ _ _ _
        _ = (∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              |fderiv ℝ (c k.1 k.2.1 k.2.2.1 k.2.2.2) x (basisVector k.2.2.1)|) *
                (G ^ 2 * (‖f x‖ * ‖fderiv ℝ f x‖)) := (Finset.sum_mul _ _ _).symm
        _ ≤ max M0 0 * (G ^ 2 * (‖f x‖ * ‖fderiv ℝ f x‖)) :=
            mul_le_mul_of_nonneg_right hM0x hQ
        _ = M * (‖f x‖ * ‖fderiv ℝ f x‖) := by rw [hM]; ring
    · have h0 : Rr x = 0 := by
        rw [e2]
        simp [hRt, hf0 x hx]
      rw [h0, abs_zero]
      positivity
  have E4 : ∀ x, A * Rr x ≤ 1 / 2 * ‖fderiv ℝ f x‖ ^ 2 + 1 / 2 * (A * M) ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    have h3 : A * Rr x ≤ A * (M * (‖f x‖ * ‖fderiv ℝ f x‖)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (E4a x)) hA0
    nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - A * M * ‖f x‖)]
  have hDf2i : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    integrable_of_continuousOn_of_eq_zero hK (hDf.norm.pow 2).continuousOn (fun x hx => by simp [hDf0 x hx])
  have hf2i : Integrable (fun x => ‖f x‖ ^ 2) :=
    integrable_of_continuousOn_of_eq_zero hK (hf.continuous.norm.pow 2).continuousOn (fun x hx => by simp [hf0 x hx])
  have hP0 : ∀ x ∉ K, P x = 0 := fun x hx => by simp [hP, hed, hDf0 x hx]
  have hPi : Integrable (fun x => ‖P x‖ ^ 2) := by
    have hdi : ∀ i, ContinuousOn (fun x => e.directionalDeriv i f x) K := fun i =>
      (hDf.continuousOn.clm_apply (he.contDiffOn.continuousOn.clm_apply continuousOn_const)).mono hKU
    have hPc : ContinuousOn P K :=
      continuousOn_finsetSum _ fun i _ => (γ i).continuous.comp_continuousOn (hdi i)
    exact integrable_of_continuousOn_of_eq_zero hK (hPc.norm.pow 2) (fun x hx => by simp [hP0 x hx])
  have I1 : ∫ x, ‖fderiv ℝ f x‖ ^ 2 ≤ A * (∫ x, ‖P x‖ ^ 2) + A * ∫ x, Rr x := by
    calc ∫ x, ‖fderiv ℝ f x‖ ^ 2 ≤ ∫ x, A * (‖P x‖ ^ 2 - X x) :=
          integral_mono hDf2i ((hPi.sub XInt).const_mul A) E3
      _ = A * ((∫ x, ‖P x‖ ^ 2) - ∫ x, X x) := by
          rw [integral_const_mul, integral_sub hPi XInt]
      _ = A * (∫ x, ‖P x‖ ^ 2) + A * ∫ x, Rr x := by rw [E2]; ring
  have I2 : A * (∫ x, Rr x) ≤ 1 / 2 * (∫ x, ‖fderiv ℝ f x‖ ^ 2) + 1 / 2 * (A * M) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
    calc A * (∫ x, Rr x) = ∫ x, A * Rr x := (integral_const_mul _ _).symm
      _ ≤ ∫ x, (1 / 2 * ‖fderiv ℝ f x‖ ^ 2 + 1 / 2 * (A * M) ^ 2 * ‖f x‖ ^ 2) :=
          integral_mono (RrInt.const_mul A) ((hDf2i.const_mul _).add (hf2i.const_mul _)) E4
      _ = 1 / 2 * (∫ x, ‖fderiv ℝ f x‖ ^ 2) + 1 / 2 * (A * M) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
          rw [integral_add (hDf2i.const_mul _) (hf2i.const_mul _), integral_const_mul,
            integral_const_mul]
  have hj1 : ∀ x, jetNormSq 1 f x = ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 := by
    intro x; simp [jetNormSq, Finset.sum_range_succ, norm_iteratedFDeriv_one]
  have hj0 : ∀ x, jetNormSq 0 f x = ‖f x‖ ^ 2 := by intro x; simp [jetNormSq]
  have F1 : integralJetNormSq K 1 f = (∫ x, ‖f x‖ ^ 2) + ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
    rw [integralJetNormSq, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hj1]; simp [hf0 x hx, hDf0 x hx])]
    simp_rw [hj1]
    exact integral_add hf2i hDf2i
  have F0 : integralJetNormSq K 0 f = ∫ x, ‖f x‖ ^ 2 := by
    rw [integralJetNormSq, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hj0]; simp [hf0 x hx])]
    simp_rw [hj0]
  have FP : ∫ x in K, ‖P x‖ ^ 2 = ∫ x, ‖P x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hP0 x hx])
  have hp : 0 ≤ ∫ x, ‖P x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hq : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => by positivity
  show integralJetNormSq K 1 f ≤ (2 * A + (A * M) ^ 2 + 1) * ((∫ x in K, ‖P x‖ ^ 2) + integralJetNormSq K 0 f)
  rw [F1, F0, FP]
  nlinarith [mul_nonneg hA0 hq, mul_nonneg (sq_nonneg (A * M)) hp, mul_nonneg hA0 hp]

end FirstOrderIntegralEstimate

theorem ellipticEstimateCompactSupport : EllipticEstimateCompactSupport := by
  intro W _ _ _ W' _ _ _ K U e γ hK hKU he hγ
  exact FirstOrderIntegralEstimate.exists_integralJetNormSq_one_le K U e γ hK hKU he hγ

instance instFactEllipticEstimateCompactSupport : Fact EllipticEstimateCompactSupport := ⟨ellipticEstimateCompactSupport⟩

end MonopoleEquations
