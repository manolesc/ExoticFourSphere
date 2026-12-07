import MonopoleEquations.BubblingCompactness.NondegeneratePieceDecomposition
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedPreimageCount

variable {Ω K : Set RealFourSpace} {G : RealFourSpace → RealFourSpace}

theorem continuousOn_det_fderiv (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) :
    ContinuousOn (fun z => (fderiv ℝ G z).det) Ω :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (hG.continuousOn_fderiv_of_isOpen hΩ (by simp))

theorem tsum_volume_image_nondegeneratePiece_ne_top {T : ℕ → Set RealFourSpace} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hG : ContDiffOn ℝ ∞ G Ω) (hT : ∀ n, IsOpen (T n)) (hinj : ∀ n, InjOn G (T n)) :
    ∑' n, volume (G '' nondegeneratePiece K G T n) ≠ ⊤ := by
  have h1 : ∀ n, volume (G '' nondegeneratePiece K G T n) =
      ∫⁻ x in nondegeneratePiece K G T n, ENNReal.ofReal |(fderiv ℝ G x).det| := fun n =>
    (lintegral_abs_det_fderiv_eq_addHaar_image volume (measurableSet_nondegeneratePiece hK hT n)
      (hasFDerivWithinAt_nondegeneratePiece hΩ hKΩ hG n) (injOn_nondegeneratePiece hinj n)).symm
  simp_rw [h1]
  rw [← lintegral_iUnion (measurableSet_nondegeneratePiece hK hT) pairwise_disjoint_nondegeneratePiece]
  have hint : IntegrableOn (fun x => (fderiv ℝ G x).det) K :=
    ((continuousOn_det_fderiv hΩ hG).mono hKΩ).integrableOn_compact hK
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (iUnion_subset fun n => fun x hx => (nondegeneratePiece_subset n hx).2))
  have := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at this
  simp_rw [Real.enorm_eq_ofReal_abs] at this
  exact this.ne

theorem setIntegral_nondegeneratePiece_eq_integral_signedIndicator {T : ℕ → Set RealFourSpace} {σ : ℕ → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hG : ContDiffOn ℝ ∞ G Ω) (hT : ∀ n, IsOpen (T n)) (hinj : ∀ n, InjOn G (T n))
    (hs : ∀ n, ∀ z ∈ T n, (fderiv ℝ G z).det = σ n * |(fderiv ℝ G z).det|) (φ : RealFourSpace → ℝ) (n : ℕ) :
    ∫ x in nondegeneratePiece K G T n, φ (G x) * (fderiv ℝ G x).det =
      ∫ y, φ y * signedIndicator (fun m => G '' nondegeneratePiece K G T m) σ n y := by
  have hPm := measurableSet_nondegeneratePiece (G := G) hK hT n
  have hAm : MeasurableSet (G '' nondegeneratePiece K G T n) :=
    measurable_image_of_fderivWithin hPm (hasFDerivWithinAt_nondegeneratePiece hΩ hKΩ hG n) (injOn_nondegeneratePiece hinj n)
  calc ∫ x in nondegeneratePiece K G T n, φ (G x) * (fderiv ℝ G x).det
        = ∫ x in nondegeneratePiece K G T n, σ n * (|(fderiv ℝ G x).det| • φ (G x)) := by
          refine setIntegral_congr_fun hPm fun x hx => ?_
          rw [smul_eq_mul]
          nth_rw 1 [hs n x (nondegeneratePiece_subset n hx).1]
          ring
    _ = σ n * ∫ x in nondegeneratePiece K G T n, |(fderiv ℝ G x).det| • φ (G x) := integral_const_mul _ _
    _ = σ n * ∫ y in G '' nondegeneratePiece K G T n, φ y := by
          rw [integral_image_eq_integral_abs_det_fderiv_smul volume hPm (hasFDerivWithinAt_nondegeneratePiece hΩ hKΩ hG n)
            (injOn_nondegeneratePiece hinj n)]
    _ = σ n * ∫ y, (G '' nondegeneratePiece K G T n).indicator φ y := by rw [integral_indicator hAm]
    _ = ∫ y, σ n * (G '' nondegeneratePiece K G T n).indicator φ y := (integral_const_mul _ _).symm
    _ = ∫ y, φ y * signedIndicator (fun m => G '' nondegeneratePiece K G T m) σ n y := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ G '' nondegeneratePiece K G T n
          · simp [signedIndicator, hy]; ring
          · simp [signedIndicator, hy]

theorem setIntegral_eq_tsum_setIntegral_nondegeneratePiece {T : ℕ → Set RealFourSpace} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hG : ContDiffOn ℝ ∞ G Ω) (hT : ∀ n, IsOpen (T n))
    (hcov : {x | x ∈ K ∧ (fderiv ℝ G x).det ≠ 0} ⊆ ⋃ n, T n) (φ : RealFourSpace → ℝ) (hφ : Continuous φ) :
    ∫ x in K, φ (G x) * (fderiv ℝ G x).det =
      ∑' n, ∫ x in nondegeneratePiece K G T n, φ (G x) * (fderiv ℝ G x).det := by
  have hint : IntegrableOn (fun x => φ (G x) * (fderiv ℝ G x).det) K :=
    ((hφ.comp_continuousOn (hG.continuousOn.mono hKΩ)).mul
      ((continuousOn_det_fderiv hΩ hG).mono hKΩ)).integrableOn_compact hK
  rw [← integral_iUnion (measurableSet_nondegeneratePiece hK hT) pairwise_disjoint_nondegeneratePiece (hint.mono_set
    (iUnion_subset fun n => fun x hx => (nondegeneratePiece_subset n hx).2)), iUnion_nondegeneratePiece hcov,
    ← integral_indicator hK.isClosed.measurableSet, ← integral_indicator (measurableSet_fderiv_det_ne_zero hK)]
  congr 1
  funext x
  by_cases hx : x ∈ K
  · by_cases hd : (fderiv ℝ G x).det = 0
    · simp [hx, hd]
    · simp [hx, hd]
  · simp [hx]

end SignedPreimageCount

theorem signedAreaFormula_holds : SignedAreaFormula := by
  intro Ω K G hΩ hK hKΩ hG
  obtain ⟨T, σ, hT, hcov⟩ := SignedPreimageCount.exists_open_cover_injOn_fderiv_det_sign hΩ hKΩ hG
  have hTo : ∀ n, IsOpen (T n) := fun n => (hT n).1
  have hinj : ∀ n, InjOn G (T n) := fun n => (hT n).2.2.1
  have hσ : ∀ n, σ n = 1 ∨ σ n = -1 := fun n => (hT n).2.2.2.1
  have hs := fun n => (hT n).2.2.2.2
  have hAm : ∀ n, MeasurableSet (G '' SignedPreimageCount.nondegeneratePiece K G T n) := fun n =>
    measurable_image_of_fderivWithin (SignedPreimageCount.measurableSet_nondegeneratePiece hK hTo n)
      (SignedPreimageCount.hasFDerivWithinAt_nondegeneratePiece hΩ hKΩ hG n) (SignedPreimageCount.injOn_nondegeneratePiece hinj n)
  have hvol := SignedPreimageCount.tsum_volume_image_nondegeneratePiece_ne_top hΩ hK hKΩ hG hTo hinj
  refine ⟨SignedPreimageCount.signedCount (fun n => G '' SignedPreimageCount.nondegeneratePiece K G T n) σ,
    SignedPreimageCount.integrable_signedCount hAm hσ hvol, SignedPreimageCount.ae_exists_signedCount_eq_intCast hσ hvol, ?_⟩
  rintro φ hφ ⟨C, hC⟩
  rw [SignedPreimageCount.integral_mul_signedCount_eq_tsum hAm hσ hvol φ hφ C hC, SignedPreimageCount.setIntegral_eq_tsum_setIntegral_nondegeneratePiece hΩ hK hKΩ hG hTo hcov φ hφ]
  exact tsum_congr fun n => SignedPreimageCount.setIntegral_nondegeneratePiece_eq_integral_signedIndicator hΩ hK hKΩ hG hTo hinj hs φ n

instance instFactSignedAreaFormula : Fact SignedAreaFormula := ⟨signedAreaFormula_holds⟩

end MonopoleEquations
