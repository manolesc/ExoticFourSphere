import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace FarRegionCoercivity

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem weightedNormIntegrand_zero_zero (h : ℂ → W) (z : ℂ) : weightedNormIntegrand 0 0 h z = ‖h z‖ ^ 2 / lengthScale z ^ 2 := by
  simp [weightedNormIntegrand, scaledJetNormSq]

theorem exists_pos_mul_sq_norm_le_of_injective [FiniteDimensional ℝ W] (M : W →L[ℝ] W') (hM : Function.Injective M) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖M v‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith (M : W →ₗ[ℝ] W')
    (LinearMap.ker_eq_bot.mpr hM)
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK0
  refine ⟨1 / (K : ℝ) ^ 2, by positivity, fun v => ?_⟩
  have h1 : ‖v‖ ≤ K * ‖M v‖ := by
    have := hK.le_mul_norm (by simp) v
    simpa using this
  have h2 : ‖v‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖M v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg v) h1 2
    nlinarith [this]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

theorem fderiv_inner_self_apply_of_symmetric (γ M : W →L[ℝ] W') (hsym : ∀ v w, ⟪γ v, M w⟫ = ⟪γ w, M v⟫) {f : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w => ⟪γ (f w), M (f w)⟫) z v = 2 * ⟪γ (fderiv ℝ f z v), M (f z)⟫ := by
  have h1 : HasFDerivAt (fun w => γ (f w)) (γ.comp (fderiv ℝ f z)) z :=
    γ.hasFDerivAt.comp z hf.hasFDerivAt
  have h2 : HasFDerivAt (fun w => M (f w)) (M.comp (fderiv ℝ f z)) z :=
    M.hasFDerivAt.comp z hf.hasFDerivAt
  rw [fderiv_inner_apply ℝ h1.differentiableAt h2.differentiableAt, h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hsym (f z) (fderiv ℝ f z v)]
  ring

theorem mul_sq_norm_add_inner_le_sq_norm_sum_add (γ : Fin 2 → W →L[ℝ] W') (Bz M : W →L[ℝ] W') (c : ℝ)
    (hc : ∀ v, c * ‖v‖ ^ 2 ≤ ‖M v‖ ^ 2) (x : W) (d : Fin 2 → W)
    (hBM : ⟪Bz x - M x, M x⟫ = 0) :
    c * ‖x‖ ^ 2 + ∑ i, 2 * ⟪γ i (d i), M x⟫ ≤ ‖(∑ i, γ i (d i)) + Bz x‖ ^ 2 := by
  set a := ∑ i, γ i (d i)
  have hs : ∑ i, 2 * ⟪γ i (d i), M x⟫ = 2 * ⟪a, M x⟫ := by
    rw [← Finset.mul_sum, ← sum_inner]
  have he : a + Bz x = (a + (Bz x - M x)) + M x := by abel
  rw [hs, he, norm_add_sq_real, inner_add_left, hBM]
  nlinarith [hc x, sq_nonneg ‖a + (Bz x - M x)‖]

theorem isScaledDerivBounded_firstOrderOperator (hT : ScaledDerivBoundedCalculus) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (hB : IsScaledDerivBounded 0 B)
    {p : ℝ} {f : ℂ → W} (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded p (firstOrderOperator γ B f) := by
  obtain ⟨-, -, -, h4, -⟩ := hT W ℝ ℝ
  obtain ⟨-, -, -, -, hLin, -⟩ := hT (ℂ →L[ℝ] W) W' ℝ
  obtain ⟨-, -, -, -, -, hBil, -⟩ := hT (W →L[ℝ] W') W W'
  have hd : IsScaledDerivBounded p (fun z => lengthScale z • fderiv ℝ f z) := (h4 p f hf).2.2.1
  have hi : ∀ i, IsScaledDerivBounded p (fun z =>
      ((γ i).comp (ContinuousLinearMap.apply ℝ W (coordDirection i))) (lengthScale z • fderiv ℝ f z)) :=
    fun i => hLin _ p _ hd
  have hb : IsScaledDerivBounded (0 + p) (fun z => (ContinuousLinearMap.id ℝ (W →L[ℝ] W')) (B z) (f z)) :=
    hBil _ 0 p B f hB hf
  rw [zero_add] at hb
  have hs := ((hi 0).add (hi 1)).add hb
  convert hs using 1
  funext z
  simp [firstOrderOperator, Fin.sum_univ_two, smul_add, map_smul]

end FarRegionCoercivity

theorem coerciveOutsideUnitDisk_holds [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] : CoerciveOutsideUnitDisk := by
  intro W _ _ _ W' _ _ _ σ γ B M hB hM hsym hF
  obtain ⟨c, hc0, hc⟩ := FarRegionCoercivity.exists_pos_mul_sq_norm_le_of_injective M hM
  have hT : ScaledDerivBoundedCalculus := Fact.out
  have hDZ : IntegralDerivVanishes := Fact.out
  obtain ⟨-, -, hG, -⟩ := (Fact.out : ScaleFunctionsProperties)
  refine ⟨3, c, hc0, fun f hf hsupp => ?_⟩
  have hR : IsRapidlyDecaying f := hf.1
  have hvan : ∀ z : ℂ, ‖z‖ ≤ 2 → f z = 0 := by
    intro z hz
    by_contra h
    obtain ⟨h1, h2⟩ := hsupp z h
    have h2' : 1 < ‖z‖ := h2
    have := ((hG z).2.2.2.2.2.2 h2'.le).2.2
    linarith
  have hloc : ∀ z : ℂ, ‖z‖ < 2 → f =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    have : Metric.ball (0 : ℂ) 2 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by simpa using hz)
    filter_upwards [this] with w hw
    exact hvan w (by rw [mem_ball_zero_iff] at hw; exact hw.le)
  have hdiff : ∀ z, DifferentiableAt ℝ f z := by
    intro z
    by_cases hz : ‖z‖ < 2
    · exact (differentiableAt_const (0 : W)).congr_of_eventuallyEq (hloc z hz)
    · have hz0 : z ∈ originComplement := by
        show z ∉ ({0} : Set ℂ)
        rintro rfl
        simp at hz
      exact ((hR 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz0)).differentiableAt (by simp)
  have hfd0 : ∀ z : ℂ, ‖z‖ < 2 → fderiv ℝ f z = 0 := by
    intro z hz
    rw [(hloc z hz).fderiv_eq]
    simp
  set φ : Fin 2 → ℂ → ℝ := fun i z => ⟪γ i (f z), M (f z)⟫ with hφ
  have hφR : ∀ i, IsRapidlyDecaying (fun z => lengthScale z * φ i z) := by
    intro i p
    have he : (fun z => lengthScale z * φ i z) = φ i := by
      funext z
      by_cases hz : ‖z‖ < 2
      · simp [hφ, hvan z hz.le]
      · rw [((hG z).2.2.2.2.2.2 (by linarith [not_lt.mp hz])).1, one_mul]
    rw [he]
    obtain ⟨-, -, -, -, -, hBil, -⟩ := hT W W ℝ
    have := hBil ((innerSL ℝ).bilinearComp (γ i) M) p 0 f f (hR p) (hR 0)
    rw [add_zero] at this
    convert this using 1
    funext z
    simp [hφ, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  have hD : ∀ i, Integrable (fun z => fderiv ℝ (φ i) z (coordDirection i)) ∧
      ∫ z, fderiv ℝ (φ i) z (coordDirection i) = 0 :=
    fun i => hDZ.1 (φ i) (coordDirection i) (hφR i)
  have hDf : ∀ i z, fderiv ℝ (φ i) z (coordDirection i) = 2 * ⟪γ i (fderiv ℝ f z (coordDirection i)), M (f z)⟫ :=
    fun i z => FarRegionCoercivity.fderiv_inner_self_apply_of_symmetric (γ i) M (hsym i) (hdiff z) (coordDirection i)
  obtain ⟨-, -, -, h4, -⟩ := hT W ℝ ℝ
  obtain ⟨-, -, -, h4', -⟩ := hT W' ℝ ℝ
  have hIf : Integrable (weightedNormIntegrand 0 0 f) := (h4 (-2) f (hR (-2))).2.2.2.2 0 0 (by norm_num)
  have hIL : Integrable (weightedNormIntegrand 0 0 (firstOrderOperator γ B f)) :=
    (h4' (-2) _ (FarRegionCoercivity.isScaledDerivBounded_firstOrderOperator hT γ B hB (hR (-2)))).2.2.2.2 0 0 (by norm_num)
  have hpt : ∀ z, c * weightedNormIntegrand 0 0 f z + (fderiv ℝ (φ 0) z (coordDirection 0) + fderiv ℝ (φ 1) z (coordDirection 1)) ≤
      weightedNormIntegrand 0 0 (firstOrderOperator γ B f) z := by
    intro z
    rw [FarRegionCoercivity.weightedNormIntegrand_zero_zero, FarRegionCoercivity.weightedNormIntegrand_zero_zero, hDf, hDf]
    by_cases hz : ‖z‖ < 2
    · have hL : 0 ≤ ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2 := by positivity
      rw [hvan z hz.le, hfd0 z hz]
      simpa using hL
    · have h1 : 1 ≤ ‖z‖ := by linarith [not_lt.mp hz]
      have hl : lengthScale z = 1 := ((hG z).2.2.2.2.2.2 h1).1
      have hFz : z ∈ outsideUnitDisk := show 1 < ‖z‖ by linarith [not_lt.mp hz]
      have := FarRegionCoercivity.mul_sq_norm_add_inner_le_sq_norm_sum_add γ (B z) M c hc (f z) (fun i => fderiv ℝ f z (coordDirection i))
        (hF z hFz (f z))
      simp only [Fin.sum_univ_two] at this
      simp only [firstOrderOperator, hl, one_pow, div_one, one_smul, Fin.sum_univ_two]
      linarith
  unfold weightedNormSq
  calc c * ∫ z, weightedNormIntegrand 0 0 f z
      = ∫ z, (c * weightedNormIntegrand 0 0 f z + (fderiv ℝ (φ 0) z (coordDirection 0) + fderiv ℝ (φ 1) z (coordDirection 1))) := by
        have hcf : Integrable (fun z => c * weightedNormIntegrand 0 0 f z) := hIf.const_mul c
        have hs : Integrable (fun z => fderiv ℝ (φ 0) z (coordDirection 0) + fderiv ℝ (φ 1) z (coordDirection 1)) :=
          (hD 0).1.add (hD 1).1
        rw [integral_add hcf hs, integral_add (hD 0).1 (hD 1).1, (hD 0).2, (hD 1).2,
          integral_const_mul]
        ring
    _ ≤ ∫ z, weightedNormIntegrand 0 0 (firstOrderOperator γ B f) z :=
        integral_mono ((hIf.const_mul c).add ((hD 0).1.add (hD 1).1)) hIL hpt

instance instFactCoercivityAtInfinity [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] :
    Fact CoerciveOutsideUnitDisk := ⟨coerciveOutsideUnitDisk_holds⟩

end MonopoleEquations
