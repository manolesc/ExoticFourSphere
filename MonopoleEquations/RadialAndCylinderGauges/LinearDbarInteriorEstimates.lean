import MonopoleEquations.RadialAndCylinderGauges.DbarL2DerivativeBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LocalDbarEstimates
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma contDiffOn_dbar (J : E →L[ℝ] E) {u : ℂ → E} {U : Set ℂ} (hu : ContDiffOn ℝ ∞ u U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (dbar J u) U := by
  have h := hu.fderiv_of_isOpen hU (m := ∞) (by decide)
  exact (h.clm_apply contDiffOn_const).sub (J.contDiff.comp_contDiffOn (h.clm_apply contDiffOn_const))

end

theorem exists_iteratedFDerivBoundedOn_of_linearDbarEqOnBall [Fact DbarInteriorEstimates] (j : ℕ) (K R ρ : ℝ) (h0 : 0 < ρ) (hR : ρ < R) : ∃ C, 0 ≤ C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] E)
    (z₀ : ℂ) (f s : ℂ → E) (Z : ℂ → E →L[ℝ] E) (M : ℝ), LinearDbarEqOnBall j K R J z₀ f s Z M →
    IteratedFDerivBoundedOn j (C * M) f (ball z₀ ρ) := by
  set r1 := ρ + 3 * (R - ρ) / 4 with hr1
  set r2 := ρ + (R - ρ) / 2 with hr2
  obtain ⟨C0, hC0, h1⟩ := exists_setIntegral_sq_iteratedFDerivNorm_le j K R (j + 2) le_rfl r1 (by linarith) (by linarith)
  obtain ⟨Ca, ha⟩ := (Fact.out : DbarInteriorEstimates) r2 r1 (by linarith) (by linarith)
  obtain ⟨Cb, hb⟩ := (Fact.out : DbarInteriorEstimates) ρ r2 h0 (by linarith)
  set c : ℝ := max 1 (max Cb 0 * (max Ca 0 * (16 * C0) ^ 2)) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  refine ⟨2 ^ j * c, by positivity, ?_⟩
  intro E _ _ _ J z₀ f s Z M H i hi z hz
  have hU : IsOpen (ball z₀ R) := isOpen_ball
  have hM := H.bound_nonneg
  have hA : 0 ≤ 16 * C0 * M ^ 2 := by positivity
  have hw : ∀ w : Fin i → Bool, ‖iteratedDirectionalDeriv i w f z‖ ≤ c * M := by
    intro w
    have hg := contDiffOn_iteratedDirectionalDeriv H.contDiffOn_sol hU i w
    have hh := contDiffOn_dbar J hg hU
    have hhh := contDiffOn_dbar J hh hU
    have s1 : ∀ {r}, r < R → ContDiffOn ℝ ∞ (iteratedDirectionalDeriv i w f) (ball z₀ r) := fun hr => hg.mono (ball_subset_ball hr.le)
    have s2 : ∀ {r}, r < R → ContDiffOn ℝ ∞ (dbar J (iteratedDirectionalDeriv i w f)) (ball z₀ r) := fun hr => hh.mono (ball_subset_ball hr.le)
    have sub1 : ∀ y ∈ ball z₀ r1, y ∈ ball z₀ R := fun y hy => ball_subset_ball (by linarith) hy
    have bg : ∫ y in ball z₀ r1, ‖iteratedDirectionalDeriv i w f y‖ ^ 2 ≤ 16 * C0 * M ^ 2 := by
      calc ∫ y in ball z₀ r1, ‖iteratedDirectionalDeriv i w f y‖ ^ 2 ≤ ∫ y in ball z₀ r1, iteratedFDerivNorm i f y ^ 2 :=
            setIntegral_mono_on (integrableOn_ball_of_continuousOn_ball (hg.continuousOn.norm.pow 2) (by linarith))
              (integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU i) (by linarith)) measurableSet_ball
              (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedDirectionalDeriv_le H.contDiffOn_sol hU i w (sub1 y hy)) 2)
        _ ≤ C0 * M ^ 2 := h1 E J z₀ f s Z M H i (by omega)
        _ ≤ _ := by nlinarith [sq_nonneg M]
    have bh : ∫ y in ball z₀ r1, ‖dbar J (iteratedDirectionalDeriv i w f) y‖ ^ 2 ≤ 16 * C0 * M ^ 2 := by
      calc ∫ y in ball z₀ r1, ‖dbar J (iteratedDirectionalDeriv i w f) y‖ ^ 2 ≤ ∫ y in ball z₀ r1, 4 * iteratedFDerivNorm (i + 1) f y ^ 2 :=
            setIntegral_mono_on (integrableOn_ball_of_continuousOn_ball (hh.continuousOn.norm.pow 2) (by linarith))
              ((integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU (i + 1)) (by linarith)).const_mul 4) measurableSet_ball
              (fun y hy => by
                have := norm_dbar_iteratedDirectionalDeriv_le H.isOrthogonalComplexStructure H.contDiffOn_sol hU i w (sub1 y hy)
                have h0 := norm_nonneg (dbar J (iteratedDirectionalDeriv i w f) y)
                nlinarith)
        _ = 4 * ∫ y in ball z₀ r1, iteratedFDerivNorm (i + 1) f y ^ 2 := integral_const_mul _ _
        _ ≤ 4 * (C0 * M ^ 2) := by gcongr; exact h1 E J z₀ f s Z M H (i + 1) (by omega)
        _ ≤ _ := by nlinarith [sq_nonneg M]
    have bhh : ∫ y in ball z₀ r1, ‖dbar J (dbar J (iteratedDirectionalDeriv i w f)) y‖ ^ 2 ≤ 16 * C0 * M ^ 2 := by
      calc ∫ y in ball z₀ r1, ‖dbar J (dbar J (iteratedDirectionalDeriv i w f)) y‖ ^ 2 ≤ ∫ y in ball z₀ r1, 16 * iteratedFDerivNorm (i + 2) f y ^ 2 :=
            setIntegral_mono_on (integrableOn_ball_of_continuousOn_ball (hhh.continuousOn.norm.pow 2) (by linarith))
              ((integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU (i + 2)) (by linarith)).const_mul 16) measurableSet_ball
              (fun y hy => by
                have := norm_dbar_dbar_iteratedDirectionalDeriv_le H.isOrthogonalComplexStructure H.contDiffOn_sol hU i w (sub1 y hy)
                have h0 := norm_nonneg (dbar J (dbar J (iteratedDirectionalDeriv i w f)) y)
                nlinarith)
        _ = 16 * ∫ y in ball z₀ r1, iteratedFDerivNorm (i + 2) f y ^ 2 := integral_const_mul _ _
        _ ≤ 16 * (C0 * M ^ 2) := by gcongr; exact h1 E J z₀ f s Z M H (i + 2) (by omega)
        _ = _ := by ring
    have Lg := ((ha E J H.isOrthogonalComplexStructure z₀ _ (s1 (by linarith)) _ hA).1 (by
      intro p hp
      rcases hp with rfl | rfl
      · exact ⟨integrableOn_ball_of_continuousOn_ball (hg.continuousOn.norm.pow 2) (by linarith), bg⟩
      · exact ⟨integrableOn_ball_of_continuousOn_ball (hh.continuousOn.norm.pow 2) (by linarith), bh⟩)).2
    have Lh := ((ha E J H.isOrthogonalComplexStructure z₀ _ (s2 (by linarith)) _ hA).1 (by
      intro p hp
      rcases hp with rfl | rfl
      · exact ⟨integrableOn_ball_of_continuousOn_ball (hh.continuousOn.norm.pow 2) (by linarith), bh⟩
      · exact ⟨integrableOn_ball_of_continuousOn_ball (hhh.continuousOn.norm.pow 2) (by linarith), bhh⟩)).2
    set D₄ : ℝ := max Ca 0 * (16 * C0 * M ^ 2) ^ 2 with hD₄
    have hM4n : 0 ≤ D₄ := by positivity
    have P := (hb E J H.isOrthogonalComplexStructure z₀ _ (s1 (by linarith)) D₄ hM4n).2 (by
      intro p hp
      rcases hp with rfl | rfl
      · exact ⟨integrableOn_ball_of_continuousOn_ball (hg.continuousOn.norm.pow 4) (by linarith),
          Lg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
      · exact ⟨integrableOn_ball_of_continuousOn_ball (hh.continuousOn.norm.pow 4) (by linarith),
          Lh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) z hz
    have hpow₄ : ‖iteratedDirectionalDeriv i w f z‖ ^ 4 ≤ (c * M) ^ 4 := by
      have e1 : Cb * D₄ ≤ max Cb 0 * D₄ := mul_le_mul_of_nonneg_right (le_max_left _ _) hM4n
      have e2 : max Cb 0 * D₄ = max Cb 0 * (max Ca 0 * (16 * C0) ^ 2) * M ^ 4 := by rw [hD₄]; ring
      have e3 : max Cb 0 * (max Ca 0 * (16 * C0) ^ 2) * M ^ 4 ≤ c * M ^ 4 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have e4 : c * M ^ 4 ≤ c ^ 4 * M ^ 4 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hc1 (by norm_num)) (by positivity)
      calc ‖iteratedDirectionalDeriv i w f z‖ ^ 4 ≤ Cb * D₄ := P
        _ ≤ c ^ 4 * M ^ 4 := by linarith
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow₄
  have hzR : z ∈ ball z₀ R := ball_subset_ball hR.le hz
  calc ‖iteratedFDeriv ℝ i f z‖ ≤ ∑ w : Fin i → Bool, ‖iteratedDirectionalDeriv i w f z‖ := iteratedFDerivNorm_le_sum_norm_iteratedDirectionalDeriv H.contDiffOn_sol hU i hzR
    _ ≤ ∑ _w : Fin i → Bool, c * M := Finset.sum_le_sum (fun w _ => hw w)
    _ = 2 ^ i * (c * M) := by simp
    _ ≤ 2 ^ j * (c * M) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    _ = _ := by ring

end LocalDbarEstimates

open LocalDbarEstimates

theorem linearDbarInteriorEstimates [Fact DbarInteriorEstimates] : LinearDbarInteriorEstimates := by
  intro j ρ ρ' K h0 hρ
  obtain ⟨C1, _, h1⟩ := exists_setIntegral_sq_iteratedFDerivNorm_le j K ρ' (j + 2) le_rfl ρ h0 hρ
  obtain ⟨C2, _, h2⟩ := exists_iteratedFDerivBoundedOn_of_linearDbarEqOnBall j K ρ' ρ h0 hρ
  refine ⟨max C1 C2, ?_⟩
  intro E _ _ _ J hJ z₀ f s Z M hf hs hZ hK heq hfM hM hsM
  have H : LinearDbarEqOnBall j K ρ' J z₀ f s Z M := ⟨hJ, hf, hs, hZ, hK, heq, hfM.1, hfM.2, hM, hsM⟩
  exact ⟨fun i hi z hz => (h2 E J z₀ f s Z M H i hi z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM),
    fun i hi => (h1 E J z₀ f s Z M H i hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg M))⟩

instance instFactLinearDbarInteriorEstimates [Fact DbarInteriorEstimates] : Fact LinearDbarInteriorEstimates := ⟨linearDbarInteriorEstimates⟩

end MonopoleEquations
