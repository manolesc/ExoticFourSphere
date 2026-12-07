import MonopoleEquations.ExponentialDecay.SourceTermExpBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

lemma continuous_vertical_line_of_continuousOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : ℂ → A} {s s₁ : ℝ}
    (hF : ContinuousOn F (leftHalfPlane s₁)) (hs : s < s₁) : Continuous (fun θ : ℝ => F (s + θ * Complex.I)) :=
  hF.comp_continuous (by fun_prop) fun θ => ofReal_add_mul_I_mem_leftHalfPlane θ hs

lemma pairFst_twistedDerivAlongImag_diagonalMap {F : ℂ → GaugeAlgebraPair} {w : ℂ} (hF : DifferentiableAt ℝ F w) (L : GaugeAlgebra →L[ℝ] GaugeAlgebra) :
    pairFst (twistedDerivAlongImag (diagonalMap L) F w) = twistedDerivAlongImag L (fun x => pairFst (F x)) w := by
  simp only [twistedDerivAlongImag, derivAlongImag, map_sub, fderiv_continuousLinearMap_comp_apply pairFst hF, pairFst_diagonalMap]

lemma pairSnd_twistedDerivAlongImag_diagonalMap {F : ℂ → GaugeAlgebraPair} {w : ℂ} (hF : DifferentiableAt ℝ F w) (L : GaugeAlgebra →L[ℝ] GaugeAlgebra) :
    pairSnd (twistedDerivAlongImag (diagonalMap L) F w) = twistedDerivAlongImag L (fun x => pairSnd (F x)) w := by
  simp only [twistedDerivAlongImag, derivAlongImag, map_sub, fderiv_continuousLinearMap_comp_apply pairSnd hF, pairSnd_diagonalMap]

lemma twistedDerivAlongImag_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F G : ℂ → A} {w : ℂ}
    (h : F =ᶠ[𝓝 w] G) (L : A →L[ℝ] A) : twistedDerivAlongImag L F w = twistedDerivAlongImag L G w := by
  simp only [twistedDerivAlongImag, derivAlongImag, h.fderiv_eq, h.eq_of_nhds]

lemma sliceSqNormIntegral_eq_add_of_components {F : ℂ → GaugeAlgebraPair} {F1 F2 : ℂ → GaugeAlgebra} {s : ℝ}
    (h1 : ∀ θ : ℝ, pairFst (F (s + θ * Complex.I)) = F1 (s + θ * Complex.I))
    (h2 : ∀ θ : ℝ, pairSnd (F (s + θ * Complex.I)) = F2 (s + θ * Complex.I))
    (c1 : Continuous (fun θ : ℝ => F1 (s + θ * Complex.I)))
    (c2 : Continuous (fun θ : ℝ => F2 (s + θ * Complex.I))) : sliceSqNormIntegral F s = sliceSqNormIntegral F1 s + sliceSqNormIntegral F2 s := by
  unfold sliceSqNormIntegral
  rw [← intervalIntegral.integral_add (f := fun θ : ℝ => ‖F1 (s + θ * Complex.I)‖ ^ 2)
    (g := fun θ : ℝ => ‖F2 (s + θ * Complex.I)‖ ^ 2) ((c1.norm.pow 2).intervalIntegrable _ _)
    ((c2.norm.pow 2).intervalIntegrable _ _)]
  congr 1; funext θ
  rw [norm_sq_eq_pairFst_add_pairSnd, h1, h2]

lemma sliceSqNormIntegral_le_twistedDeriv_of_higgsSpectralGap [Fact HiggsSpectralGap] {τ : ℝ} {y : Fin 4 → ℝ} (hg : AdmissibleExponentsAt τ y) {a : ℂ → GaugeAlgebra}
    (ha : ContDiffOn ℝ ∞ a (leftHalfPlane (1 / 2))) (hp : ∀ w ∈ leftHalfPlane (1 / 2), a w = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (a (w + Real.pi * Complex.I)))
    {s : ℝ} (hs : s < 1 / 2) :
    (1 / 2) ^ 2 * sliceSqNormIntegral (twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) a) s ≤ sliceSqNormIntegral (twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) a)) s := by
  set Y := InfinitesimalGaugeAlgebra.bracket (torusVector y)
  have ho := isOpen_leftHalfPlane (1 / 2)
  have hβ : ContDiffOn ℝ ∞ (twistedDerivAlongImag Y a) (leftHalfPlane (1 / 2)) := contDiffOn_twistedDerivAlongImag ho ha Y
  have hda : ∀ θ : ℝ, DifferentiableAt ℝ a (s + θ * Complex.I) := fun θ =>
    (contDiffAt_of_contDiffOn_of_mem ho ha (ofReal_add_mul_I_mem_leftHalfPlane θ hs)).differentiableAt (by simp)
  have hdβ : ∀ θ : ℝ, DifferentiableAt ℝ (twistedDerivAlongImag Y a) (s + θ * Complex.I) := fun θ =>
    (contDiffAt_of_contDiffOn_of_mem ho hβ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)).differentiableAt (by simp)
  have hφ : ContDiff ℝ 2 (fun θ : ℝ => a (s + θ * Complex.I)) := by
    have := (ha.of_le (natCast_le_infty 2)).comp_contDiff (f := fun θ : ℝ => (s : ℂ) + θ * Complex.I)
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
      (fun θ => ofReal_add_mul_I_mem_leftHalfPlane θ hs)
    exact this
  have hper : ∀ θ : ℝ, a (s + θ * Complex.I) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (a (s + (θ + Real.pi : ℝ) * Complex.I)) := by
    intro θ
    rw [hp _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)]
    congr 2; push_cast; ring
  have hψ : ∀ θ : ℝ, twistedDerivAlongImag Y a (s + θ * Complex.I) =
      deriv (fun θ : ℝ => a (s + θ * Complex.I)) θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (a (s + θ * Complex.I)) := by
    intro θ
    rw [(hasDerivAt_comp_vertical_line (hda θ)).deriv]; rfl
  have key := (Fact.out : HiggsSpectralGap) τ y hg _ _ hφ hper hψ
  have e2 : ∀ θ : ℝ, deriv (fun θ : ℝ => twistedDerivAlongImag Y a (s + θ * Complex.I)) θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (twistedDerivAlongImag Y a (s + θ * Complex.I))
      = twistedDerivAlongImag Y (twistedDerivAlongImag Y a) (s + θ * Complex.I) := by
    intro θ
    rw [(hasDerivAt_comp_vertical_line (hdβ θ)).deriv]; rfl
  simp only [e2] at key
  exact key

theorem sliceSqNormIntegral_connectionPairOf_le_of_higgsSpectralGap [Fact HiggsSpectralGap] {τ : ℝ} {y : Fin 4 → ℝ} (hg : AdmissibleExponentsAt τ y) {u : ℂ → FieldSpace}
    (hu : ContDiffOn ℝ ∞ u (leftHalfPlane (1 / 2)))
    (hp1 : ∀ w ∈ leftHalfPlane (1 / 2), firstFiberPotential u w = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (firstFiberPotential u (w + Real.pi * Complex.I)))
    (hp3 : ∀ w ∈ leftHalfPlane (1 / 2), secondFiberPotential u w = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (secondFiberPotential u (w + Real.pi * Complex.I))) :
    ∀ s < 0, (1 / 2) ^ 2 * sliceSqNormIntegral (twistedDerivAlongImag (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u)) s ≤
      sliceSqNormIntegral (twistedDerivAlongImag (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (twistedDerivAlongImag (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u))) s := by
  intro s hs0
  have hs : s < 1 / 2 := by linarith
  set Y := InfinitesimalGaugeAlgebra.bracket (torusVector y)
  have ho := isOpen_leftHalfPlane (1 / 2)
  have ha1 : ContDiffOn ℝ ∞ (firstFiberPotential u) (leftHalfPlane (1 / 2)) := connectionComponentOne.contDiff.comp_contDiffOn hu
  have ha3 : ContDiffOn ℝ ∞ (secondFiberPotential u) (leftHalfPlane (1 / 2)) := connectionComponentThree.contDiff.comp_contDiffOn hu
  have hβ1 := contDiffOn_twistedDerivAlongImag ho ha1 Y
  have hβ3 := contDiffOn_twistedDerivAlongImag ho ha3 Y
  have hb : ContDiffOn ℝ ∞ (connectionPairOf u) (leftHalfPlane (1 / 2)) := connectionFirstThirdComponents.contDiff.comp_contDiffOn hu
  have hβ := contDiffOn_twistedDerivAlongImag ho hb (diagonalMap Y)
  have hdu : ∀ w ∈ leftHalfPlane (1 / 2), DifferentiableAt ℝ u w := fun w hw =>
    (contDiffAt_of_contDiffOn_of_mem ho hu hw).differentiableAt (by simp)
  have hdβ : ∀ w ∈ leftHalfPlane (1 / 2), DifferentiableAt ℝ (twistedDerivAlongImag (diagonalMap Y) (connectionPairOf u)) w := fun w hw =>
    (contDiffAt_of_contDiffOn_of_mem ho hβ hw).differentiableAt (by simp)
  have ev1 : ∀ w ∈ leftHalfPlane (1 / 2), (fun x => pairFst (twistedDerivAlongImag (diagonalMap Y) (connectionPairOf u) x)) =ᶠ[𝓝 w] twistedDerivAlongImag Y (firstFiberPotential u) := fun w hw =>
    Filter.eventually_of_mem (ho.mem_nhds hw) fun x hx => pairFst_twistedDerivAlongImag_connectionPairOf (hdu x hx) y
  have ev3 : ∀ w ∈ leftHalfPlane (1 / 2), (fun x => pairSnd (twistedDerivAlongImag (diagonalMap Y) (connectionPairOf u) x)) =ᶠ[𝓝 w] twistedDerivAlongImag Y (secondFiberPotential u) := fun w hw =>
    Filter.eventually_of_mem (ho.mem_nhds hw) fun x hx => pairSnd_twistedDerivAlongImag_connectionPairOf (hdu x hx) y
  have s1 : sliceSqNormIntegral (twistedDerivAlongImag (diagonalMap Y) (connectionPairOf u)) s = sliceSqNormIntegral (twistedDerivAlongImag Y (firstFiberPotential u)) s + sliceSqNormIntegral (twistedDerivAlongImag Y (secondFiberPotential u)) s :=
    sliceSqNormIntegral_eq_add_of_components (fun θ => pairFst_twistedDerivAlongImag_connectionPairOf (hdu _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)) y) (fun θ => pairSnd_twistedDerivAlongImag_connectionPairOf (hdu _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)) y)
      (continuous_vertical_line_of_continuousOn hβ1.continuousOn hs) (continuous_vertical_line_of_continuousOn hβ3.continuousOn hs)
  have s2 : sliceSqNormIntegral (twistedDerivAlongImag (diagonalMap Y) (twistedDerivAlongImag (diagonalMap Y) (connectionPairOf u))) s =
      sliceSqNormIntegral (twistedDerivAlongImag Y (twistedDerivAlongImag Y (firstFiberPotential u))) s + sliceSqNormIntegral (twistedDerivAlongImag Y (twistedDerivAlongImag Y (secondFiberPotential u))) s := by
    refine sliceSqNormIntegral_eq_add_of_components (fun θ => ?_) (fun θ => ?_) (continuous_vertical_line_of_continuousOn (contDiffOn_twistedDerivAlongImag ho hβ1 Y).continuousOn hs)
      (continuous_vertical_line_of_continuousOn (contDiffOn_twistedDerivAlongImag ho hβ3 Y).continuousOn hs)
    · rw [pairFst_twistedDerivAlongImag_diagonalMap (hdβ _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)) Y]; exact twistedDerivAlongImag_congr (ev1 _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)) Y
    · rw [pairSnd_twistedDerivAlongImag_diagonalMap (hdβ _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)) Y]; exact twistedDerivAlongImag_congr (ev3 _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)) Y
  rw [s1, s2, mul_add]
  exact add_le_add (sliceSqNormIntegral_le_twistedDeriv_of_higgsSpectralGap hg ha1 hp1 hs) (sliceSqNormIntegral_le_twistedDeriv_of_higgsSpectralGap hg ha3 hp3 hs)

end CylinderHigherDerivBounds
end MonopoleEquations
