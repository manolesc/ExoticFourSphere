import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionPullbackExtension

variable {r s : ℕ}

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have : VectorField.lieBracket ℝ (Frame.flat.basisVector i) (Frame.flat.basisVector j) x = 0 := by
    have hv : ∀ a, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun a => rfl
    simp [VectorField.lieBracket, hv]
  simp [Frame.structureCoeff, this]

theorem gaugeTransform_congr_of_eventuallyEq (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {x : RealFourSpace}
    (h : g =ᶠ[𝓝 x] g') : gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem gaugeTransform_congr_of_apply_eq (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {x : RealFourSpace}
    (h : A x = A' x) : gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp only [gaugeTransform, h]

theorem iteratedCovariantDerivAlong_eq_zero_of_eqOn_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {u : RealFourSpace → W} (hu : ∀ y ∈ U, u y = 0) :
    ∀ (I : List (Fin 4)) (y : RealFourSpace), y ∈ U → iteratedCovariantDerivAlong e Γ I u y = 0
  | [], y, hy => hu y hy
  | i :: I, y, hy => by
      have h : iteratedCovariantDerivAlong e Γ I u =ᶠ[𝓝 y] fun _ => (0 : W) :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => iteratedCovariantDerivAlong_eq_zero_of_eqOn_zero e Γ hU hu I z hz
      show covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I u) y = 0
      simp only [covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds, map_zero, add_zero]
      simp

abbrev ZeroSpace : Type := EuclideanSpace ℝ (Fin 0)

theorem zeroSpace_eq_zero (v : ZeroSpace) : v = 0 := by
  ext i; exact Fin.elim0 i

theorem norm_zeroSpace (v : ZeroSpace) : ‖v‖ = 0 := by rw [zeroSpace_eq_zero v, norm_zero]

instance instSubsingletonContinuousLinearMapZeroSpace : Subsingleton (ZeroSpace →L[ℝ] ZeroSpace) :=
  ⟨fun f g => by ext v; rw [zeroSpace_eq_zero (f v), zeroSpace_eq_zero (g v)]⟩

def trivialRepresentation (r s : ℕ) : QuaternionicRepresentation r s ZeroSpace := ⟨0, fun _ => 1⟩

theorem trivialRepresentation_isQuaternionicUnitary : (trivialRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := Subsingleton.elim _ _
  quaternionMul_mul := fun _ _ => Subsingleton.elim _ _
  inner_quaternionMul_left := fun _ v w => by rw [zeroSpace_eq_zero v, zeroSpace_eq_zero w]; simp
  contDiff_groupAction := contDiff_const
  groupAction_one := rfl
  groupAction_mul := fun _ _ => Subsingleton.elim _ _
  inner_groupAction_left := fun _ v w => by rw [zeroSpace_eq_zero v, zeroSpace_eq_zero w]; simp
  groupAction_commute_quaternionMul := fun _ _ => Subsingleton.elim _ _

def shrinkingFactor (w : RealFourSpace) : ℝ := Real.sqrt (1 + 64 * Real.smoothTransition (256 * ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2)
def radialRescale (w : RealFourSpace) : RealFourSpace := (shrinkingFactor w)⁻¹ • w

theorem one_le_one_add_smoothTransition_mul_sq (w : RealFourSpace) : 1 ≤ 1 + 64 * Real.smoothTransition (256 * ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2 := by
  have := Real.smoothTransition.nonneg (256 * ‖w‖ ^ 2 - 1)
  have : 0 ≤ 64 * Real.smoothTransition (256 * ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2 := by positivity
  linarith

theorem one_le_shrinkingFactor (w : RealFourSpace) : 1 ≤ shrinkingFactor w := by
  rw [shrinkingFactor, Real.one_le_sqrt]; exact one_le_one_add_smoothTransition_mul_sq w

theorem shrinkingFactor_pos (w : RealFourSpace) : 0 < shrinkingFactor w := lt_of_lt_of_le one_pos (one_le_shrinkingFactor w)

theorem contDiff_radialRescale : ContDiff ℝ ∞ radialRescale := by
  have h1 : ContDiff ℝ ∞ fun w : RealFourSpace => ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun w : RealFourSpace =>
      1 + 64 * Real.smoothTransition (256 * ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2 :=
    contDiff_const.add ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul h1).sub contDiff_const))).mul h1)
  have h3 : ContDiff ℝ ∞ shrinkingFactor := h2.sqrt fun w => (lt_of_lt_of_le one_pos (one_le_one_add_smoothTransition_mul_sq w)).ne'
  exact (h3.inv fun w => (shrinkingFactor_pos w).ne').smul contDiff_id

theorem radialRescale_eq_of_norm_lt {w : RealFourSpace} (hw : ‖w‖ < 1 / 16) : radialRescale w = w := by
  have h0 : Real.smoothTransition (256 * ‖w‖ ^ 2 - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have : ‖w‖ ^ 2 < (1 / 16) ^ 2 := by
      have := norm_nonneg w
      nlinarith
    nlinarith
  simp [radialRescale, shrinkingFactor, h0]

theorem radialRescale_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : radialRescale w ≠ 0 :=
  smul_ne_zero (inv_ne_zero (shrinkingFactor_pos w).ne') hw

theorem norm_radialRescale_lt (w : RealFourSpace) : ‖radialRescale w‖ < 1 / 4 := by
  have hn : ‖radialRescale w‖ = (shrinkingFactor w)⁻¹ * ‖w‖ := by
    rw [radialRescale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (shrinkingFactor_pos w))]
  rw [hn]
  by_cases hw : ‖w‖ < 1 / 4
  · have : (shrinkingFactor w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_shrinkingFactor w)
    have := norm_nonneg w
    nlinarith
  · push Not at hw
    have h1 : Real.smoothTransition (256 * ‖w‖ ^ 2 - 1) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      nlinarith
    have hd : 4 * ‖w‖ < shrinkingFactor w := by
      rw [shrinkingFactor, h1, Real.lt_sqrt (by positivity)]
      nlinarith
    rw [inv_mul_lt_iff₀ (shrinkingFactor_pos w)]
    linarith

theorem mapsTo_radialRescale : MapsTo radialRescale ({0}ᶜ : Set RealFourSpace) (ball 0 (1 / 4) \ {0}) := fun w hw =>
  ⟨mem_ball_zero_iff.2 (norm_radialRescale_lt w), radialRescale_ne_zero hw⟩

theorem radialRescale_eventuallyEq_id {w : RealFourSpace} (hw : ‖w‖ < 1 / 16) : radialRescale =ᶠ[𝓝 w] id := by
  have : ball (0 : RealFourSpace) (1 / 16) ∈ 𝓝 w := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  exact Filter.eventually_of_mem this fun y hy => radialRescale_eq_of_norm_lt (mem_ball_zero_iff.1 hy)

theorem eq_zero_of_factorNormSq {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)} (h : ∀ f, factorNormSq f w = 0) : w = 0 := by
  ext a α
  have hf := h α.factor
  simp only [factorNormSq, factorInner] at hf
  have hterm : ∀ b, (0 : ℝ) ≤ ∑ β : GaugeAlgebraBasisIndex r s, if β.factor = α.factor then w b β * w b β else 0 :=
    fun b => Finset.sum_nonneg fun β _ => by split_ifs <;> nlinarith [mul_self_nonneg (w b β)]
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm b).1 hf a (Finset.mem_univ _)
  have hβ := (Finset.sum_eq_zero_iff_of_nonneg fun β _ => by
    split_ifs <;> nlinarith [mul_self_nonneg (w a β)]).1 ha α (Finset.mem_univ _)
  simp only [if_true] at hβ
  simpa using mul_self_eq_zero.1 hβ

theorem factorNormSq_zero (f : GaugeFactor r s) : factorNormSq f (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) = 0 := by
  simp [factorNormSq, factorInner]

end InversionPullbackExtension
end MonopoleEquations
