import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelPairingLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

variable [MeasurableSpace X]

theorem integral_eq_of_frame_eq {G G' : OrthonormalFrameMetric 𝒜} (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  simp only [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure, h]

theorem l2Inner_metric_eq {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (u v : 𝒜.LocalFamily W) : (B'.metric M t).l2Inner u v = (M t).l2Inner u v := by
  have he : (B'.metric M t).frameGeometry.frame = (M t).frameGeometry.frame := rfl
  exact integral_eq_of_frame_eq he _

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by show f a x * g a x = f b _ * g b _; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem sq_integral_inner_le {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) {κ : TransitionCocycle 𝒜 W} (hA : TransitionCocycle.SmoothSectionCalculus G κ κ) (hV : κ.IsOrthogonalCocycle)
    {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    (G.integral fun a x => ⟪u a x, v a x⟫) ^ 2 ≤
      (G.integral fun a x => ‖u a x‖ ^ 2) * G.integral fun a x => ‖v a x‖ ^ 2 := by
  have hnu := (hA.isSmooth_norm_sq hV hu).1
  have hnv := (hA.isSmooth_norm_sq hV hv).1
  have hin := (hA.isSmooth_inner hV hu hv).1
  have hp := isContinuous_mul hnu hnv
  have hcs := hG.integral_mul_sq_le_mul_integral_sq hnu hnv
  have h1 : (G.integral fun a x => ⟪u a x, v a x⟫) ≤ G.integral fun a x => ‖u a x‖ * ‖v a x‖ :=
    hG.integral_mono hin hp fun a x _ => real_inner_le_norm _ _
  have hc : 𝒜.IsContinuous fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => (-1 : ℝ) := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩
  have h2 : (G.integral fun a x => (-1) * (‖u a x‖ * ‖v a x‖)) ≤ G.integral fun a x => ⟪u a x, v a x⟫ :=
    hG.integral_mono (isContinuous_mul hc hp) hin fun a x _ => by
      have := abs_real_inner_le_norm (u a x) (v a x)
      have := neg_abs_le ⟪u a x, v a x⟫
      linarith
  rw [hG.integral_const_mul] at h2
  exact (sq_le_sq' (by linarith) h1).trans hcs

theorem eq_zero_of_integral_norm_sq_nonpos {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) {κ : TransitionCocycle 𝒜 W} (hA : TransitionCocycle.SmoothSectionCalculus G κ κ) (hV : κ.IsOrthogonalCocycle)
    {u : 𝒜.LocalFamily W} (hu : u ∈ κ.smoothSections) (h : (G.integral fun a x => ‖u a x‖ ^ 2) ≤ 0) : u = 0 := by
  have hu' : κ.IsSmoothSection u ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u a x = 0 := hu
  have hz := hG.eq_zero_of_integral_nonpos (hA.isSmooth_norm_sq hV hu'.1).2.1 (fun a x _ => by positivity) h
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have := hz a x hx
    simpa using this
  · exact hu'.2 a x hx

theorem integral_norm_sq_nonneg {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) (u : 𝒜.LocalFamily W) : 0 ≤ G.integral fun a x => ‖u a x‖ ^ 2 :=
  hG.integral_nonneg fun a x _ => by positivity

theorem integral_norm_smul_sq {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) (k : ℝ) (u : 𝒜.LocalFamily W) :
    (G.integral fun a x => ‖k • u a x‖ ^ 2) = k ^ 2 * G.integral fun a x => ‖u a x‖ ^ 2 := by
  rw [← hG.integral_const_mul]
  congr 1
  funext a x
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
end

theorem cokernelSection_smul (k : ℝ) (y : 𝒜.LocalFamily (EquationFibre r s V)) (h : 𝒜.LocalFamily V) :
    cokernelSection (fun a x => k • y a x) (fun a x => k • h a x) = fun a x => k • cokernelSection y h a x := by
  funext a x
  simp only [cokernelSection, orthogonalSumMk, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero, WithLp.smul_fst]

section
variable {W1 W2 : Type} [NormedAddCommGroup W1] [InnerProductSpace ℝ W1] [FiniteDimensional ℝ W1]
  [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [FiniteDimensional ℝ W2]

theorem abs_integral_inner_le_of_bounds {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) {κ : TransitionCocycle 𝒜 W1} (hA : TransitionCocycle.SmoothSectionCalculus G κ κ) (hV : κ.IsOrthogonalCocycle)
    {u v : 𝒜.LocalFamily W1} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) {K δ ε : ℝ}
    (hK : (G.integral fun a x => ‖u a x‖ ^ 2) ≤ K) (hδ : (G.integral fun a x => ‖v a x‖ ^ 2) ≤ δ)
    (hKδ : K * δ ≤ ε ^ 2) (hε : 0 ≤ ε) : |G.integral fun a x => ⟪u a x, v a x⟫| ≤ ε := by
  apply abs_le_of_sq_le_sq _ hε
  have h0u := integral_norm_sq_nonneg hG u
  have h0v := integral_norm_sq_nonneg hG v
  calc _ ≤ _ := sq_integral_inner_le hG hA hV hu hv
    _ ≤ K * δ := mul_le_mul hK hδ h0v (h0u.trans hK)
    _ ≤ ε ^ 2 := hKδ

theorem integral_inner_sub {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) {κ : TransitionCocycle 𝒜 W1} (hA : TransitionCocycle.SmoothSectionCalculus G κ κ) (hV : κ.IsOrthogonalCocycle)
    {u v w : 𝒜.LocalFamily W1} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) (hw : κ.IsSmoothSection w) :
    (G.integral fun a x => ⟪u a x, (v - w) a x⟫) =
      (G.integral fun a x => ⟪u a x, v a x⟫) - G.integral fun a x => ⟪u a x, w a x⟫ := by
  rw [← hG.integral_sub (hA.isSmooth_inner hV hu hv).1 (hA.isSmooth_inner hV hu hw).1]
  congr 1
  funext a x
  simp [inner_sub_right]

theorem abs_integral_inner_add_le_of_approx {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) {κ1 : TransitionCocycle 𝒜 W1} (hA1 : TransitionCocycle.SmoothSectionCalculus G κ1 κ1)
    (hκ₁orth : κ1.IsOrthogonalCocycle) {κ2 : TransitionCocycle 𝒜 W2} (hA2 : TransitionCocycle.SmoothSectionCalculus G κ2 κ2) (hκ₂orth : κ2.IsOrthogonalCocycle)
    {y yn ly : 𝒜.LocalFamily W1} {h hn lh : 𝒜.LocalFamily W2} (hy : κ1.IsSmoothSection y) (hyn : κ1.IsSmoothSection yn)
    (hly : κ1.IsSmoothSection ly) (hh : κ2.IsSmoothSection h) (hhn : κ2.IsSmoothSection hn) (hlh : κ2.IsSmoothSection lh)
    (hco : (G.integral fun a x => ⟪y a x, ly a x⟫) + (G.integral fun a x => ⟪h a x, lh a x⟫) = 0)
    {K δ ε : ℝ} (hby : (G.integral fun a x => ‖y a x‖ ^ 2) ≤ K) (hbh : (G.integral fun a x => ‖h a x‖ ^ 2) ≤ K)
    (h1 : (G.integral fun a x => ‖(ly - yn) a x‖ ^ 2) ≤ δ) (h2 : (G.integral fun a x => ‖(lh - hn) a x‖ ^ 2) ≤ δ)
    (hKδ : K * δ ≤ (ε / 2) ^ 2) (hε : 0 ≤ ε) :
    |(G.integral fun a x => ⟪h a x, hn a x⟫) + G.integral fun a x => ⟪y a x, yn a x⟫| ≤ ε := by
  have e1 := integral_inner_sub hG hA1 hκ₁orth hy hly hyn
  have e2 := integral_inner_sub hG hA2 hκ₂orth hh hlh hhn
  have s1 : κ1.IsSmoothSection (ly - yn) := hA1.isSmoothSection_sub hly hyn
  have s2 : κ2.IsSmoothSection (lh - hn) := hA2.isSmoothSection_sub hlh hhn
  have b1 := abs_integral_inner_le_of_bounds hG hA1 hκ₁orth hy s1 hby h1 hKδ (by linarith)
  have b2 := abs_integral_inner_le_of_bounds hG hA2 hκ₂orth hh s2 hbh h2 hKδ (by linarith)
  rw [e1] at b1
  rw [e2] at b2
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
end

theorem integral_inner_cokernelSection {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) (y : 𝒜.LocalFamily (EquationFibre r s V)) (h : 𝒜.LocalFamily V)
    (σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (c1 : 𝒜.IsContinuous fun a x => ⟪h a x, (σ a x).fst⟫)
    (c2 : 𝒜.IsContinuous fun a x => ⟪y a x, (orthogonalSumMk (σ a x).snd.snd 0 : EquationFibre r s V)⟫) :
    (G.integral fun a x => ⟪cokernelSection y h a x, σ a x⟫) = (G.integral fun a x => ⟪h a x, (σ a x).fst⟫) +
      G.integral fun a x => ⟪y a x, (orthogonalSumMk (σ a x).snd.snd 0 : EquationFibre r s V)⟫ := by
  rw [← hG.integral_add c1 c2]
  congr 1
  funext a x
  simp [cokernelSection, orthogonalSumMk, WithLp.prod_inner_apply]

theorem isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) {u : 𝒜.LocalFamily (SelfDualTensor W)} (hu : (B.selfDualCocycle κ).IsSmoothSection u) :
    (B'.selfDualCocycle κ).IsSmoothSection u :=
  ⟨hu.1, fun a b x hx => by rw [hu.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩

theorem operator_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : ∀ {o : LinearBundleMap 𝒜 r s V}, o.IsAdmissible B → o.IsAdmissible B'
  | .smulByFunction _, ho => ho
  | .imaginaryQuaternionMul _, ho => isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions h _ ho
  | .selfDualToScalar _, ho => isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions h _ ho
  | .scalarToSelfDual _, ho => isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions h _ ho
  | .couplingScale _, ho => ho
  | .blockProjection _, ho => ho

theorem operatorWord_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : ∀ {w : OperatorWord 𝒜 r s V}, w.IsAdmissible B → w.IsAdmissible B'
  | .field, _ => trivial
  | .constant _, _ => trivial
  | .applyMap _ _, hw => ⟨operator_isAdmissible_of_hasSameSpinTransitions h hw.1, operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.2⟩
  | .momentMap _ _, hw => ⟨operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.1, operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.2⟩
  | .action _ _, hw => ⟨operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.1, operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.2⟩

theorem thickening_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) : p.IsAdmissible B' :=
  ⟨hp.1, fun i => operatorWord_isAdmissible_of_hasSameSpinTransitions h (hp.2.1 i), hp.2.2⟩

end CokernelPairingLimit
end MonopoleEquations
