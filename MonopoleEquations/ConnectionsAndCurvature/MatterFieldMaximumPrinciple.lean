import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace MaximumPrincipleBound
variable {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

theorem le_div_of_mul_sq_le {n v S H : ℝ} (hv : 0 < v) (hS : 0 ≤ S) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (h : v * n ^ 2 ≤ (S / 4 + H) * n) : n ≤ (S / 4 + H) / v := by
  rw [le_div_iff₀ hv]
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · have h1 : (n * v) * n ≤ (S / 4 + H) * n := by nlinarith
    exact le_of_mul_le_mul_right h1 h0

theorem neg_mul_norm_sq_le_inner_of_opNorm_le {L : V' →L[ℝ] V'} {H : ℝ} (hL : ‖L‖ ≤ H) (w : V') :
    -(H * ‖w‖ ^ 2) ≤ ⟪L w, w⟫ := by
  have h1 : |⟪L w, w⟫| ≤ ‖L w‖ * ‖w‖ := abs_real_inner_le_norm _ _
  have h2 : ‖L w‖ ≤ H * ‖w‖ := (L.le_opNorm w).trans (by gcongr)
  have h3 : ‖L w‖ * ‖w‖ ≤ H * ‖w‖ * ‖w‖ := by gcongr
  have h4 := neg_abs_le ⟪L w, w⟫
  nlinarith

end MaximumPrincipleBound

theorem matterFieldNormSqBound [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact SolutionTraceSecondDerivNormSqIdentity] [Fact LocalMaxAndSecondDerivInCoordinates] :
    MatterFieldNormSqBound := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B M t η c v S H hP hv hS hH hmu hc hscal hcl a x hx
  have fB : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have fC : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have fA : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  have fS : SolutionTraceSecondDerivNormSqIdentity := @Fact.out SolutionTraceSecondDerivNormSqIdentity _
  have fM : LocalMaxAndSecondDerivInCoordinates := Fact.out
  have hBd : B.HasOrthogonalAssociatedCocycles B.positiveActionCocycle := fB B.positiveActionCocycle hP
  have hCo := fC M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  obtain ⟨-, hC, -⟩ := hCo.isSmooth_norm_sq hBd.positiveActionCocycle_isOrthogonalCocycle hc.isSmoothConfiguration.isSmoothSection
  have hAt := fA 𝒜
  obtain ⟨b, y, hy, hmax⟩ := hAt.exists_forall_le hC a x hx
  have hnb : 𝒜.chartTarget b ∈ 𝓝 y := (hAt.isOpen_chartTarget b).mem_nhds hy
  have hsol := hc.isSolutionOn b
  have hΦ : ContDiffAt ℝ 2 (c.matterField b) y :=
    (hsol.contDiffOn_section.contDiffAt hnb).of_le ENat.LEInfty.out
  have hf : ContDiffAt ℝ 2 (fun z => ‖c.matterField b z‖ ^ 2) y := hΦ.norm_sq ℝ
  have hloc : IsLocalMax (fun z => ‖c.matterField b z‖ ^ 2) y :=
    Filter.eventually_of_mem hnb fun z hz => hmax b z hz
  have hlap := (fM.covariantDeriv_eq_zero_and_nonpos_of_isLocalMax (M.frame_isSmoothOn b) y hy hf hloc).2
  have hB := fS hP (M.frame_isSmoothOn b) hsol y hy
  have h1 := MaximumPrincipleBound.neg_mul_norm_sq_le_inner_of_opNorm_le (hcl b y hy) (c.matterField b y)
  have h2 := hmu (c.matterField b y)
  have h3 := hscal b y hy
  have hn : 0 ≤ ‖c.matterField b y‖ ^ 2 := by positivity
  have h4 : -S * ‖c.matterField b y‖ ^ 2 ≤ (M.frame b).scalarCurvature y * ‖c.matterField b y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h3 hn
  have h5 : 0 ≤ ‖covariantDeriv (M.frame b) (P.positiveSpinorConnection (M.frame b) (c.potential b)) (c.matterField b) y‖ ^ 2 := by positivity
  have hq : v * (‖c.matterField b y‖ ^ 2) ^ 2 ≤ (S / 4 + H) * ‖c.matterField b y‖ ^ 2 := by
    have h6 : ‖c.matterField b y‖ ^ 4 = (‖c.matterField b y‖ ^ 2) ^ 2 := by ring
    rw [h6] at h2
    nlinarith
  exact (hmax a x hx).trans (MaximumPrincipleBound.le_div_of_mul_sq_le hv hS hH hn hq)

instance instFactMatterFieldNormSqBound
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact SolutionTraceSecondDerivNormSqIdentity] [Fact LocalMaxAndSecondDerivInCoordinates] :
    Fact MatterFieldNormSqBound := ⟨matterFieldNormSqBound⟩

end MonopoleEquations
