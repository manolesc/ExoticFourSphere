import MonopoleEquations.ThinTubeGluing.ChartLocalizationSupport
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalizedCurrentCoercivity
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem sum_deriv_mul_eq_inner_covariantDeriv (e : Frame) (g : RealFourSpace → ℝ) (J : RealFourSpace) (x : RealFourSpace) :
    ∑ i, e.directionalDeriv i g x * J i = ⟪covariantDeriv e (0 : Connection ℝ) g x, J⟫ := by
  simp [PiLp.inner_apply, covariantDeriv, covariantDerivAlong, RCLike.inner_apply, mul_comm]

theorem cutoff_sq_mul_sq_le_sub_divergence (e : Frame) {U V : Set RealFourSpace} (hU : IsOpen U) (hV : IsOpen V) {g : RealFourSpace → ℝ} {J : RealFourSpace → RealFourSpace}
    {x : RealFourSpace} (hx : x ∈ U) (hg : ContDiffOn ℝ ∞ g U) (hJ' : ContDiffOn ℝ ∞ (fun y => g y • J y) U)
    (hJ : ContDiffOn ℝ ∞ J V) (hgV : g x ≠ 0 → x ∈ V) {m K F Fs P : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hF : 0 ≤ F) (hFs : 0 ≤ Fs) (hFsF : Fs ≤ F) (hP : 0 ≤ P)
    (hb : g x ≠ 0 → ‖J x‖ ≤ K * Fs * P ∧ m * F ^ 2 ≤ -divergence e (0 : Connection ℝ) J x) :
    m / 2 * (g x ^ 2 * F ^ 2) ≤
      2 * K ^ 2 / m * (‖covariantDeriv e (0 : Connection ℝ) g x‖ ^ 2 * P ^ 2) -
        divergence e (0 : Connection ℝ) (fun y => g y • (g y • J y)) x := by
  have hSC := (Fact.out : ScalarIdentities)
  have hgd : DifferentiableAt ℝ g x := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hJ'd : DifferentiableAt ℝ (fun y => g y • J y) x :=
    (hJ'.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have d1 := hSC.divergence_smul (e := e) (Γ := (0 : Connection ℝ)) hgd hJ'd
  set D := ‖covariantDeriv e (0 : Connection ℝ) g x‖
  by_cases ht : g x = 0
  · have : divergence e (0 : Connection ℝ) (fun y => g y • (g y • J y)) x = 0 := by
      rw [d1]; simp [ht]
    rw [this, ht]
    have : 0 ≤ 2 * K ^ 2 / m * (D ^ 2 * P ^ 2) := by positivity
    simpa using this
  · have hxV := hgV ht
    have hJd : DifferentiableAt ℝ J x := (hJ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
    have d2 := hSC.divergence_smul (e := e) (Γ := (0 : Connection ℝ)) hgd hJd
    obtain ⟨hb1, hb2⟩ := hb ht
    set t := g x
    obtain ⟨s, hsdef⟩ : ∃ s, s = ∑ i, e.directionalDeriv i g x * J x i := ⟨_, rfl⟩
    have hw : divergence e (0 : Connection ℝ) (fun y => g y • (g y • J y)) x =
        2 * t * s + t ^ 2 * divergence e (0 : Connection ℝ) J x := by
      rw [d1, d2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have : ∑ i, e.directionalDeriv i g x * (t * J x i) = t * s := by
        rw [hsdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← hsdef]; ring
    have hs : |s| ≤ D * ‖J x‖ := by
      rw [hsdef, sum_deriv_mul_eq_inner_covariantDeriv]; exact abs_real_inner_le_norm _ _
    have hts : |t * s| ≤ |t| * D * (K * F * P) := by
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (hs.trans ?_) (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left (hb1.trans ?_) (norm_nonneg _)
      gcongr
    have hq : 0 ≤ m / 2 * (|t| * F - 2 / m * K * D * P) ^ 2 := by positivity
    have hexp : m / 2 * (|t| * F - 2 / m * K * D * P) ^ 2 =
        m / 2 * (t ^ 2 * F ^ 2) - 2 * (|t| * D * (K * F * P)) + 2 * K ^ 2 / m * (D ^ 2 * P ^ 2) := by
      have : |t| ^ 2 = t ^ 2 := sq_abs t
      field_simp
      rw [← this]; ring
    have h1 : t ^ 2 * (m * F ^ 2) ≤ t ^ 2 * (-divergence e (0 : Connection ℝ) J x) :=
      mul_le_mul_of_nonneg_left hb2 (sq_nonneg t)
    have h2 : t * s ≤ |t| * D * (K * F * P) := (le_abs_self _).trans hts
    rw [hw]
    linarith [h1, h2, hq, hexp]

end LocalizedCurrentCoercivity
end MonopoleEquations
