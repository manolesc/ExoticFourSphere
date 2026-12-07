import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeResolution
variable {r s : ℕ} {ι : Type}

theorem smoothConvergenceOn_mono {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U U' : Set E} {f : ι → E → W} {g : E → W}
    (h : TendstoSmoothLocally l U f g) (hU' : IsOpen U') (hs : U' ⊆ U) : TendstoSmoothLocally l U' f g :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx k => h.tendsto_iteratedFDeriv x (hs hx) k⟩

theorem exists_tendsto_eq_affineRescale {l : Filter ι} (zv zu : ι → RealFourSpace) (lamu : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (att : RealFourSpace) (hL : Tendsto L l (𝓝 L₀)) (hinv : L₀.IsInvertible)
    (hpos : ∀ᶠ n in l, 0 < lamu n)
    (hnear : Tendsto (fun n => ‖zv n - affineRescale (zu n) (lamu n) (L n) att‖ / lamu n) l (𝓝 0)) :
    ∃ y : ι → RealFourSpace, Tendsto y l (𝓝 att) ∧ ∀ᶠ n in l, zv n = affineRescale (zu n) (lamu n) (L n) (y n) := by
  obtain ⟨e0, rfl⟩ := hinv
  set c := ‖((e0.symm : RealFourSpace ≃L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace)‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hinvev : ∀ᶠ n in l, (L n).IsInvertible := by
    filter_upwards [hL (ContinuousLinearEquiv.nhds e0)] with n hn
    obtain ⟨e1, he1⟩ := hn
    exact ⟨e1, he1⟩
  have hclose : ∀ᶠ n in l, c * ‖L n - (e0 : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ 1 / 2 := by
    have h0 : Tendsto (fun n => c * ‖L n - (e0 : RealFourSpace →L[ℝ] RealFourSpace)‖) l (𝓝 (c * 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hL).const_mul c
    rw [mul_zero] at h0
    exact h0.eventually (ge_mem_nhds (by norm_num))
  have hlow : ∀ᶠ n in l, ∀ w : RealFourSpace, ‖w‖ ≤ 2 * c * ‖L n w‖ := by
    filter_upwards [hclose] with n hn w
    have h1 : ‖w‖ ≤ c * ‖(e0 : RealFourSpace →L[ℝ] RealFourSpace) w‖ := by
      have := ((e0.symm : RealFourSpace ≃L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace).le_opNorm (e0 w)
      simpa using this
    have h2 : ‖(e0 : RealFourSpace →L[ℝ] RealFourSpace) w‖ ≤ ‖L n w‖ + ‖L n - (e0 : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖w‖ := by
      have h5 := (L n - (e0 : RealFourSpace →L[ℝ] RealFourSpace)).le_opNorm w
      have h3 : (e0 : RealFourSpace →L[ℝ] RealFourSpace) w = L n w - (L n - (e0 : RealFourSpace →L[ℝ] RealFourSpace)) w := by simp
      rw [h3]
      exact (norm_sub_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 hc0
    have h6 := mul_le_mul_of_nonneg_right hn (norm_nonneg w)
    nlinarith
  refine ⟨fun n => (L n).inverse ((lamu n)⁻¹ • (zv n - zu n)), ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n => 2 * c * (‖zv n - affineRescale (zu n) (lamu n) (L n) att‖ / lamu n)) l
        (𝓝 (2 * c * 0)) := hnear.const_mul _
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [hlow, hinvev, hpos] with n hlw hinv hp
    refine (hlw _).trans (le_of_eq ?_)
    congr 1
    rw [map_sub, hinv.self_apply_inverse]
    have hs : (lamu n)⁻¹ • (zv n - zu n) - L n att =
        (lamu n)⁻¹ • (zv n - affineRescale (zu n) (lamu n) (L n) att) := by
      simp only [affineRescale, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
      abel
    rw [hs, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_eq_div]
  · filter_upwards [hinvev, hpos] with n hinv hp
    simp only [affineRescale]
    rw [hinv.self_apply_inverse, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    abel

theorem norm_fieldStrength_le_sqrt {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ}
    (h : JetDensityControl C K e A U j) : ∀ x ∈ U, ‖fieldStrength e A x‖ ≤ √(j 0 x) := by
  intro x hx
  have hd := h.iteratedDerivNormSq_fieldStrength_le 0 x hx
  have h2 : ‖fieldStrength e A x‖ ^ 2 ≤ j 0 x := by
    refine le_trans (le_of_eq ?_) hd
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]
  simpa [abs_of_nonneg (norm_nonneg _)] using Real.abs_le_sqrt h2

theorem neckCondition_of_le [Fact NeckEstimates] {l : Filter ι} (f f' : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam ρ : ι → ℝ)
    (x₀ : RealFourSpace) (τ : ℝ) (hτ : 0 < τ) (hz : Tendsto z l (𝓝 x₀))
    (hp : ∀ᶠ n in l, 0 < lam n ∧ 0 < ρ n ∧ ρ n ≤ 1) (hN : NeckPointwiseDecay l f z lam ρ)
    (hf : ∀ᶠ n in l, ∀ x ∈ ball x₀ τ, f' n x ≤ f n x) : NeckPointwiseDecay l f' z lam ρ := by
  have hNC := (Fact.out : NeckEstimates) ι l f z lam ρ (hp.mono fun n h => ⟨h.1, h.2.1⟩) hN
  refine hNC.2.2 f' z lam ρ id x₀ τ 1 1 hτ one_pos zero_le_one (fun x _ y _ => by simp) hz
    ((hp.and hf).mono fun n hn => ⟨hn.1.1, hn.1.2.1, by simp, by simp, by simpa using hn.1.2.2,
      by simp [hn.1.1.le], fun x hx => by simpa using hn.2 x hx⟩)

theorem eight_pi_sq_le_energy_or_eq_zero [Fact EnergyDensityProperties] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual)
    (hq : ∃ μ : ℕ, v.energy = 8 * Real.pi ^ 2 * μ) :
    8 * Real.pi ^ 2 ≤ v.energy ∨ (v.energy = 0 ∧ ∀ y, v.energyDensity y = 0) := by
  obtain ⟨μ, hμ⟩ := hq
  obtain ⟨-, -, -, h4, -, -, -, -, -, h10, -⟩ := (Fact.out : EnergyDensityProperties) r s V P 0 hP v hv
  rcases Nat.eq_zero_or_pos μ with h0 | h0
  · right
    have hm : v.energy = 0 := by rw [hμ, h0]; simp
    refine ⟨hm, fun y => ?_⟩
    rw [← h4 y, h10.1 hm y, norm_zero]
    norm_num
  · left
    rw [hμ]
    have h1 : (1 : ℝ) ≤ μ := by exact_mod_cast h0
    exact le_mul_of_one_le_right (by positivity) h1

end BubbleTreeResolution
end MonopoleEquations
