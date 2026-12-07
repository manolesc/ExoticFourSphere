import MonopoleEquations.CuspNeckDensities.LatticePointLogPoleBump
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.LatticeLogPoleBumps
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

variable {ψ : ℝ → ℝ} {R : ℝ}

lemma latticeBumpSum_add_latticePoint (e₁ e₂ p z : ℂ) (m₀ : ℤ × ℤ) :
    latticeBumpSum ψ R e₁ e₂ p (z + latticePoint e₁ e₂ m₀) = latticeBumpSum ψ R e₁ e₂ p z := by
  unfold latticeBumpSum
  refine Eq.trans (finsum_congr fun m => ?_) (finsum_comp_equiv (Equiv.subRight m₀)
    (f := fun m => logPoleBump ψ R (z - p - latticePoint e₁ e₂ m) + logPoleBump ψ R (z + p - latticePoint e₁ e₂ m)))
  simp only [Equiv.subRight_apply, latticePoint_sub]
  congr 2 <;> ring

lemma latticeBumpSum_neg (e₁ e₂ p z : ℂ) : latticeBumpSum ψ R e₁ e₂ p (-z) = latticeBumpSum ψ R e₁ e₂ p z := by
  unfold latticeBumpSum
  refine Eq.trans (finsum_congr fun m => ?_) (finsum_comp_equiv (Equiv.neg (ℤ × ℤ))
    (f := fun m => logPoleBump ψ R (z - p - latticePoint e₁ e₂ m) + logPoleBump ψ R (z + p - latticePoint e₁ e₂ m)))
  simp only [Equiv.neg_apply, latticePoint_neg]
  rw [add_comm, ← logPoleBump_neg ψ R (-z + p - latticePoint e₁ e₂ m), ← logPoleBump_neg ψ R (-z - p - latticePoint e₁ e₂ m)]
  congr 2 <;> ring

lemma latticeBumpSum_conj (e₁ e₂ p z : ℂ) :
    latticeBumpSum ψ R (conj e₁) (conj e₂) (conj p) (conj z) = latticeBumpSum ψ R e₁ e₂ p z := by
  unfold latticeBumpSum
  refine finsum_congr fun m => ?_
  rw [latticePoint_conj, ← map_sub, ← map_sub, ← map_add, ← map_sub, logPoleBump_conj, logPoleBump_conj]

lemma latticeBumpSum_eq_of_range_latticePoint_eq {e₁ e₂ e₁' e₂' : ℂ} (p : ℂ) (h : (e₂ * conj e₁).im ≠ 0) (h' : (e₂' * conj e₁').im ≠ 0)
    (hr : range (latticePoint e₁' e₂') = range (latticePoint e₁ e₂)) : latticeBumpSum ψ R e₁' e₂' p = latticeBumpSum ψ R e₁ e₂ p := by
  funext z
  unfold latticeBumpSum
  rw [← finsum_mem_range (latticePoint_injective h') (f := fun w => logPoleBump ψ R (z - p - w) + logPoleBump ψ R (z + p - w)),
    ← finsum_mem_range (latticePoint_injective h) (f := fun w => logPoleBump ψ R (z - p - w) + logPoleBump ψ R (z + p - w)), hr]

lemma latticeBumpSum_eq_finset_sum_of_le_norm (hψ : IsSmoothConvexRamp ψ) (hR : 0 < R) {e₁ e₂ p z : ℂ} (s t : Finset (ℤ × ℤ))
    (hs : ∀ m ∉ s, R ≤ ‖z - p - latticePoint e₁ e₂ m‖) (ht : ∀ m ∉ t, R ≤ ‖z + p - latticePoint e₁ e₂ m‖) :
    latticeBumpSum ψ R e₁ e₂ p z = ∑ m ∈ s, logPoleBump ψ R (z - p - latticePoint e₁ e₂ m) +
        ∑ m ∈ t, logPoleBump ψ R (z + p - latticePoint e₁ e₂ m) := by
  unfold latticeBumpSum
  have hs' : Function.support (fun m => logPoleBump ψ R (z - p - latticePoint e₁ e₂ m)) ⊆ ↑s := by
    intro m hm; by_contra hc; exact hm (logPoleBump_eq_zero_of_le_norm hψ hR (hs m hc))
  have ht' : Function.support (fun m => logPoleBump ψ R (z + p - latticePoint e₁ e₂ m)) ⊆ ↑t := by
    intro m hm; by_contra hc; exact hm (logPoleBump_eq_zero_of_le_norm hψ hR (ht m hc))
  rw [finsum_add_distrib (s.finite_toSet.subset hs') (t.finite_toSet.subset ht'),
    finsum_eq_sum_of_support_subset _ hs', finsum_eq_sum_of_support_subset _ ht']

lemma latticeBumpSum_nonneg (hψ : IsSmoothConvexRamp ψ) (e₁ e₂ p z : ℂ) : 0 ≤ latticeBumpSum ψ R e₁ e₂ p z :=
  finsum_nonneg fun _ => add_nonneg (logPoleBump_nonneg hψ _ _) (logPoleBump_nonneg hψ _ _)

lemma latticeBumpSum_eq_zero_of_le_norm (hψ : IsSmoothConvexRamp ψ) (hR : 0 < R) {e₁ e₂ p z : ℂ}
    (h : ∀ m, R ≤ ‖z - p - latticePoint e₁ e₂ m‖ ∧ R ≤ ‖z + p - latticePoint e₁ e₂ m‖) : latticeBumpSum ψ R e₁ e₂ p z = 0 := by
  rw [latticeBumpSum_eq_finset_sum_of_le_norm hψ hR ∅ ∅ (fun m _ => (h m).1) (fun m _ => (h m).2)]
  simp

lemma continuous_im_mul_conj : Continuous fun q : ℂ × ℂ × ℂ × ℂ => (q.2.1 * conj q.1).im :=
  Complex.continuous_im.comp (continuous_snd.fst.mul (Complex.continuous_conj.comp continuous_fst))

lemma norm_le_norm_shift_add_norm_add_norm (z p L : ℂ) : ‖L‖ ≤ ‖z - p - L‖ + ‖z‖ + ‖p‖ ∧ ‖L‖ ≤ ‖z + p - L‖ + ‖z‖ + ‖p‖ := by
  constructor
  · calc ‖L‖ = ‖(z - p) - (z - p - L)‖ := by congr 1; ring
      _ ≤ ‖z - p‖ + ‖z - p - L‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖p‖ + ‖z - p - L‖ := by gcongr; exact norm_sub_le _ _
      _ = _ := by ring
  · calc ‖L‖ = ‖(z + p) - (z + p - L)‖ := by congr 1; ring
      _ ≤ ‖z + p‖ + ‖z + p - L‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖p‖ + ‖z + p - L‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by ring

lemma exists_nhds_le_norm_sub_latticePoint_of_not_mem_squareBox (q₀ : ℂ × ℂ × ℂ × ℂ) (h₀ : (q₀.2.1 * conj q₀.1).im ≠ 0) (R : ℝ) :
    ∃ U ∈ 𝓝 q₀, ∃ N : ℕ, ∀ q ∈ U, ∀ m ∉ squareBox N, R ≤ ‖q.2.2.2 - q.2.2.1 - latticePoint q.1 q.2.1 m‖ ∧
      R ≤ ‖q.2.2.2 + q.2.2.1 - latticePoint q.1 q.2.1 m‖ := by
  set d₀ := |(q₀.2.1 * conj q₀.1).im|
  have hd₀ : 0 < d₀ := abs_pos.mpr h₀
  set E := ‖q₀‖ + 1
  set M := |R| + 2 * E
  refine ⟨{q | d₀ / 2 < |(q.2.1 * conj q.1).im| ∧ ‖q‖ < E}, ?_, ⌈M * E / (d₀ / 2)⌉₊, ?_⟩
  · refine IsOpen.mem_nhds ((isOpen_lt continuous_const (continuous_abs.comp continuous_im_mul_conj)).inter
      (isOpen_lt continuous_norm continuous_const)) ⟨by simp only [d₀]; linarith, by simp [E]⟩
  · rintro q ⟨hq1, hq2⟩ m hm
    have b1 : ‖q.1‖ ≤ E := (norm_fst_le q).trans hq2.le
    have b2 : ‖q.2.1‖ ≤ E := ((norm_fst_le q.2).trans (norm_snd_le q)).trans hq2.le
    have b3 : ‖q.2.2.1‖ ≤ E :=
      (((norm_fst_le q.2.2).trans (norm_snd_le q.2)).trans (norm_snd_le q)).trans hq2.le
    have b4 : ‖q.2.2.2‖ ≤ E :=
      (((norm_snd_le q.2.2).trans (norm_snd_le q.2)).trans (norm_snd_le q)).trans hq2.le
    have hL : M < ‖latticePoint q.1 q.2.1 m‖ := by
      by_contra hc
      exact hm (mem_squareBox_of_norm_latticePoint_le (by linarith) hq1.le b1 b2 (not_lt.mp hc))
    have hl := norm_le_norm_shift_add_norm_add_norm q.2.2.2 q.2.2.1 (latticePoint q.1 q.2.1 m)
    have := le_abs_self R
    constructor <;> linarith [hl.1, hl.2]

lemma isOpen_latticeBumpSumDomain : IsOpen latticeBumpSumDomain := by
  rw [isOpen_iff_mem_nhds]
  rintro q₀ ⟨h₀, hm₀⟩
  obtain ⟨U, hU, N, hN⟩ := exists_nhds_le_norm_sub_latticePoint_of_not_mem_squareBox q₀ h₀ 1
  have e1 : ∀ᶠ q in 𝓝 q₀, (q.2.1 * conj q.1).im ≠ 0 := continuous_im_mul_conj.continuousAt.eventually_ne h₀
  have e2 : ∀ᶠ q in 𝓝 q₀, ∀ m ∈ squareBox N, q.2.2.2 - q.2.2.1 - latticePoint q.1 q.2.1 m ≠ 0 ∧
      q.2.2.2 + q.2.2.1 - latticePoint q.1 q.2.1 m ≠ 0 := by
    rw [eventually_all_finset]
    intro m _
    have c1 : Continuous fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2 - q.2.2.1 - latticePoint q.1 q.2.1 m := by
      unfold latticePoint; fun_prop
    have c2 : Continuous fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2 + q.2.2.1 - latticePoint q.1 q.2.1 m := by
      unfold latticePoint; fun_prop
    exact (c1.continuousAt.eventually_ne (sub_ne_zero.mpr (hm₀ m).1)).and
      (c2.continuousAt.eventually_ne (sub_ne_zero.mpr (hm₀ m).2))
  filter_upwards [hU, e1, e2] with q hqU hq1 hq2
  refine ⟨hq1, fun m => ?_⟩
  by_cases hm : m ∈ squareBox N
  · exact ⟨sub_ne_zero.mp (hq2 m hm).1, sub_ne_zero.mp (hq2 m hm).2⟩
  · have := hN q hqU m hm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, sub_self, norm_zero] at this; linarith [this.1]
    · rw [h, sub_self, norm_zero] at this; linarith [this.2]

lemma contDiffOn_latticeBumpSum (hψ : IsSmoothConvexRamp ψ) (hR : 0 < R) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ × ℂ × ℂ => latticeBumpSum ψ R q.1 q.2.1 q.2.2.1 q.2.2.2) latticeBumpSumDomain := by
  intro q₀ hq₀
  obtain ⟨h₀, hm₀⟩ := hq₀
  obtain ⟨U, hU, N, hN⟩ := exists_nhds_le_norm_sub_latticePoint_of_not_mem_squareBox q₀ h₀ R
  refine ContDiffAt.contDiffWithinAt ?_
  have heq : (fun q : ℂ × ℂ × ℂ × ℂ => latticeBumpSum ψ R q.1 q.2.1 q.2.2.1 q.2.2.2) =ᶠ[𝓝 q₀]
      fun q => ∑ m ∈ squareBox N, (logPoleBump ψ R (q.2.2.2 - q.2.2.1 - latticePoint q.1 q.2.1 m) +
        logPoleBump ψ R (q.2.2.2 + q.2.2.1 - latticePoint q.1 q.2.1 m)) := by
    filter_upwards [hU] with q hq
    rw [latticeBumpSum_eq_finset_sum_of_le_norm hψ hR (squareBox N) (squareBox N) (fun m hm => (hN q hq m hm).1) (fun m hm => (hN q hq m hm).2),
      Finset.sum_add_distrib]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  refine ContDiffAt.sum fun m _ => ContDiffAt.add ?_ ?_
  · have c1 : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2 - q.2.2.1 - latticePoint q.1 q.2.1 m := by
      unfold latticePoint; fun_prop
    exact ContDiffAt.comp (g := logPoleBump ψ R) q₀ (contDiffAt_logPoleBump hψ R (sub_ne_zero.mpr (hm₀ m).1)) c1.contDiffAt
  · have c2 : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2 + q.2.2.1 - latticePoint q.1 q.2.1 m := by
      unfold latticePoint; fun_prop
    exact ContDiffAt.comp (g := logPoleBump ψ R) q₀ (contDiffAt_logPoleBump hψ R (sub_ne_zero.mpr (hm₀ m).2)) c2.contDiffAt

end MonopoleEquations.LatticeLogPoleBumps
