import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ExteriorGaugeRegularity
open PlanarFieldEquations

theorem natCast_le_top (j : ℕ) : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem isOpen_openExterior (R : ℝ) : IsOpen (openExterior R) := isOpen_lt continuous_const continuous_norm

theorem measurableSet_closedExterior (R : ℝ) : MeasurableSet (closedExterior R) :=
  measurableSet_le measurable_const continuous_norm.measurable

theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)

theorem continuous_coshWeight : Continuous coshWeight := by unfold coshWeight; fun_prop

theorem closedExterior_subset_openExterior {R R' : ℝ} (h : R < R') : closedExterior R' ⊆ openExterior R := fun z hz => by
  show R < ‖z‖
  exact lt_of_lt_of_le h hz

theorem closedExterior_subset_closedExterior {R R' : ℝ} (h : R ≤ R') : closedExterior R' ⊆ closedExterior R := fun z hz => by
  show R ≤ ‖z‖
  exact le_trans h hz

theorem ball_subset_closedExterior {R' : ℝ} {z : ℂ} (hz : R' + 1 / 4 ≤ ‖z‖) : ball z (1 / 4) ⊆ closedExterior R' := by
  intro w hw
  have h1 : ‖z - w‖ < 1 / 4 := by rw [mem_ball, dist_eq_norm] at hw; rwa [norm_sub_rev]
  have h2 := norm_sub_norm_le z w
  show R' ≤ ‖w‖
  linarith

theorem continuousOn_iteratedFDerivNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) : ContinuousOn (fun z => iteratedFDerivNorm j f z) U := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (natCast_le_top j) hU.uniqueDiffOn
  exact (h.congr fun z hz => (iteratedFDerivWithin_of_isOpen j hU hz).symm).norm

theorem integrableOn_iteratedFDerivNorm_sq_and_integral_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R R' C : ℝ} {u : ℂ → E} {k : ℕ}
    (hRR : R < R') (hu : ContDiffOn ℝ ∞ u (openExterior R)) (hF : ExpWeightedDerivL2BoundOutsideBall R' 0 k C u) {S : Set ℂ} (hS : S ⊆ closedExterior R')
    (hmeasS : MeasurableSet S) : IntegrableOn (fun z => iteratedFDerivNorm k u z ^ 2) S ∧ ∫ z in S, iteratedFDerivNorm k u z ^ 2 ≤ C := by
  have hF1 : IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k u z ^ 2) (closedExterior R') := hF.1
  have hcont : ContinuousOn (fun z => iteratedFDerivNorm k u z ^ 2) S :=
    ((continuousOn_iteratedFDerivNorm (isOpen_openExterior R) hu k).pow 2).mono (hS.trans (closedExterior_subset_openExterior hRR))
  have hle : ∀ z, iteratedFDerivNorm k u z ^ 2 ≤ coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k u z ^ 2 := by
    intro z; rw [zero_mul, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_coshWeight z)
  have hI : IntegrableOn (fun z => iteratedFDerivNorm k u z ^ 2) S :=
    Integrable.mono' (hF1.mono_set hS) (hcont.aestronglyMeasurable hmeasS)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨hI, ?_⟩
  calc ∫ z in S, iteratedFDerivNorm k u z ^ 2 ≤ ∫ z in S, coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k u z ^ 2 :=
        setIntegral_mono_on hI (hF1.mono_set hS) hmeasS fun z _ => hle z
    _ ≤ ∫ z in closedExterior R', coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k u z ^ 2 :=
        setIntegral_mono_set hF1 (Eventually.of_forall fun z => mul_nonneg (mul_nonneg
          (by linarith [one_le_coshWeight z]) (Real.exp_pos _).le) (sq_nonneg _)) hS.eventuallyLE
    _ ≤ C := hF.2

theorem exists_iteratedFDerivNorm_le_outside_ball [Fact DiscSupInterpolationBounds] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R R' : ℝ} {u : ℂ → E} (hRR : R < R') (hu : ContDiffOn ℝ ∞ u (openExterior R))
    (hF : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C u) (i : ℕ) : ∃ K, ∀ z : ℂ, R' + 1 / 4 ≤ ‖z‖ → iteratedFDerivNorm i u z ≤ K := by
  obtain ⟨C0, hC0⟩ := (Fact.out : DiscSupInterpolationBounds).1
  obtain ⟨C1, h1⟩ := hF i
  obtain ⟨C2, h2⟩ := hF (i + 1)
  obtain ⟨C3, h3⟩ := hF (i + 2)
  refine ⟨|C0| * (|C1| + |C2| + |C3|) + 1, fun z hz => ?_⟩
  have hb := ball_subset_closedExterior hz
  have hsm : ContDiffOn ℝ ∞ u (ball z (1 / 4)) := hu.mono (hb.trans (closedExterior_subset_openExterior hRR))
  have hint : ∀ l ≤ i + 2, IntegrableOn (iteratedFDerivNorm l u · ^ 2) (ball z (1 / 4)) := fun l _ => by
    obtain ⟨C, hC⟩ := hF l
    exact (integrableOn_iteratedFDerivNorm_sq_and_integral_le hRR hu hC hb measurableSet_ball).1
  have key := hC0 E z u i hsm hint
  have e1 := (integrableOn_iteratedFDerivNorm_sq_and_integral_le hRR hu h1 hb measurableSet_ball).2
  have e2 := (integrableOn_iteratedFDerivNorm_sq_and_integral_le hRR hu h2 hb measurableSet_ball).2
  have e3 := (integrableOn_iteratedFDerivNorm_sq_and_integral_le hRR hu h3 hb measurableSet_ball).2
  have hS0 : 0 ≤ ∑ l ∈ Finset.range 3, ∫ w in ball z (1 / 4), iteratedFDerivNorm (i + l) u w ^ 2 :=
    Finset.sum_nonneg fun l _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hS1 : ∑ l ∈ Finset.range 3, ∫ w in ball z (1 / 4), iteratedFDerivNorm (i + l) u w ^ 2 ≤ |C1| + |C2| + |C3| := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    linarith [le_abs_self C1, le_abs_self C2, le_abs_self C3]
  have hx : iteratedFDerivNorm i u z ^ 2 ≤ |C0| * (|C1| + |C2| + |C3|) :=
    key.trans ((mul_le_mul_of_nonneg_right (le_abs_self C0) hS0).trans
      (mul_le_mul_of_nonneg_left hS1 (abs_nonneg _)))
  have h0 : 0 ≤ iteratedFDerivNorm i u z := norm_nonneg _
  have hB : 0 ≤ |C0| * (|C1| + |C2| + |C3|) := by positivity
  nlinarith

theorem exists_forall_le_of_monotone_of_exists {P : ℕ → ℝ → Prop} (hmono : ∀ i K K', K ≤ K' → P i K → P i K') (h : ∀ i, ∃ K, P i K)
    (j : ℕ) : ∃ K, ∀ i ≤ j, P i K := by
  induction j with
  | zero =>
    obtain ⟨K, hK⟩ := h 0
    exact ⟨K, fun i hi => by rw [Nat.le_zero.1 hi]; exact hK⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := h (n + 1)
    refine ⟨max K K', fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h1 | h1
    · exact hmono _ _ _ (le_max_left _ _) (hK i (Nat.lt_succ_iff.1 h1))
    · rw [le_antisymm hi h1]; exact hmono _ _ _ (le_max_right _ _) hK'

theorem iteratedFDerivNorm_mul_le {f h : ℂ → GaugeAmbientAlgebra 2 2} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ContDiffOn ℝ ∞ h U) {z : ℂ} (hz : z ∈ U) (n : ℕ) {Bf Bh : ℝ}
    (hBf : ∀ i ≤ n, iteratedFDerivNorm i f z ≤ Bf) (hBh : ∀ i ≤ n, iteratedFDerivNorm i h z ≤ Bh) :
    iteratedFDerivNorm n (fun y => f y * h y) z ≤ (n + 1) * (2 ^ n * Bf * Bh) := by
  have iw : ∀ (F : ℂ → GaugeAmbientAlgebra 2 2) (i : ℕ), iteratedFDerivWithin ℝ i F U z = iteratedFDeriv ℝ i F z :=
    fun F i => iteratedFDerivWithin_of_isOpen i hU hz
  have hL := norm_iteratedFDerivWithin_mul_le hf hh hU.uniqueDiffOn hz (natCast_le_top n)
  simp only [iw] at hL
  have hf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf 0 (Nat.zero_le _))
  refine hL.trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ *
      ‖iteratedFDeriv ℝ (n - i) h z‖ ≤ 2 ^ n * Bf * Bh := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have c1 : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
    have a1 : ‖iteratedFDeriv ℝ i f z‖ ≤ Bf := hBf i hi'
    have a2 : ‖iteratedFDeriv ℝ (n - i) h z‖ ≤ Bh := hBh (n - i) (Nat.sub_le n i)
    exact mul_le_mul (mul_le_mul c1 a1 (norm_nonneg _) (by positivity)) a2 (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  simp

theorem iteratedFDerivNorm_comp_continuousLinearMap_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    {z : ℂ} (hz : z ∈ U) (i : ℕ) : iteratedFDerivNorm i (L ∘ u) z ≤ ‖L‖ * iteratedFDerivNorm i u z :=
  L.norm_iteratedFDeriv_comp_left (hu.contDiffAt (hU.mem_nhds hz)) (natCast_le_top i)

end ExteriorGaugeRegularity
end MonopoleEquations
