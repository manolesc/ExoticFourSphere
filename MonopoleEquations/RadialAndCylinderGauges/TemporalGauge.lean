import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.RadialAndCylinderGauges.OrderedExponentialLeftHalfStripGrowth
open scoped ContDiff Topology Quaternion
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LeftRayOrderedExponential
open PlanarFieldEquations

variable {s₀ s₁ ε : ℝ} {a : ℂ → GaugeAlgebra} {C : ℕ → ℝ}

lemma one_add_seriesSum_mul_star_self_eq_one (hs : s₀ < s₁) (hε : 0 < ε) (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) (hC : ExpBoundedOnLeftHalfPlane ε s₀ C a)
    {w : ℂ} (hw : w ∈ leftHalfPlane s₁) : (1 + orderedExponentialTail (toAmbientAlgebraAt a) w) * star (1 + orderedExponentialTail (toAmbientAlgebraAt a) w) = 1 := by
  obtain ⟨C', hC'⟩ := exists_expBoundedOnLeftHalfPlane_orderedExponentialTail hs hε ha hC
  have hw' : w.re < s₁ := hw
  set G : ℝ → GaugeAmbientAlgebra 2 2 := fun t => 1 + orderedExponentialTail (toAmbientAlgebraAt a) (w + t) with hGdef
  have hG : ∀ t : ℝ, t ≤ 0 → HasDerivAt G (G t * toAmbientAlgebraAt a (w + t)) t := fun t ht => by
    have hwt : w + (t:ℂ) ∈ leftHalfPlane s₁ := by simp only [leftHalfPlane, mem_ofPred_eq]; simp; linarith
    exact (hasDerivAt_orderedExponentialTail_add_real hε ha hC hwt).const_add 1
  have hφ : ∀ t : ℝ, t ≤ 0 → HasDerivAt (fun t => G t * star (G t)) 0 t := fun t ht => by
    have h1 := hG t ht
    have h2 : HasDerivAt (fun t => star (G t)) (star (G t * toAmbientAlgebraAt a (w + t))) t := by
      have := (starCLM (r := 2) (s := 2)).hasFDerivAt.comp_hasDerivAt t h1
      simpa [Function.comp_def, starCLM_apply] using this
    have e : G t * toAmbientAlgebraAt a (w + t) * star (G t) + G t * star (G t * toAmbientAlgebraAt a (w + t)) = 0 := by
      rw [star_mul, toAmbientAlgebraAt, star_toGaugeAlgebra]; noncomm_ring
    exact (h1.mul h2).congr_deriv e
  have hGt : Tendsto G atBot (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ => C' 0 * Real.exp (ε * (w.re + t))) atBot (𝓝 0) := by
      have : Tendsto (fun t : ℝ => ε * (w.re + t)) atBot atBot :=
        (tendsto_atBot_add_const_left _ w.re tendsto_id).const_mul_atBot hε
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (C' 0)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_le_atBot (s₀ - w.re)] with t ht
    have := hC' 0 (w + t) (by simp; linarith)
    simpa [hGdef, norm_iteratedFDeriv_zero] using this
  have key := integral_Iic_of_hasDerivAt_of_tendsto (f := fun t => G t * star (G t))
    (f' := fun _ => 0) (a := 0) (m := 1) (hφ 0 le_rfl).continuousAt.continuousWithinAt
    (fun t ht => hφ t (le_of_lt ht)) integrableOn_zero (by simpa using hGt.mul hGt.star)
  rw [integral_zero] at key
  have h0 : G 0 * star (G 0) = 1 := (sub_eq_zero.1 key.symm)
  simpa [hGdef] using h0

def unitaryConj (n : GaugeAmbientAlgebra 2 2) (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2 :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mulLeftRight ℝ _ n (star n))
    (ContinuousLinearMap.mulLeftRight ℝ _ (star n) n)
    (fun x => by
      simp only [ContinuousLinearMap.mulLeftRight_apply]
      rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hn, one_mul, mul_assoc,
        Unitary.star_mul_self_of_mem hn, mul_one])
    (fun x => by
      simp only [ContinuousLinearMap.mulLeftRight_apply]
      rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem hn, one_mul, mul_assoc,
        Unitary.mul_star_self_of_mem hn, mul_one])

lemma unitaryConj_apply (n : GaugeAmbientAlgebra 2 2) (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (x : GaugeAmbientAlgebra 2 2) :
    unitaryConj n hn x = n * x * star n := rfl

lemma conj_mul_of_mem_unitary {n : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (x y : GaugeAmbientAlgebra 2 2) :
    n * (x * y) * star n = (n * x * star n) * (n * y * star n) := by
  calc n * (x * y) * star n = n * x * (star n * n) * y * star n := by
        rw [Unitary.star_mul_self_of_mem hn]; noncomm_ring
    _ = _ := by noncomm_ring

lemma mul_iterate_add_mul_I_mul_star_eq {n : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) {p : ℝ}
    (hA : ∀ w : ℂ, w.re < s₁ → toAmbientAlgebraAt a w = n * toAmbientAlgebraAt a (w + p * Complex.I) * star n) :
    ∀ k, ∀ w : ℂ, w.re < s₁ → n * orderedExponentialTerm (toAmbientAlgebraAt a) k (w + p * Complex.I) * star n = orderedExponentialTerm (toAmbientAlgebraAt a) k w := by
  intro k
  induction k with
  | zero => intro w _; show n * 1 * star n = 1; rw [mul_one, Unitary.mul_star_self_of_mem hn]
  | succ k ih =>
    intro w hw
    show unitaryConj n hn (leftRayIntegral (fun y => orderedExponentialTerm (toAmbientAlgebraAt a) k y * toAmbientAlgebraAt a y) (w + p * Complex.I)) =
      leftRayIntegral (fun y => orderedExponentialTerm (toAmbientAlgebraAt a) k y * toAmbientAlgebraAt a y) w
    unfold leftRayIntegral
    rw [← ContinuousLinearEquiv.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    have ht' : t ≤ 0 := ht
    have hwt : (w + (t:ℂ)).re < s₁ := by simp; linarith
    simp only [unitaryConj_apply]
    rw [show w + (p:ℂ) * Complex.I + (t:ℂ) = w + t + p * Complex.I by ring, conj_mul_of_mem_unitary hn,
      ih _ hwt, ← hA _ hwt]

lemma one_add_orderedExponentialTail_mul_eq_mul_add_mul_I {n : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) {p : ℝ}
    (hA : ∀ w : ℂ, w.re < s₁ → toAmbientAlgebraAt a w = n * toAmbientAlgebraAt a (w + p * Complex.I) * star n) {w : ℂ}
    (hw : w.re < s₁) :
    (1 + orderedExponentialTail (toAmbientAlgebraAt a) w) * n = n * (1 + orderedExponentialTail (toAmbientAlgebraAt a) (w + p * Complex.I)) := by
  have hsum : n * orderedExponentialTail (toAmbientAlgebraAt a) (w + p * Complex.I) * star n = orderedExponentialTail (toAmbientAlgebraAt a) w := by
    show unitaryConj n hn (∑' k, orderedExponentialTerm (toAmbientAlgebraAt a) (k + 1) (w + p * Complex.I)) = ∑' k, orderedExponentialTerm (toAmbientAlgebraAt a) (k + 1) w
    rw [ContinuousLinearEquiv.map_tsum]
    exact tsum_congr fun k => mul_iterate_add_mul_I_mul_star_eq hn hA (k + 1) w hw
  rw [← hsum]
  calc (1 + n * orderedExponentialTail (toAmbientAlgebraAt a) (w + p * Complex.I) * star n) * n
      = n + n * orderedExponentialTail (toAmbientAlgebraAt a) (w + p * Complex.I) * (star n * n) := by noncomm_ring
    _ = _ := by rw [Unitary.star_mul_self_of_mem hn]; noncomm_ring

end LeftRayOrderedExponential
open PlanarFieldEquations LeftRayOrderedExponential

theorem existsTemporalGauge : ExistsTemporalGauge := by
  intro s₀ s₁ ε a C hs hε ha hC
  have ha' : ContDiffOn ℝ ∞ a (leftHalfPlane s₁) := ha
  refine ⟨fun w => 1 + orderedExponentialTail (toAmbientAlgebraAt a) w, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun w hw => ?_
    obtain ⟨U, hU, hwU, -, hFU, -⟩ := exists_nhds_contDiffOn_orderedExponentialTail_fderiv_eq hε ha' hC hw
    exact ⟨U, hU, hwU, (contDiffOn_const.add hFU).mono inter_subset_right⟩
  · intro w hw
    have h := one_add_seriesSum_mul_star_self_eq_one hs hε ha' hC hw
    exact Unitary.mem_iff.2 ⟨mul_eq_one_comm.1 h, h⟩
  · intro w hw
    obtain ⟨U, hU, hwU, -, hFU, hode⟩ := exists_nhds_contDiffOn_orderedExponentialTail_fderiv_eq hε ha' hC hw
    unfold gaugeTransformComponent
    rw [fderiv_const_add, hode w hwU, adjointAction_eq]
    simp [toAmbientAlgebraAt]
  · obtain ⟨C', hC'⟩ := exists_expBoundedOnLeftHalfPlane_orderedExponentialTail hs hε ha' hC
    refine ⟨C', fun j w hw => ?_⟩
    have := hC' j w hw
    simpa using this
  · intro n hn p hap w hw
    have hA : ∀ w : ℂ, w.re < s₁ → toAmbientAlgebraAt a w = n * toAmbientAlgebraAt a (w + p * Complex.I) * star n :=
      fun w hw => by rw [toAmbientAlgebraAt, hap w hw, toGaugeAlgebra_adjointAction]; rfl
    exact one_add_orderedExponentialTail_mul_eq_mul_add_mul_I hn hA hw

instance instFactExistsTemporalGauge : Fact ExistsTemporalGauge := ⟨existsTemporalGauge⟩

end MonopoleEquations
