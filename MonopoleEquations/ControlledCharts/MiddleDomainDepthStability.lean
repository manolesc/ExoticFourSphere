import MonopoleEquations.ControlledCharts.TubeDepthConstantHypotheses
import MonopoleEquations.ControlledCharts.TubeDepthEstimates
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthBounds

theorem eventually_constantHypotheses [Fact TubeDepthProperties] [Fact DepthFunctionProperties] : ∀ᶠ c in constantChoiceFilter, ConstantHypotheses c := by
  have h0 := (Fact.out : DepthFunctionProperties); unfold DepthFunctionProperties at h0
  have hl : ∀ᶠ c in constantChoiceFilter, DepthFunctionConditions c := (Fact.out : TubeDepthProperties)
  have hs : ∀ᶠ c in constantChoiceFilter, (400 : ℝ) ≤ c.initialDepth := by
    rw [eventually_constantChoiceFilter_iff]
    exact Eventually.of_forall fun _ => (eventually_ge_atTop 400).mono fun _ h =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ => h
  filter_upwards [h0, hl, hs] with c h hla hs1
  obtain ⟨hP, -, hA, -, -, -, -, -, -, hD⟩ := h
  exact ⟨hP, hs1, hA, fun D p a b c' d => ((hD D).2.1 p a b c' d).1, fun D => (hD D).2.2.1,
    fun D => (hD D).2.2.2.2.2, hla⟩

lemma mem_potentialDomain_of_depth_lt (c : ConstantChoice) (L : ℝ) (hA : 0 < c.lengthOffset) (hL : 0 < L) (u : ComplexTwoSpace) (hu : u ∈ genericLocus)
    (h1 : ∀ D, c.lengthOffset + c.depth D u < 4 / 5 * (2 * L + 2 * c.lengthOffset))
    (h2 : ∀ D j, cornerInTriangle D j = true → c.lengthOffset + c.depth D u + c.depth (neighborFace D j) u < 4 / 5 * (2 * L + 2 * c.lengthOffset)) :
    u ∈ c.potentialDomain (scaleParameter c L) := by
  have hp : 0 < 2 * L + 2 * c.lengthOffset := by linarith
  refine ⟨hu, fun D => ⟨?_, fun j hj => ?_⟩⟩
  · unfold scaleParameter; rw [inv_mul_lt_iff₀ hp]; linarith [h1 D]
  · unfold scaleParameter; rw [inv_mul_lt_iff₀ hp]; linarith [h2 D j hj]

lemma add_le_of_abs_log_sub_le {A l l' : ℝ} (hA : 0 < A) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (h : |Real.log (A + l') - Real.log (A + l)| ≤ 1 / 10 ^ 5) : A + l' ≤ (1 + 2 / 10 ^ 5) * (A + l) := by
  have h1 : Real.log (A + l') ≤ Real.log (A + l) + 1 / 10 ^ 5 := by linarith [le_abs_self (Real.log (A + l') - Real.log (A + l))]
  have h2 : A + l' ≤ (A + l) * Real.exp (1 / 10 ^ 5) := by
    calc A + l' = Real.exp (Real.log (A + l')) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log (A + l) + 1 / 10 ^ 5) := Real.exp_le_exp.2 h1
      _ = _ := by rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3 : Real.exp (1 / 10 ^ 5) ≤ 1 + 2 / 10 ^ 5 := by
    have := Real.abs_exp_sub_one_le (x := 1 / 10 ^ 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 10 ^ 5)] at this
    linarith [le_abs_self (Real.exp (1 / 10 ^ 5) - 1)]
  calc A + l' ≤ (A + l) * Real.exp (1 / 10 ^ 5) := h2
    _ ≤ (A + l) * (1 + 2 / 10 ^ 5) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = _ := by ring

end MonopoleEquations.TubeDepthBounds

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TubeDepthBounds

theorem middleDomainDepthStable [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact MemMiddleDomainOfDepthClose] : MiddleDomainDepthStable := by
  unfold MiddleDomainDepthStable
  have hm := (Fact.out : MemMiddleDomainOfDepthClose); unfold MemMiddleDomainOfDepthClose at hm
  filter_upwards [eventually_constantHypotheses, hm] with c G hmc
  filter_upwards [hmc, eventually_ge_atTop (max (1000 * c.parameters.neckLength) (1000 * (c.initialDepth + 1)))] with L hML hL
  intro g hk hgL
  have hs := G.four_hundred_le_initialDepth
  have hA := G.one_le_lengthOffset
  have hL0 : 1000 * (c.initialDepth + 1) ≤ g.depth := by rw [hgL]; exact le_trans (le_max_right _ _) hL
  have hadm : g.IsAdmissible := ⟨by rw [hk]; exact G.tubeAtlas, by rw [hk, hgL]; exact le_trans (le_max_left _ _) hL⟩
  have hpp := (Fact.out : ParameterBoundsHold) g hadm
  have hN := (Fact.out : NormalizationPropertiesHold) g hadm
  have hgL0 : 0 < g.depth := by linarith
  have hgL' : 0 < L := by rw [← hgL]; exact hgL0
  refine ⟨hadm, ?_, ?_⟩
  · intro u hu hsh
    have hlr : TubeHeightsGtNegOne g u := hu.2.1
    obtain ⟨b1, b2⟩ := depth_le_and_depth_add_depth_neighborFace_le G g hN hk hgL0 hpp u hu.1 hlr (3 / 2 * g.depth) ⟨hsh.1, hsh.2⟩ (by linarith)
    rw [← hgL] at hgL'
    refine mem_potentialDomain_of_depth_lt c g.depth (by linarith) hgL' u hu.1 (fun D => by linarith [b1 D]) (fun D j hj => ?_)
    have := b2 D j hj
    rcases le_total (4 * g.depth / 3 + g.depth / 375 + 4 * (c.initialDepth + 1) / 3) (2 * c.initialDepth + 3 + 3 / 2 * g.depth) with h | h
    · rw [max_eq_right h] at this; linarith
    · rw [max_eq_left h] at this; linarith
  · intro u hu hsh u' hu' hcl
    refine ⟨hML g hk hgL u hu hsh u' hu' hcl, ?_⟩
    have hlr : TubeHeightsGtNegOne g u := fun D P hP h => by linarith [hu.1.2 D P hP h]
    have hum : u ∈ genericLocus := hu.1.1
    obtain ⟨b1, b2⟩ := depth_le_and_depth_add_depth_neighborFace_le G g hN hk hgL0 hpp u hum hlr (5 / 4 * g.depth) ⟨hsh.1, hsh.2⟩ (by linarith)
    have n : ∀ D, 0 ≤ c.depth D u := fun D => ((G.depthFunctionConditions D).1 u hum).2.1
    have n' : ∀ D, 0 ≤ c.depth D u' := fun D => ((G.depthFunctionConditions D).1 u' hu').2.1
    have cl : ∀ D, c.lengthOffset + c.depth D u' ≤ (1 + 2 / 10 ^ 5) * (c.lengthOffset + c.depth D u) := fun D =>
      add_le_of_abs_log_sub_le (by linarith) (n D) (n' D) (hcl D)
    rw [← hgL] at hgL'
    refine mem_potentialDomain_of_depth_lt c g.depth (by linarith) hgL' u' hu' (fun D => by nlinarith [cl D, b1 D]) (fun D j hj => ?_)
    have hb : c.depth D u + c.depth (neighborFace D j) u ≤ 27 / 20 * g.depth := by
      have := b2 D j hj
      rcases le_total (4 * g.depth / 3 + g.depth / 375 + 4 * (c.initialDepth + 1) / 3) (2 * c.initialDepth + 3 + 5 / 4 * g.depth) with h | h
      · rw [max_eq_right h] at this; linarith
      · rw [max_eq_left h] at this; linarith
    nlinarith [cl D, cl (neighborFace D j)]

instance instFactMiddleDomainDepthStable [Fact TubeDepthProperties] [Fact DepthFunctionProperties]
    [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact MemMiddleDomainOfDepthClose] : Fact MiddleDomainDepthStable := ⟨middleDomainDepthStable⟩

end MonopoleEquations.BubbleGluing
