import MonopoleEquations.ControlledCharts.TubeLogWeightEndDepthSums
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthBounds

def DepthFunctionConditions (c : ConstantChoice) : Prop := ∀ D : TubeFace,
  (∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧ (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
    (c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)) ∧
  (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0) ∧
  ∀ S : ℝ, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}

structure ConstantHypotheses (c : ConstantChoice) : Prop where
  tubeAtlas : TubeAtlas c.parameters
  four_hundred_le_initialDepth : 400 ≤ c.initialDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  mem_tubeDomain_of_le_tubeLogWeight : ∀ D : TubeFace, ∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p → p ∈ tubeDomain c.parameters D
  tubeLogWeight_depthThreshold_le : ∀ D : TubeFace, ∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p
  extendByZero_tubeChart : ∀ D : TubeFace, ∀ f : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D f (tubeChart c.parameters D p) = f p
  depthFunctionConditions : DepthFunctionConditions c

lemma cornerInTriangle_neighborFace_symm : ∀ (D : TubeFace) (j : Fin 3), cornerInTriangle D j = true → ∃ j', neighborFace (neighborFace D j) j' = D ∧ cornerInTriangle (neighborFace D j) j' = true := by
  decide
lemma ne_horizontalDeck_of_cornerInTriangle : ∀ (D : TubeFace) (j : Fin 3), cornerInTriangle D j = true → D ≠ .horizontalDeck := by decide
lemma eq_zero_or_one_of_cornerInTriangle_horizontalNeg : ∀ (j : Fin 3), cornerInTriangle .horizontalNeg j = true → j = 0 ∨ j = 1 := by decide

section
variable {c : ConstantChoice} (G : ConstantHypotheses c)
include G

lemma triangularEndDepthSum_nonneg (D : TubeFace) (w : ℂ) : 0 ≤ c.triangularEndDepthSum D w := by
  have := G.four_hundred_le_initialDepth
  unfold ConstantChoice.triangularEndDepthSum
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact smoothRamp_nonneg (by linarith); exact le_rfl]
lemma neighbourDepth_le_triangularEndDepthSum (D : TubeFace) (j : Fin 3) (ht : cornerInTriangle D j = true) (w : ℂ) : c.neighbourDepth D j w ≤ c.triangularEndDepthSum D w := by
  have := G.four_hundred_le_initialDepth
  unfold ConstantChoice.triangularEndDepthSum
  have h := Finset.single_le_sum (f := fun j' => if cornerInTriangle D j' then c.neighbourDepth D j' w else 0)
    (fun j' _ => by split_ifs <;> [exact smoothRamp_nonneg (by linarith); exact le_rfl]) (Finset.mem_univ j)
  simpa [ht] using h
lemma tubeDepth_le_max_zero_tubeLogWeight (D : TubeFace) (p : ComplexTwoSpace) : c.tubeDepth D p ≤ max 0 (tubeLogWeight c.initialDepth D p) := by
  have := G.four_hundred_le_initialDepth
  unfold ConstantChoice.tubeDepth
  rcases le_or_gt (tubeLogWeight c.initialDepth D p) 0 with h | h
  · have := G.tubeLogWeight_depthThreshold_le D p
    rw [smoothStep_of_nonpos (by linarith), zero_mul]; exact le_max_left _ _
  · calc smoothStep (tubeLogWeight (depthThreshold c.parameters) D p - c.initialDepth) * tubeLogWeight c.initialDepth D p ≤ 1 * tubeLogWeight c.initialDepth D p :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) h.le
      _ ≤ _ := by rw [one_mul]; exact le_max_right _ _
end

def TubeHeightsGtNegOne (g : GluingData) (u : ComplexTwoSpace) : Prop := ∀ D, ∀ P ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D P = u → -1 < g.scaledLogNorm P.1

lemma neg_depth_div_lt_logNorm_of_neg_one_lt_scaledLogNorm (g : GluingData) (hL : 0 < g.depth) {z : ℂ} (h : -1 < g.scaledLogNorm z) : -(g.depth / 1000) < logNorm z := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit at h; rwa [lt_div_iff₀ (by positivity), neg_one_mul] at h

lemma faceMultiplicity_pos_and_le_two (D : TubeFace) : 0 < faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by unfold faceMultiplicity; split_ifs <;> norm_num

section
variable {c : ConstantChoice} (G : ConstantHypotheses c) (g : GluingData) (hN : g.FromNormalizedProperties) (hk : g.params = c.parameters) (hL : 0 < g.depth)
include G hN hk hL

lemma exists_fromNormalized_eq_of_mem_tubeDomain {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ tubeDomain c.parameters D) :
    ∃ P ∈ g.normalizedTubeDomain D, g.fromNormalized D P = p ∧ P.1 ≠ 0 ∧ g.normalizedTubeChart D P = tubeChart c.parameters D p := by
  obtain ⟨P, hP, e⟩ := hN.exists_fromNormalized_eq D p (by rw [hk]; exact hp)
  exact ⟨P, hP, e, hN.fst_ne_zero_of_mem_normalizedTubeDomain D P hP, by simp [GluingData.normalizedTubeChart, e, hk]⟩

lemma depth_le_of_tubeHeightsGtNegOne (u : ComplexTwoSpace) (hu : u ∈ genericLocus) (hlr : TubeHeightsGtNegOne g u) (D : TubeFace) (h13 : D ≠ .horizontalNeg) (h23 : D ≠ .horizontalDeck) :
    c.depth D u ≤ g.depth + g.depth / 500 + c.initialDepth + 1 := by
  have hs := G.four_hundred_le_initialDepth
  by_cases h0 : c.depth D u = 0
  · rw [h0]; linarith
  obtain ⟨p, hp, rfl, hr⟩ := ((G.depthFunctionConditions D).1 u hu).2.2.2 h0
  obtain ⟨P, hP, e, h1, ht⟩ := exists_fromNormalized_eq_of_mem_tubeDomain G g hN hk hL hp
  have hl := neg_depth_div_lt_logNorm_of_neg_one_lt_scaledLogNorm g hL (hlr D P hP ht)
  have hk2 := tubeLogWeight_add_triangularEndDepthSum_le g c (by linarith) D h13 h23 P h1
  rw [e] at hk2
  have hlt := triangularEndDepthSum_nonneg G D p.2
  have hlam : c.depth D (tubeChart c.parameters D p) = c.tubeDepth D p := G.extendByZero_tubeChart D _ p hp
  have hle := tubeDepth_le_max_zero_tubeLogWeight G D p
  have hraw : 0 < tubeLogWeight c.initialDepth D p := by linarith [G.tubeLogWeight_depthThreshold_le D p]
  rw [max_eq_right hraw.le] at hle
  have hm := faceMultiplicity_pos_and_le_two D
  have : -(faceMultiplicity D * logNorm P.1) ≤ 2 * (g.depth / 1000) := by nlinarith
  rw [hlam]; linarith

lemma two_mul_depth_add_depth_neighborFace_le (hpp : g.CutoffProfileProperties) (u : ComplexTwoSpace) (hu : u ∈ genericLocus) (hlr : TubeHeightsGtNegOne g u) (D : TubeFace) (j : Fin 3)
    (ht : cornerInTriangle D j = true) (hD : 2 * c.initialDepth + 3 ≤ c.depth D u) (hE : 0 < c.depth (neighborFace D j) u) :
    2 * c.depth D u + c.depth (neighborFace D j) u ≤ 2 * g.depth + g.depth / 250 + 2 * (c.initialDepth + 1) := by
  have hs := G.four_hundred_le_initialDepth
  obtain ⟨p, hp, rfl⟩ := ((G.depthFunctionConditions D).1 u hu).2.2.1 hD
  obtain ⟨h1lam, h2lam, -⟩ := (G.depthFunctionConditions D).2.1 p hp
  rw [h1lam, h2lam j] at *
  have hpd : p ∈ tubeDomain c.parameters D := G.mem_tubeDomain_of_le_tubeLogWeight D p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])
  obtain ⟨P, hP, e, h1, ht'⟩ := exists_fromNormalized_eq_of_mem_tubeDomain G g hN hk hL hpd
  have hl := neg_depth_div_lt_logNorm_of_neg_one_lt_scaledLogNorm g hL (hlr D P hP ht')
  have hlb := neighbourDepth_le_triangularEndDepthSum G D j ht p.2
  have hm := faceMultiplicity_pos_and_le_two D
  have : -(faceMultiplicity D * logNorm P.1) ≤ 2 * (g.depth / 1000) := by nlinarith
  by_cases h13 : D = .horizontalNeg
  · subst h13
    have hp2 : P.2 ≠ 0 := hP.1
    have e2 : logNorm p.2 = logNorm P.2 := by rw [← e]; simp only [GluingData.fromNormalized]; exact logNorm_mul_exp_neg_mul_I _ _
    have key := tubeLogWeight_add_triangularEndDepthSum_le_of_horizontalNeg g c hpp hs P h1 hp2 (by
      rcases eq_zero_or_one_of_cornerInTriangle_horizontalNeg j ht with rfl | rfl
      · right; have h' : c.neighbourDepth .horizontalNeg 0 p.2 = smoothRamp c.initialDepth (-2 * logNorm p.2) := by simp [ConstantChoice.neighbourDepth, endDepth, isVertical]
        rw [h', e2] at hE; exact hE
      · left; have h' : c.neighbourDepth .horizontalNeg 1 p.2 = smoothRamp c.initialDepth (2 * logNorm p.2) := by simp [ConstantChoice.neighbourDepth, endDepth, isVertical]
        rw [h', e2] at hE; exact hE)
    rw [e] at key
    have : faceMultiplicity .horizontalNeg = 1 := rfl
    linarith
  · have key := tubeLogWeight_add_triangularEndDepthSum_le g c (by linarith) D h13 (ne_horizontalDeck_of_cornerInTriangle D j ht) P h1
    rw [e] at key
    linarith

lemma depth_le_and_depth_add_depth_neighborFace_le (hpp : g.CutoffProfileProperties) (u : ComplexTwoSpace) (hu : u ∈ genericLocus) (hlr : TubeHeightsGtNegOne g u) (S : ℝ)
    (hS : c.depth .horizontalNeg u ≤ S ∧ c.depth .horizontalDeck u ≤ S) (hL1 : g.depth + g.depth / 500 + c.initialDepth + 1 ≤ S) :
    (∀ D, c.depth D u ≤ S) ∧ ∀ D j, cornerInTriangle D j = true →
      c.depth D u + c.depth (neighborFace D j) u ≤ max (4 * g.depth / 3 + g.depth / 375 + 4 * (c.initialDepth + 1) / 3) (2 * c.initialDepth + 3 + S) := by
  have own' : ∀ D, c.depth D u ≤ S := by
    intro D
    by_cases h13 : D = .horizontalNeg
    · subst h13; exact hS.1
    by_cases h23 : D = .horizontalDeck
    · subst h23; exact hS.2
    exact le_trans (depth_le_of_tubeHeightsGtNegOne G g hN hk hL u hu hlr D h13 h23) hL1
  refine ⟨own', fun D j ht => ?_⟩
  have n1 := ((G.depthFunctionConditions D).1 u hu).2.1
  have n2 := ((G.depthFunctionConditions (neighborFace D j)).1 u hu).2.1
  rcases lt_or_ge (c.depth D u) (2 * c.initialDepth + 3) with h1 | h1
  · exact le_trans (by linarith [own' (neighborFace D j)]) (le_max_right _ _)
  rcases lt_or_ge (c.depth (neighborFace D j) u) (2 * c.initialDepth + 3) with h2 | h2
  · exact le_trans (by linarith [own' D]) (le_max_right _ _)
  have hs := G.four_hundred_le_initialDepth
  have p1 := two_mul_depth_add_depth_neighborFace_le G g hN hk hL hpp u hu hlr D j ht h1 (by linarith)
  obtain ⟨j', hj', ht'⟩ := cornerInTriangle_neighborFace_symm D j ht
  have p2 := two_mul_depth_add_depth_neighborFace_le G g hN hk hL hpp u hu hlr (neighborFace D j) j' ht' h2 (by rw [hj']; linarith)
  rw [hj'] at p2
  exact le_trans (by linarith) (le_max_left _ _)
end

end MonopoleEquations.TubeDepthBounds
