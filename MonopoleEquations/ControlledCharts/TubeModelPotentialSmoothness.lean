import MonopoleEquations.ControlledCharts.OverlapCorrectionSmoothness
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PotentialSmoothness

section
variable {c : ConstantChoice} (G : ConstantChoiceProperties c)
include G

lemma eventually_comp_depth_lt {u : ComplexTwoSpace} (hu : u ∈ genericLocus) {f : (TubeFace → ℝ) → ℝ} (hf : Continuous f) {b : ℝ}
    (h : f (fun D => c.depth D u) < b) : ∀ᶠ v in 𝓝 u, f (fun D => c.depth D v) < b := by
  have hL : ContinuousAt (fun v D => c.depth D v) u := continuousAt_pi.2 fun D => (contDiffAt_depth G hu).continuousAt
  exact (hf.continuousAt.comp hL).eventually_lt continuousAt_const h

lemma isOpen_setOf_mul_lengthOffset_add_depth_lt (t b : ℝ) : IsOpen {u | u ∈ genericLocus ∧ ∀ D, t * (c.lengthOffset + c.depth D u) < b ∧
    ∀ j, cornerInTriangle D j = true → t * (c.lengthOffset + c.depth D u + c.depth (neighborFace D j) u) < b} := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨hu, hD⟩
  have e0 : ∀ᶠ v in 𝓝 u, v ∈ genericLocus := G.faceSymmetryProperties.isOpen_genericLocus_and_potentials_smooth.1.mem_nhds hu
  have e1 : ∀ᶠ v in 𝓝 u, ∀ D, t * (c.lengthOffset + c.depth D v) < b ∧
      ∀ j, cornerInTriangle D j = true → t * (c.lengthOffset + c.depth D v + c.depth (neighborFace D j) v) < b := by
    refine Filter.eventually_all.2 fun D => ?_
    refine (eventually_comp_depth_lt G hu (f := fun L => t * (c.lengthOffset + L D)) (by fun_prop) (hD D).1).and
      (Filter.eventually_all.2 fun j => ?_)
    by_cases hj : cornerInTriangle D j = true
    · filter_upwards [eventually_comp_depth_lt G hu (f := fun L => t * (c.lengthOffset + L D + L (neighborFace D j))) (by fun_prop) ((hD D).2 j hj)]
        with v hv _ using hv
    · exact Filter.Eventually.of_forall fun v h => absurd h hj
  filter_upwards [e0, e1] with v h0 h1 using ⟨h0, h1⟩

lemma contDiffAt_potential_prod {t : ℝ} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (hc : ∀ D, |t * c.lengthOffset| < 1 ∧ |t * (c.lengthOffset + c.depth D u)| < 1 ∧
    ∀ j, cornerInTriangle D j = true → |t * (c.lengthOffset + (c.depth D u + c.depth (neighborFace D j) u))| < 1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (t, u) := by
  show ContDiffAt ℝ ∞ (fun z : ℝ × ComplexTwoSpace => logVolumeDensity z.2 - c.overlapCorrection z.2 + ∑ D, selfInteractionTerm c.lengthOffset z.1 (c.depth D z.2) +
    (∑ D, farInteractionTerm c.lengthOffset z.1 (c.depth D z.2) + (∑ D, ∑ j, if cornerInTriangle D j then farInteractionTerm c.lengthOffset z.1 (c.depth D z.2 + c.depth (neighborFace D j) z.2) -
      farInteractionTerm c.lengthOffset z.1 (c.depth D z.2) - farInteractionTerm c.lengthOffset z.1 (c.depth (neighborFace D j) z.2) else 0) / 2)) (t, u)
  have hp : ∀ D, 0 < c.lengthOffset + c.depth D u := fun D => by linarith [G.one_le_lengthOffset, (G.depth_smooth_nonneg_exists_deep D u hu).2.1]
  have jD : ∀ D, ContDiffAt ℝ ∞ (fun z : ℝ × ComplexTwoSpace => selfInteractionTerm c.lengthOffset z.1 (c.depth D z.2)) (t, u) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × ComplexTwoSpace => farInteractionTerm c.lengthOffset z.1 (c.depth D z.2)) (t, u) :=
    fun D => contDiffAt_selfInteractionTerm_and_farInteractionTerm_comp G.profileFunctionProperties (contDiffAt_depth G hu) (by linarith [G.one_le_lengthOffset]) (hp D) (hc D).1 (hc D).2.1
  have hu0 : ContDiffAt ℝ ∞ (fun z : ℝ × ComplexTwoSpace => logVolumeDensity z.2) (t, u) := contDiffAt_comp_snd (G.faceSymmetryProperties.isOpen_genericLocus_and_potentials_smooth.2 u hu).2.1.self_of_nhds
  have hH : ContDiffAt ℝ ∞ (fun z : ℝ × ComplexTwoSpace => c.overlapCorrection z.2) (t, u) := contDiffAt_comp_snd (contDiffAt_overlapCorrection G hu)
  refine ((hu0.sub hH).add (ContDiffAt.sum fun D _ => (jD D).1)).add ((ContDiffAt.sum fun D _ => (jD D).2).add
    ((ContDiffAt.sum fun D _ => ContDiffAt.sum fun j _ => ?_).div_const 2))
  by_cases ht : cornerInTriangle D j = true
  · simp only [ht, ↓reduceIte]
    have hs := contDiffAt_selfInteractionTerm_and_farInteractionTerm_comp G.profileFunctionProperties (h := fun v => c.depth D v + c.depth (neighborFace D j) v)
      ((contDiffAt_depth G (D := D) hu).add (contDiffAt_depth G (D := neighborFace D j) hu)) (by linarith [G.one_le_lengthOffset])
      (by show 0 < c.lengthOffset + (c.depth D u + c.depth (neighborFace D j) u); linarith [hp D, (G.depth_smooth_nonneg_exists_deep (neighborFace D j) u hu).2.1])
      (hc D).1 (by show |t * (c.lengthOffset + (c.depth D u + c.depth (neighborFace D j) u))| < 1; exact (hc D).2.2 j ht)
    exact (hs.2.sub (jD D).2).sub (jD (neighborFace D j)).2
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact contDiffAt_const

lemma isOpen_potentialDomain_and_isSmoothNear_potential (t : ℝ) (ht : 0 ≤ t) : IsOpen (c.potentialDomain t) ∧ IsOpen (c.enlargedRegion t) ∧ c.potentialDomain t ⊆ c.enlargedRegion t ∧
    ∀ u ∈ c.enlargedRegion t, IsSmoothNear (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (t, u) := by
  refine ⟨isOpen_setOf_mul_lengthOffset_add_depth_lt G t (4 / 5), isOpen_setOf_mul_lengthOffset_add_depth_lt G t (9 / 10), ?_, ?_⟩
  · rintro u ⟨hu, h⟩
    exact ⟨hu, fun D => ⟨by linarith [(h D).1], fun j hj => by linarith [(h D).2 j hj]⟩⟩
  rintro u ⟨hu, hR⟩
  have hA : 0 ≤ c.lengthOffset := by linarith [G.one_le_lengthOffset]
  have hg : ContinuousAt (fun z : ℝ × ComplexTwoSpace => (z.1, fun D => c.depth D z.2)) (t, u) :=
    continuousAt_fst.prodMk (continuousAt_pi.2 fun D => (contDiffAt_comp_snd (x := t) (contDiffAt_depth G (D := D) hu)).continuousAt)
  have ev : ∀ f : ℝ × (TubeFace → ℝ) → ℝ, Continuous f → f (t, fun D => c.depth D u) < 1 →
      ∀ᶠ z in 𝓝 (t, u), f (z.1, fun D => c.depth D z.2) < 1 :=
    fun f hf h => (hf.continuousAt.comp hg).eventually_lt continuousAt_const h
  have e0 : ∀ᶠ z : ℝ × ComplexTwoSpace in 𝓝 (t, u), z.2 ∈ genericLocus := continuousAt_snd.preimage_mem_nhds (G.faceSymmetryProperties.isOpen_genericLocus_and_potentials_smooth.1.mem_nhds hu)
  have e1 : ∀ᶠ z : ℝ × ComplexTwoSpace in 𝓝 (t, u), ∀ D, |z.1 * c.lengthOffset| < 1 ∧ |z.1 * (c.lengthOffset + c.depth D z.2)| < 1 ∧
      ∀ j, cornerInTriangle D j = true → |z.1 * (c.lengthOffset + (c.depth D z.2 + c.depth (neighborFace D j) z.2))| < 1 := by
    refine Filter.eventually_all.2 fun D => ?_
    have hl := (G.depth_smooth_nonneg_exists_deep D u hu).2.1
    have h9 := (hR D).1
    refine (ev (fun q => |q.1 * c.lengthOffset|) (by fun_prop) ?_).and ((ev (fun q => |q.1 * (c.lengthOffset + q.2 D)|) (by fun_prop) ?_).and
      (Filter.eventually_all.2 fun j => ?_))
    · exact abs_mul_lt_one_of_nonneg ht hA (by nlinarith)
    · exact abs_mul_lt_one_of_nonneg ht (by linarith) (by linarith)
    · by_cases hj : cornerInTriangle D j = true
      · have h9' := (hR D).2 j hj
        have hl' := (G.depth_smooth_nonneg_exists_deep (neighborFace D j) u hu).2.1
        filter_upwards [ev (fun q => |q.1 * (c.lengthOffset + (q.2 D + q.2 (neighborFace D j)))|) (by fun_prop)
          (abs_mul_lt_one_of_nonneg ht (by linarith) (by linarith))] with z hz _ using hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hj
  filter_upwards [e0, e1] with z h0 h1
  exact contDiffAt_potential_prod G h0 h1

lemma neighbourDepth_eq_zero_of_ne {D : TubeFace} {w : ℂ} {j j' : Fin 3} (h : c.neighbourDepth D j w ≠ 0) (hj : j ≠ j') : c.neighbourDepth D j' w = 0 := by
  have h1 := lt_of_smoothRamp_ne_zero h
  have h2 := G.endDepth_le_two_of_ne D w j j' hj (by linarith [G.depthThreshold_le_initialDepth])
  exact smoothRamp_of_le (by linarith [G.two_le_initialDepth])

lemma mul_lengthOffset_add_triangularEndDepthSum_lt {t r b : ℝ} {D : TubeFace} {w : ℂ} (h0 : t * (c.lengthOffset + r) < b)
    (h1 : ∀ j, cornerInTriangle D j = true → t * (c.lengthOffset + r + c.neighbourDepth D j w) < b) : t * (c.lengthOffset + (r + c.triangularEndDepthSum D w)) < b := by
  by_cases hex : ∃ j0, c.neighbourDepth D j0 w ≠ 0
  · obtain ⟨j0, hj0⟩ := hex
    have : c.triangularEndDepthSum D w = if cornerInTriangle D j0 then c.neighbourDepth D j0 w else 0 := by
      unfold ConstantChoice.triangularEndDepthSum
      rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [neighbourDepth_eq_zero_of_ne G hj0 (Ne.symm hj)]) (by simp)]
    rw [this]
    split_ifs with h
    · have := h1 j0 h; linarith
    · simpa using h0
  · simp only [not_exists, not_not] at hex
    have : c.triangularEndDepthSum D w = 0 := by unfold ConstantChoice.triangularEndDepthSum; simp [hex]
    rw [this]; simpa using h0

lemma contDiffAt_tubeModelPotential {t : ℝ} {D : TubeFace} {p : ComplexTwoSpace} (ht : 0 ≤ t) (hp : p ∈ c.deepLocus D) (hR : tubeChart c.parameters D p ∈ c.enlargedRegion t) :
    ContDiffAt ℝ ∞ (c.tubeModelPotential t D) p := by
  have hu : tubeChart c.parameters D p ∈ genericLocus := hR.1
  have hlam := G.depth_tubeChart_eq_of_mem_deepLocus D p hp
  have hA : 0 < c.lengthOffset := by linarith [G.one_le_lengthOffset]
  have hr0 : 0 ≤ tubeLogWeight c.initialDepth D p := by rw [← hlam.1]; exact (G.depth_smooth_nonneg_exists_deep D _ hu).2.1
  have h9 : t * (c.lengthOffset + tubeLogWeight c.initialDepth D p) < 9 / 10 := by rw [← hlam.1]; exact (hR.2 D).1
  have hlbj : ∀ j, t * (c.lengthOffset + c.neighbourDepth D j p.2) < 9 / 10 := fun j => by rw [← hlam.2 j]; exact (hR.2 (neighborFace D j)).1
  have htri : ∀ j, cornerInTriangle D j = true → t * (c.lengthOffset + tubeLogWeight c.initialDepth D p + c.neighbourDepth D j p.2) < 9 / 10 := fun j h => by
    rw [← hlam.1, ← hlam.2 j]; exact (hR.2 D).2 j h
  have hlt := mul_lengthOffset_add_triangularEndDepthSum_lt G h9 htri
  have hlt0 : 0 ≤ c.triangularEndDepthSum D p.2 := Finset.sum_nonneg fun j _ => by split_ifs <;> simp [neighbourDepth_nonneg G]
  have h1 : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => -2 * logNorm q.1) p :=
    contDiffAt_const.mul (contDiffAt_comp_fst (y := p.2) (contDiffAt_logNorm hp.1))
  have hj : ∀ j, |t * c.lengthOffset| < 1 ∧ |t * (c.lengthOffset + c.neighbourDepth D j p.2)| < 1 := fun j => by
    have := hlbj j; have := neighbourDepth_nonneg G (D := D) (j := j) (w := p.2)
    exact ⟨abs_mul_lt_one_of_nonneg ht hA.le (by nlinarith), abs_mul_lt_one_of_nonneg ht (by linarith) (by linarith)⟩
  have h2 : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => c.basePotential t D q.2) p := by
    have hB := contDiffAt_basePotential_prod G hp.2.1 hp.2.2.1 hj
    have := ContDiffAt.comp (f := fun w : ℂ => (t, w)) p.2 hB (contDiffAt_const.prodMk contDiffAt_id)
    exact contDiffAt_comp_snd (x := p.1) this
  have hgam : ContDiffAt ℝ ∞ (rampedDepthCorrection c.initialDepth D) p.2 :=
    (G.isSmoothNear_rampedDepthCorrection D c.initialDepth (by linarith [G.two_le_initialDepth]) p.2 hp.2.1 hp.2.2.1).1.self_of_nhds
  have hraw : ContDiffAt ℝ ∞ (tubeLogWeight c.initialDepth D) p := by
    have : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => faceMultiplicity D * (-logNorm q.1 + rampedDepthCorrection c.initialDepth D q.2)) (p.1, p.2) :=
      contDiffAt_const.mul ((contDiffAt_comp_fst (contDiffAt_logNorm hp.1)).neg.add (contDiffAt_comp_snd hgam))
    exact this
  have hG : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => selfInteractionTerm c.lengthOffset t (tubeLogWeight c.initialDepth D q)) p :=
    (G.profileFunctionProperties.inv_sq_le_deriv_deriv_ownTerm c.lengthOffset t _ hA ht (by linarith) (by linarith)).1.self_of_nhds.comp p hraw
  have hltc : ContDiffAt ℝ ∞ (c.triangularEndDepthSum D) p.2 := by
    show ContDiffAt ℝ ∞ (fun w => ∑ j, if cornerInTriangle D j then c.neighbourDepth D j w else 0) p.2
    refine ContDiffAt.sum fun j _ => ?_
    by_cases htj : cornerInTriangle D j = true
    · simp only [htj, ↓reduceIte]; exact contDiffAt_neighbourDepth G hp.2.1 hp.2.2.1
    · simp only [htj, Bool.false_eq_true, ↓reduceIte]; exact contDiffAt_const
  have hF : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => farInteractionTerm c.lengthOffset t (tubeLogWeight c.initialDepth D q + c.triangularEndDepthSum D q.2)) p :=
    (G.profileFunctionProperties.deriv_deriv_farTerm_nonneg c.lengthOffset t _ ht (by linarith) (by linarith)).1.self_of_nhds.comp p
      (hraw.add (contDiffAt_comp_snd (x := p.1) hltc))
  exact ((h1.add h2).add hG).add hF

lemma isSmoothNear_tubeModelPotential {t : ℝ} {D : TubeFace} (ht : 0 ≤ t) {p : ComplexTwoSpace} (hp : p ∈ c.deepLocus D) (hR : tubeChart c.parameters D p ∈ c.enlargedRegion t) :
    IsSmoothNear (c.tubeModelPotential t D) p := by
  have hc : ContinuousAt (tubeChart c.parameters D) p := continuousAt_of_isSmoothLocalDiffeomorphAt ((G.parameters_isAdmissible.tubesAreOpenCharts D).2.2.2 p (mem_tubeDomain_of_mem_deepLocus G hp))
  filter_upwards [(G.isOpen_deepLocus D).mem_nhds hp, hc.preimage_mem_nhds ((isOpen_setOf_mul_lengthOffset_add_depth_lt G t (9 / 10)).mem_nhds hR)]
    with q hq hqR
  exact contDiffAt_tubeModelPotential G ht hq hqR

end
end MonopoleEquations.PotentialSmoothness
