import MonopoleEquations.ControlledCharts.SmoothStepAndEndCoordinate
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PotentialSmoothness

lemma contDiffAt_comp_snd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {x : E} {y : F} (h : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z : E × F => g z.2) (x, y) :=
  h.comp (x, y) contDiffAt_snd

lemma contDiffAt_comp_fst {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → ℝ} {x : E} {y : F} (h : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun z : E × F => g z.1) (x, y) :=
  h.comp (x, y) contDiffAt_fst

structure ConstantChoiceProperties (c : ConstantChoice) : Prop where
  parameters_isAdmissible : TubeAtlas c.parameters
  two_le_initialDepth : 2 ≤ c.initialDepth
  depthThreshold_le_initialDepth : depthThreshold c.parameters ≤ c.initialDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  two_mul_initialDepth_add_three_le_terminalDepth : 2 * c.initialDepth + 3 ≤ c.terminalDepth
  isSmoothNear_rampedDepthCorrection : ∀ D : TubeFace, ∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w
  mem_tubeDomain_of_tubeLogWeight_ge : ∀ D : TubeFace, ∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p → p ∈ tubeDomain c.parameters D
  isOpen_deepLocus : ∀ D, IsOpen (c.deepLocus D)
  endDepth_le_two_of_ne : ∀ D : TubeFace, ∀ w : ℂ, ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2
  depth_smooth_nonneg_exists_deep : ∀ D : TubeFace, ∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧
    (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u)
  depth_tubeChart_eq_of_mem_deepLocus : ∀ D : TubeFace, ∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    ∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2
  profileFunctionProperties : ProfileFunctionProperties
  faceSymmetryProperties : FaceSymmetryProperties

lemma eventually_depthThreshold_le_initialDepth_and_two_le : ∀ᶠ c in constantChoiceFilter, depthThreshold c.parameters ≤ c.initialDepth ∧ 2 ≤ c.initialDepth := by
  rw [eventually_constantChoiceFilter_iff]
  refine Eventually.of_forall fun k => ?_
  filter_upwards [eventually_ge_atTop (max (depthThreshold k) 2)] with s1 hs1
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨le_of_max_le_left hs1, le_of_max_le_right hs1⟩

lemma eventually_constantChoiceProperties [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ProfileFunctionProperties] [Fact FaceSymmetryProperties] : ∀ᶠ c in constantChoiceFilter, ConstantChoiceProperties c := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), eventually_depthThreshold_le_initialDepth_and_two_le] with c hD hL h0
  obtain ⟨hpk, _, hA, _, _, hS2, _, _, hs3, hD⟩ := hD
  exact ⟨hpk, h0.2, h0.1, hA, by linarith, fun D => (hD D).1,
    fun D p h1 h2 h3 h4 => ((hD D).2.1 p h1 h2 h3 h4).1, fun D => (hD D).2.2.2.1,
    fun D => (hD D).2.2.2.2.1, fun D u hu => ⟨((hL D).1 u hu).1, ((hL D).1 u hu).2.1, ((hL D).1 u hu).2.2.1⟩,
    fun D p hp => ⟨((hL D).2.1 p hp).1, ((hL D).2.1 p hp).2.1⟩, Fact.out, Fact.out⟩

lemma abs_mul_lt_one_of_nonneg {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (h : t * x < 1) : |t * x| < 1 := by
  rw [abs_of_nonneg (mul_nonneg ht hx)]; exact h

section
variable {c : ConstantChoice} (G : ConstantChoiceProperties c)
include G

lemma mem_tubeDomain_of_mem_deepLocus {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ c.deepLocus D) : p ∈ tubeDomain c.parameters D :=
  G.mem_tubeDomain_of_tubeLogWeight_ge D p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])

lemma contDiffAt_depth {D : TubeFace} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ (c.depth D) u := (G.depth_smooth_nonneg_exists_deep D u hu).1.self_of_nhds

lemma contDiffAt_depthCutoff {D : TubeFace} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ (c.depthCutoff D) u := by
  have := contDiff_smoothStep.contDiffAt.comp u ((contDiffAt_depth G (D := D) hu).sub (contDiffAt_const (c := c.terminalDepth)))
  exact this

lemma eventually_depthCutoff_eq_zero_of_depth_lt {D : TubeFace} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (h : c.depth D u < c.terminalDepth) : ∀ᶠ v in 𝓝 u, c.depthCutoff D v = 0 := by
  filter_upwards [(contDiffAt_depth G hu).continuousAt.eventually_lt continuousAt_const h] with v hv
  exact smoothStep_of_nonpos (by linarith)

lemma exists_mem_deepLocus_tubeChart_eq_of_not_depth_lt {D : TubeFace} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (h : ¬ c.depth D u < c.terminalDepth) : ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u :=
  (G.depth_smooth_nonneg_exists_deep D u hu).2.2 (by linarith [G.two_mul_initialDepth_add_three_le_terminalDepth])

lemma contDiffAt_pantsLogDensity {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : ContDiffAt ℝ ∞ pantsLogDensity w := (G.faceSymmetryProperties.planePotential_invariant_strictSubharmonic w h0 h1).1.self_of_nhds

lemma contDiffAt_pantsEndLogDensity_of_neighbourDepth_ne_zero {D : TubeFace} {j : Fin 3} {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) (h : c.neighbourDepth D j w ≠ 0) :
    ContDiffAt ℝ ∞ (pantsEndLogDensity D j) w :=
  contDiffAt_pantsEndLogDensity_of_endCoordinate_ne_zero (contDiffAt_pantsLogDensity G h0 h1) (endCoordinate_ne_zero_of_endDepth_ne_zero (by have := lt_of_smoothRamp_ne_zero h; exact (by linarith [G.two_le_initialDepth] : (0 : ℝ) < _).ne'))

lemma contDiffAt_depthCutoff_mul_extendByZero {D : TubeFace} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) :
    ContDiffAt ℝ ∞ (fun v => c.depthCutoff D v * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) v) u := by
  by_cases h : c.depth D u < c.terminalDepth
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_depthCutoff_eq_zero_of_depth_lt G hu h] with v hv; simp [hv]
  · obtain ⟨p, hp, rfl⟩ := exists_mem_deepLocus_tubeChart_eq_of_not_depth_lt G hu h
    have hd := mem_tubeDomain_of_mem_deepLocus G hp
    exact (contDiffAt_depthCutoff G hu).mul (contDiffAt_extendByZero_tubeChart G.parameters_isAdmissible D hd (G.faceSymmetryProperties.tubeLogDensityRatio_eq_baseFace c.parameters G.parameters_isAdmissible D p hd).2.self_of_nhds)

lemma contDiffAt_depthCutoff_mul_depthCutoff_neighborFace_mul_sub {D : TubeFace} {j : Fin 3} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) :
    ContDiffAt ℝ ∞ (fun v => c.depthCutoff D v * c.depthCutoff (neighborFace D j) v * (extendByZero c.parameters (neighborFace D j) (tubeLogDensityRatio c.parameters (neighborFace D j)) v -
      extendByZero c.parameters D (fun p => pantsEndLogDensity D j p.2) v)) u := by
  by_cases h1 : c.depth D u < c.terminalDepth
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_depthCutoff_eq_zero_of_depth_lt G hu h1] with v hv; simp [hv]
  by_cases h2 : c.depth (neighborFace D j) u < c.terminalDepth
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_depthCutoff_eq_zero_of_depth_lt G hu h2] with v hv; simp [hv]
  obtain ⟨p, hp, hpu⟩ := exists_mem_deepLocus_tubeChart_eq_of_not_depth_lt G hu h1
  obtain ⟨q, hq, hqu⟩ := exists_mem_deepLocus_tubeChart_eq_of_not_depth_lt G hu h2
  have e1 : ContDiffAt ℝ ∞ (extendByZero c.parameters (neighborFace D j) (tubeLogDensityRatio c.parameters (neighborFace D j))) u := by
    rw [← hqu]
    exact contDiffAt_extendByZero_tubeChart G.parameters_isAdmissible _ (mem_tubeDomain_of_mem_deepLocus G hq) (G.faceSymmetryProperties.tubeLogDensityRatio_eq_baseFace c.parameters G.parameters_isAdmissible _ q (mem_tubeDomain_of_mem_deepLocus G hq)).2.self_of_nhds
  have hlb : c.neighbourDepth D j p.2 ≠ 0 := by
    rw [← (G.depth_tubeChart_eq_of_mem_deepLocus D p hp).2 j, hpu]; exact ne_of_gt (by linarith [G.two_mul_initialDepth_add_three_le_terminalDepth, G.two_le_initialDepth])
  have e2 : ContDiffAt ℝ ∞ (extendByZero c.parameters D (fun p => pantsEndLogDensity D j p.2)) u := by
    rw [← hpu]
    exact contDiffAt_extendByZero_tubeChart G.parameters_isAdmissible D (mem_tubeDomain_of_mem_deepLocus G hp) ((contDiffAt_pantsEndLogDensity_of_neighbourDepth_ne_zero G hp.2.1 hp.2.2.1 hlb).comp p contDiffAt_snd)
  exact ((contDiffAt_depthCutoff G hu).mul (contDiffAt_depthCutoff G hu)).mul (e1.sub e2)

lemma contDiffAt_overlapCorrection {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ c.overlapCorrection u := by
  show ContDiffAt ℝ ∞ (fun u => ∑ D, c.depthCutoff D u * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u -
    (∑ D, ∑ j, c.depthCutoff D u * c.depthCutoff (neighborFace D j) u *
      (extendByZero c.parameters (neighborFace D j) (tubeLogDensityRatio c.parameters (neighborFace D j)) u - extendByZero c.parameters D (fun p => pantsEndLogDensity D j p.2) u)) / 2) u
  exact (ContDiffAt.sum fun D _ => contDiffAt_depthCutoff_mul_extendByZero G hu).sub
    ((ContDiffAt.sum fun D _ => ContDiffAt.sum fun j _ => contDiffAt_depthCutoff_mul_depthCutoff_neighborFace_mul_sub G hu).div_const 2)

lemma isSmoothNear_overlapCorrection_and_eventually_eq_zero : ∀ u ∈ genericLocus, IsSmoothNear c.overlapCorrection u ∧ ((∀ D, c.depth D u < c.terminalDepth) → c.overlapCorrection =ᶠ[𝓝 u] fun _ => 0) := by
  intro u hu
  refine ⟨Filter.eventually_of_mem (G.faceSymmetryProperties.isOpen_genericLocus_and_potentials_smooth.1.mem_nhds hu) fun v hv => contDiffAt_overlapCorrection G hv, fun h => ?_⟩
  have : ∀ᶠ v in 𝓝 u, ∀ D, c.depthCutoff D v = 0 := Filter.eventually_all.2 fun D => eventually_depthCutoff_eq_zero_of_depth_lt G hu (h D)
  filter_upwards [this] with v hv
  simp [ConstantChoice.overlapCorrection, hv]

lemma contDiffAt_neighbourDepth {D : TubeFace} {j : Fin 3} {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : ContDiffAt ℝ ∞ (c.neighbourDepth D j) w :=
  ((G.isSmoothNear_rampedDepthCorrection D c.initialDepth (by linarith [G.two_le_initialDepth]) w h0 h1).2 j).self_of_nhds

lemma neighbourDepth_nonneg {D : TubeFace} {j : Fin 3} {w : ℂ} : 0 ≤ c.neighbourDepth D j w := smoothRamp_nonneg (by linarith [G.two_le_initialDepth])

lemma contDiffAt_smoothStep_mul_pantsEndLogDensity {D : TubeFace} {j : Fin 3} {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ContDiffAt ℝ ∞ (fun w => smoothStep (c.neighbourDepth D j w - c.terminalDepth) * pantsEndLogDensity D j w) w := by
  by_cases h : c.neighbourDepth D j w < c.terminalDepth
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiffAt_neighbourDepth G h0 h1).continuousAt.eventually_lt continuousAt_const h] with v hv
    simp [smoothStep_of_nonpos (by linarith : c.neighbourDepth D j v - c.terminalDepth ≤ 0)]
  · have hne : c.neighbourDepth D j w ≠ 0 := ne_of_gt (by linarith [G.two_mul_initialDepth_add_three_le_terminalDepth, G.two_le_initialDepth])
    have := (contDiff_smoothStep.contDiffAt.comp w ((contDiffAt_neighbourDepth G (D := D) (j := j) h0 h1).sub
      (contDiffAt_const (c := c.terminalDepth)))).mul (contDiffAt_pantsEndLogDensity_of_neighbourDepth_ne_zero G h0 h1 hne)
    exact this

lemma contDiffAt_basePotential_prod {t : ℝ} {D : TubeFace} {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1)
    (hj : ∀ j, |t * c.lengthOffset| < 1 ∧ |t * (c.lengthOffset + c.neighbourDepth D j w)| < 1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => c.basePotential z.1 D z.2) (t, w) := by
  show ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => pantsLogDensity z.2 + ∑ j, (-(smoothStep (c.neighbourDepth D j z.2 - c.terminalDepth) * pantsEndLogDensity D j z.2) +
    selfInteractionTerm c.lengthOffset z.1 (c.neighbourDepth D j z.2) + if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset z.1 (c.neighbourDepth D j z.2))) (t, w)
  refine (contDiffAt_comp_snd (contDiffAt_pantsLogDensity G h0 h1)).add (ContDiffAt.sum fun j _ => ?_)
  obtain ⟨hG, hF⟩ := contDiffAt_selfInteractionTerm_and_farInteractionTerm_comp G.profileFunctionProperties (contDiffAt_neighbourDepth G (D := D) (j := j) h0 h1) (by linarith [G.one_le_lengthOffset])
    (by linarith [G.one_le_lengthOffset, neighbourDepth_nonneg G (D := D) (j := j) (w := w)]) (hj j).1 (hj j).2
  refine ((contDiffAt_comp_snd (contDiffAt_smoothStep_mul_pantsEndLogDensity G h0 h1)).neg.add hG).add ?_
  by_cases ht : cornerInTriangle D j = true
  · simp only [ht, ↓reduceIte]; exact contDiffAt_const
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact hF

lemma isSmoothNear_basePotential_prod : ∀ (t : ℝ) D (w : ℂ), 0 ≤ t → w ≠ 0 → w ≠ 1 → (∀ j, t * (c.lengthOffset + c.neighbourDepth D j w) < 1) →
    IsSmoothNear (fun z : ℝ × ℂ => c.basePotential z.1 D z.2) (t, w) := by
  intro t D w ht h0 h1 hj
  have hA : 0 ≤ c.lengthOffset := by linarith [G.one_le_lengthOffset]
  have e0 : ∀ᶠ z : ℝ × ℂ in 𝓝 (t, w), z.2 ≠ 0 := continuousAt_snd.eventually_ne h0
  have e1 : ∀ᶠ z : ℝ × ℂ in 𝓝 (t, w), z.2 ≠ 1 := continuousAt_snd.eventually_ne h1
  have e2 : ∀ᶠ z : ℝ × ℂ in 𝓝 (t, w), ∀ j, |z.1 * c.lengthOffset| < 1 ∧ |z.1 * (c.lengthOffset + c.neighbourDepth D j z.2)| < 1 := by
    refine Filter.eventually_all.2 fun j => ?_
    have hl := neighbourDepth_nonneg G (D := D) (j := j) (w := w)
    have hc1 : ContinuousAt (fun z : ℝ × ℂ => |z.1 * c.lengthOffset|) (t, w) := by fun_prop
    have hc2 : ContinuousAt (fun z : ℝ × ℂ => |z.1 * (c.lengthOffset + c.neighbourDepth D j z.2)|) (t, w) :=
      (contDiffAt_fst.mul (contDiffAt_const.add (contDiffAt_comp_snd (contDiffAt_neighbourDepth G (D := D) (j := j) h0 h1)))).continuousAt.abs
    refine (hc1.eventually_lt continuousAt_const ?_).and (hc2.eventually_lt continuousAt_const ?_)
    · exact abs_mul_lt_one_of_nonneg ht hA (by nlinarith [hj j])
    · exact abs_mul_lt_one_of_nonneg ht (by linarith) (hj j)
  filter_upwards [e0, e1, e2] with z hz0 hz1 hz2
  exact contDiffAt_basePotential_prod G hz0 hz1 hz2

end
end MonopoleEquations.PotentialSmoothness
