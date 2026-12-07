import MonopoleEquations.WeightedAnalysis.PerturbationSmoothExtension
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedPerturbation
open InnerProductScale

section
variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST)

theorem completedAction_toCompletedLevel [Fact ContinuousExtensionProperties] (hV : 𝒮.IsWellPosed) (t : ℝ) (w : SA) (u : SX) :
    GaugeRegularitySeparateTarget.completedAction 𝒮 7 t (𝒮.algebraScale.toCompletedLevel (7 + 2) w) (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.gaugeAct t w u) := by
  unfold GaugeRegularitySeparateTarget.completedAction
  rw [RealizationFormulas.bilinearExtension_toCompletedLevel _ _ _ (RealizationFormulas.isBoundedBilinear_configAction hV le_rfl),
    RealizationFormulas.continuousExtension_toCompletedLevel _ _ ((hV.isSmoothFirstOrderPath_covariantDeriv (7 + 1)).1 t),
    RealizationFormulas.bilinearExtension_toCompletedLevel _ _ _ (RealizationFormulas.isBoundedBilinear_inhomogeneousTerm hV le_rfl), ScaledGaugeSliceSystem.gaugeAct, map_add]

theorem continuous_completedAction (t : ℝ) :
    Continuous fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) => GaugeRegularitySeparateTarget.completedAction 𝒮 7 t p.1 p.2 := by
  unfold GaugeRegularitySeparateTarget.completedAction; fun_prop

theorem completedPerturbation_eq (N : ℝ → SX → SY) (t : ℝ) :
    𝒮.completedPerturbation N t = fun x => 𝒮.equationScale.inclusion (7 + 1) 7 (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t x) := rfl

theorem completedPerturbation_toCompletedLevel [Fact ContinuousExtensionProperties] {N : ℝ → SX → SY} (hN : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale N) (t : ℝ) (u : SX) :
    𝒮.completedPerturbation N t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.equationScale.toCompletedLevel 7 (N t u) := by
  rw [completedPerturbation_eq]; beta_reduce
  rw [(isSmoothExtension_smoothExtension _ _ _ (hN (7 + 1) (by norm_num))).2, GaugeRegularitySeparateTarget.inclusion_toCompletedLevel _ (by norm_num)]

theorem contDiffOn_completedPerturbation {N : ℝ → SX → SY} (hN : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale N) :
    ContDiffOn ℝ ∞ (fun z : ℝ × 𝒮.configScale.CompletedLevel (7 + 1) => 𝒮.completedPerturbation N z.1 z.2) univ :=
  ((𝒮.equationScale.inclusion (7 + 1) 7).contDiff.comp (isSmoothExtension_smoothExtension _ _ _ (hN (7 + 1) (by norm_num))).1).contDiffOn

theorem isFiniteRankLimit_fderiv_completedPerturbation [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] (hV : 𝒮.IsWellPosed) {N : ℝ → SX → SY}
    (hN : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale N) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) : IsFiniteRankLimit (fderiv ℝ (𝒮.completedPerturbation N t) x) := by
  have hd : DifferentiableAt ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t) x :=
    (contDiff_smoothExtension _ _ _ (hN (7 + 1) (by norm_num)) t).differentiable (by simp) x
  have hD : HasFDerivAt (fun x => 𝒮.equationScale.inclusion (7 + 1) 7 (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t x))
      ((𝒮.equationScale.inclusion (7 + 1) 7).comp (fderiv ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t) x)) x :=
    (𝒮.equationScale.inclusion (7 + 1) 7).hasFDerivAt.comp x hd.hasFDerivAt
  rw [completedPerturbation_eq, hD.fderiv]
  have hK : IsFiniteRankLimit (𝒮.equationScale.inclusion (7 + 1) 7) :=
    ((Fact.out : InclusionProperties) SY 𝒮.equationScale).2.1 hV.isAdmissible_equation.hasCompactEmbedding (7 + 1) 7 (by norm_num)
  exact ((Fact.out : ApproximableIsClosedIdeal) (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7)).2.2.2.2.2.1 _ _ hK

variable {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}

theorem completedPerturbation_action [Fact ContinuousExtensionProperties] (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) {N : ℝ → SX → SY}
    {DN : ℝ → SX → SX →ₗ[ℝ] SY} (hN : 𝒮.IsEquivariantPerturbation N DN) (t : ℝ) (g : G) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    𝒮.completedPerturbation N t (𝒢.action t g x) = 𝒢.equationAction g (𝒮.completedPerturbation N t x) := by
  have hL := isSmoothExtension_smoothExtension 𝒮.configScale 𝒮.equationScale N (hN.extendsSmoothly (7 + 1) (by norm_num))
  have hf : Continuous (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t) :=
    (contDiff_smoothExtension _ _ _ (hN.extendsSmoothly (7 + 1) (by norm_num)) t).continuous
  rw [GaugeRegularitySeparateTarget.action_eq_completedAction 𝒮 hR, hR.equationAction_eq, completedPerturbation_eq]
  let F1 := fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) =>
    𝒮.equationScale.inclusion (7 + 1) 7 (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t (GaugeRegularitySeparateTarget.completedAction 𝒮 7 t p.1 p.2))
  let F2 := fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) =>
    𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationAction p.1 (𝒮.equationScale.inclusion (7 + 1) 7 (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t p.2))
  have hEq : EqOn F1 F2 ((𝒮.algebraScale.toCompletedLevel (7 + 2) '' 𝒮.gaugeGroup) ×ˢ range (𝒮.configScale.toCompletedLevel (7 + 1))) := by
    rintro ⟨_, _⟩ ⟨⟨w, hw, rfl⟩, ⟨u, rfl⟩⟩
    simp only [F1, F2]
    rw [completedAction_toCompletedLevel 𝒮 hV, hL.2, hL.2, GaugeRegularitySeparateTarget.inclusion_toCompletedLevel _ (by norm_num), GaugeRegularitySeparateTarget.inclusion_toCompletedLevel _ (by norm_num),
      RealizationFormulas.bilinearExtension_toCompletedLevel _ _ _ (RealizationFormulas.isBoundedBilinear_equationAction hV le_rfl), hN.map_gaugeAct t w hw u]
  have c1 : Continuous F1 := (𝒮.equationScale.inclusion (7 + 1) 7).continuous.comp (hf.comp (continuous_completedAction 𝒮 t))
  have c2 : Continuous F2 := (continuous_const.clm_apply continuous_fst).clm_apply
    ((𝒮.equationScale.inclusion (7 + 1) 7).continuous.comp (hf.comp continuous_snd))
  have hcl := hEq.closure c1 c2
  rw [closure_prod_eq, (GaugeRegularitySeparateTarget.denseRange_toCompletedLevel _ _).closure_range, ← hR.range_eq_closure] at hcl
  exact hcl (show (val g, x) ∈ range val ×ˢ univ from ⟨⟨g, rfl⟩, mem_univ x⟩)

theorem isOpen_completedDomain (O : Set SX) : IsOpen (𝒮.completedDomain O) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨ε, hε, h⟩
  refine ⟨ε / 2, half_pos hε, fun z1 hz1 => ⟨ε / 2, half_pos hε, fun u hu => h u ?_⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq] at hz1
  have h2 := (le_max_right _ _).trans_lt hz1
  have := dist_triangle (𝒮.configScale.toCompletedLevel (7 + 1) u) z1.2 z.2
  linarith

theorem mk_toCompletedLevel_mem_completedDomain_iff [Fact ContinuousExtensionProperties] {O : Set SX} (hO : 𝒮.IsInvariantOpenDomain O) (t : ℝ) (u : SX) :
    (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ 𝒮.completedDomain O ↔ u ∈ O := by
  constructor
  · rintro ⟨ε, hε, h⟩; exact h u (by simpa using hε)
  · intro hu
    obtain ⟨ε, hε, h⟩ := hO.exists_levelNorm_ball_subset u hu
    refine ⟨ε, hε, fun u' hu' => h u' ?_⟩
    have e := norm_toCompletedLevel_eq_levelNorm 𝒮.configScale (7 + 1) (u' - u)
    rw [dist_eq_norm, ← map_sub, e] at hu'
    exact hu'

theorem mem_of_gaugeAct_mem (hV : 𝒮.IsWellPosed) {O : Set SX} (hO : 𝒮.IsInvariantOpenDomain O) (t : ℝ) (w : SA) (hw : w ∈ 𝒮.gaugeGroup) (u : SX)
    (h : 𝒮.gaugeAct t w u ∈ O) : u ∈ O := by
  obtain ⟨hs, -, hsw⟩ := hV.star_mem_and_mul_star_eq_one w hw
  have h1 := hO.gaugeAct_mem t _ hs _ h
  have h2 : 𝒮.gaugeAct t 𝒮.one u = u := by
    simp only [ScaledGaugeSliceSystem.gaugeAct, hV.representation_one.1, hV.covariantDeriv_one, map_zero, LinearMap.zero_apply, add_zero]
  rwa [← hV.act_mul t _ hs _ hw, hsw, h2] at h1

theorem action_mem_completedDomain [Fact ContinuousExtensionProperties] (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hG : 𝒢.IsAdmissible) {O : Set SX}
    (hO : 𝒮.IsInvariantOpenDomain O) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) (g : G) (hx : (t, x) ∈ 𝒮.completedDomain O) :
    (t, 𝒢.action t g x) ∈ 𝒮.completedDomain O := by
  obtain ⟨ε, hε, hO'⟩ := hx
  have hx0 : GaugeRegularitySeparateTarget.completedAction 𝒮 7 t (val g⁻¹) (𝒢.action t g x) = x := by
    rw [← GaugeRegularitySeparateTarget.action_eq_completedAction 𝒮 hR, ← hG.act_mul, inv_mul_cancel, hG.act_one]
  have hc := (continuous_completedAction 𝒮 t).continuousAt (x := (val g⁻¹, 𝒢.action t g x))
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc ε hε
  have hmem : val g⁻¹ ∈ closure (𝒮.algebraScale.toCompletedLevel (7 + 2) '' 𝒮.gaugeGroup) := hR.range_eq_closure ▸ ⟨g⁻¹, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hwd⟩ := Metric.mem_closure_iff.1 hmem δ hδ
  refine ⟨δ, hδ, fun u hu => mem_of_gaugeAct_mem 𝒮 hV hO t w hw u (hO' _ ?_)⟩
  have h1 : dist ((𝒮.algebraScale.toCompletedLevel (7 + 2) w, 𝒮.configScale.toCompletedLevel (7 + 1) u) : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1))
      (val g⁻¹, 𝒢.action t g x) < δ := by
    rw [Prod.dist_eq]; exact max_lt (by rw [dist_comm]; exact hwd) hu
  have h2 := hδ' h1
  simp only at h2
  rwa [completedAction_toCompletedLevel 𝒮 hV, hx0] at h2
end

end CompletedPerturbation
end MonopoleEquations
