import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompletionInteriorDomain
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationPerturbation

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}

def extendedGaugeAction (t : ℝ) (h : 𝒮.algebraScale.CompletedLevel (7 + 2)) (x : 𝒮.configScale.CompletedLevel (7 + 1)) : 𝒮.configScale.CompletedLevel (7 + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep h x +
    𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling (𝒮.algebraScale.continuousExtension 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t) h) h

theorem action_eq_extendedGaugeAction (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (g : G) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    𝒢.action t g x = extendedGaugeAction 𝒮 t (val g) x := by
  rw [hR.action_eq, hR.configurationAction_eq]; rfl

theorem continuous_extendedGaugeAction (hV : 𝒮.IsAdmissible) :
    Continuous (fun p : ℝ × 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) => extendedGaugeAction 𝒮 p.1 p.2.1 p.2.2) := by
  have hn : Continuous fun t => 𝒮.algebraScale.continuousExtension 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t) :=
    ((hV.smoothFirstOrder_covariantDeriv (7 + 1)).2).continuous
  unfold extendedGaugeAction
  refine Continuous.add ?_ ?_
  · exact (continuous_const.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  · exact (continuous_const.clm_apply ((hn.comp continuous_fst).clm_apply continuous_snd.fst)).clm_apply
      continuous_snd.fst

theorem extendedGaugeAction_toCompletedLevel (hE : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (t : ℝ) (w : SA) (u : SX) :
    extendedGaugeAction 𝒮 t (𝒮.algebraScale.toCompletedLevel (7 + 2) w) (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.gaugeAction t w u) := by
  unfold extendedGaugeAction ScaledGaugeSystem.gaugeAction
  rw [extBilinear_toCompletedLevel hE _ _ _ _ _ _ _ (hV.configRep_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).1,
    ext_toCompletedLevel hE _ _ _ _ _ ((hV.smoothFirstOrder_covariantDeriv (7 + 1)).1 t),
    extBilinear_toCompletedLevel hE _ _ _ _ _ _ _ (hV.derivCoupling_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).2, map_add]

theorem action_mem_completionInteriorDomain_of_realizes (hE : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hG : 𝒢.IsAdmissible)
    (O : Set (ℝ × SX)) (hO : ∀ t u w, w ∈ 𝒮.gaugeGroup → (t, 𝒮.gaugeAction t w u) ∈ O → (t, u) ∈ O)
    (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) (g : G) (hx : (t, x) ∈ completionInteriorDomain 𝒮.configScale (7 + 1) O) :
    (t, 𝒢.action t g x) ∈ completionInteriorDomain 𝒮.configScale (7 + 1) O := by
  obtain ⟨ε, hε, hO'⟩ := hx
  have hx0 : extendedGaugeAction 𝒮 t (val g⁻¹) (𝒢.action t g x) = x := by
    rw [← action_eq_extendedGaugeAction 𝒮 hR, ← hG.act_mul, inv_mul_cancel, hG.act_one]
  have hc := (continuous_extendedGaugeAction 𝒮 hV).continuousAt (x := (t, val g⁻¹, 𝒢.action t g x))
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (ε / 2) (half_pos hε)
  have hmem : val g⁻¹ ∈ closure (𝒮.algebraScale.toCompletedLevel (7 + 2) '' 𝒮.gaugeGroup) := hR.range_eq_closure ▸ ⟨g⁻¹, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hwd⟩ :=
    Metric.mem_closure_iff.1 hmem (min δ (ε / 2)) (lt_min hδ (half_pos hε))
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun z' hz' => ?_⟩
  apply hO z'.1 z'.2 w hw
  apply hO'
  rw [Prod.dist_eq] at hz'
  have hz1 := (le_max_left _ _).trans_lt hz'
  have hz2 := (le_max_right _ _).trans_lt hz'
  have h1 : dist ((z'.1, 𝒮.algebraScale.toCompletedLevel (7 + 2) w, 𝒮.configScale.toCompletedLevel (7 + 1) z'.2) : ℝ × 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1))
      (t, val g⁻¹, 𝒢.action t g x) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt (hz1.trans_le (min_le_left _ _)) (max_lt ?_ (hz2.trans_le (min_le_left _ _)))
    rw [dist_comm]; exact hwd.trans_le (min_le_left _ _)
  have h2 := hδ' h1
  simp only at h2
  rw [extendedGaugeAction_toCompletedLevel 𝒮 hE hV, hx0] at h2
  rw [Prod.dist_eq]
  refine max_lt ?_ (by linarith)
  have := hz1.trans_le (min_le_right _ _)
  simp only at this ⊢
  linarith

theorem neg_inclusion_action_eq_of_smooth_equivariant (hE : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val)
    (f : ℝ → 𝒮.configScale.CompletedLevel (7 + 1) → 𝒮.equationScale.CompletedLevel (7 + 1)) (hf : ∀ t, Continuous (f t))
    (hsm : ∀ t, ∀ w ∈ 𝒮.gaugeGroup, ∀ u, ∃ y0 y1 : SY, f t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.equationScale.toCompletedLevel (7 + 1) y0 ∧
      f t (𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.gaugeAction t w u)) = 𝒮.equationScale.toCompletedLevel (7 + 1) y1 ∧ y1 = 𝒮.equationRep w y0)
    (t : ℝ) (g : G) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    -𝒮.equationScale.inclusion (7 + 1) 7 (f t (𝒢.action t g x)) = 𝒢.equationAction g (-𝒮.equationScale.inclusion (7 + 1) 7 (f t x)) := by
  rw [map_neg, neg_inj, action_eq_extendedGaugeAction 𝒮 hR, hR.equationAction_eq]
  let F1 := fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) => 𝒮.equationScale.inclusion (7 + 1) 7 (f t (extendedGaugeAction 𝒮 t p.1 p.2))
  let F2 := fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) =>
    𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep p.1 (𝒮.equationScale.inclusion (7 + 1) 7 (f t p.2))
  have hEq : EqOn F1 F2 ((𝒮.algebraScale.toCompletedLevel (7 + 2) '' 𝒮.gaugeGroup) ×ˢ range (𝒮.configScale.toCompletedLevel (7 + 1))) := by
    rintro ⟨_, _⟩ ⟨⟨w, hw, rfl⟩, ⟨u, rfl⟩⟩
    obtain ⟨y0, y1, h0, h1, rfl⟩ := hsm t w hw u
    simp only [F1, F2]
    rw [extendedGaugeAction_toCompletedLevel 𝒮 hE hV, h1, h0, inclusion_toCompletedLevel hE _ (by norm_num), inclusion_toCompletedLevel hE _ (by norm_num),
      extBilinear_toCompletedLevel hE _ _ _ _ _ _ _ (hV.equationRep_isTameBilinear (7 + 2) 7 (by norm_num) (by norm_num)).1]
  have c1 : Continuous F1 := (𝒮.equationScale.inclusion (7 + 1) 7).continuous.comp
    ((hf t).comp ((continuous_extendedGaugeAction 𝒮 hV).comp (continuous_const.prodMk continuous_id)))
  have c2 : Continuous F2 := (continuous_const.clm_apply continuous_fst).clm_apply
    ((𝒮.equationScale.inclusion (7 + 1) 7).continuous.comp ((hf t).comp continuous_snd))
  have hcl := hEq.closure c1 c2
  rw [closure_prod_eq, (denseRange_toCompletedLevel hE _ _).closure_range, ← hR.range_eq_closure] at hcl
  exact hcl (show (val g, x) ∈ range val ×ˢ univ from ⟨⟨g, rfl⟩, mem_univ x⟩)

theorem pert_neg_inclusion_of_contDiff (hC : ApproximableIsClosedIdeal) (hI : InclusionProperties) (hV : 𝒮.IsAdmissible)
    (f : ℝ → 𝒮.configScale.CompletedLevel (7 + 1) → 𝒮.equationScale.CompletedLevel (7 + 1)) (hf : ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (7 + 1) => f z.1 z.2)
    (heqv : ∀ t g x, -𝒮.equationScale.inclusion (7 + 1) 7 (f t (𝒢.action t g x)) = 𝒢.equationAction g (-𝒮.equationScale.inclusion (7 + 1) 7 (f t x))) :
    𝒢.IsEquivariantPerturbation univ (fun t x => -𝒮.equationScale.inclusion (7 + 1) 7 (f t x)) := by
  refine ⟨?_, fun t x g _ => heqv t g x, fun t x _ => ?_⟩
  · exact ((𝒮.equationScale.inclusion (7 + 1) 7).contDiff.comp hf).neg.contDiffOn
  · have hft : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hd : DifferentiableAt ℝ (f t) x := (hft.differentiable (by simp)) x
    have hD : HasFDerivAt (fun x => -𝒮.equationScale.inclusion (7 + 1) 7 (f t x))
        (-((𝒮.equationScale.inclusion (7 + 1) 7).comp (fderiv ℝ (f t) x))) x :=
      ((𝒮.equationScale.inclusion (7 + 1) 7).hasFDerivAt.comp x hd.hasFDerivAt).neg
    rw [hD.fderiv, ← neg_one_smul ℝ]
    have hK : IsFiniteRankLimit (𝒮.equationScale.inclusion (7 + 1) 7) := (hI SY 𝒮.equationScale).2.1 hV.equation_isAdmissible.hasCompactEmbedding (7 + 1) 7 (by norm_num)
    have h6 := (hC (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7)).2.2.2.2.2.1 _ (fderiv ℝ (f t) x) hK
    exact (hC (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.equationScale.CompletedLevel 7)).2.2.1 _ _ h6
end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem good_withF_add_of_pert (hS : OperationsPreserveAdmissibility) {𝒢 : ParametrizedGaugeSystem X Y L L' G} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0} (hG : 𝒢.IsOrientedIndexZero R)
    (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) (σ : ℝ → X → Y) (hσ : 𝒢.IsEquivariantPerturbation univ σ) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) (𝒢.domain ∩ O)).IsOrientedIndexZero R := by
  have hΩ : 𝒢.IsOpenInvariant (𝒢.domain ∩ O) :=
    ⟨hG.isAdmissible.isOpen_domain.inter hO.1, fun t x g h => ⟨hG.isAdmissible.act_mem_domain t x g h.1, hO.2 t x g h.2⟩⟩
  obtain ⟨-, -, h3, -⟩ := hS X Y L L' G 𝒢 hG.isAdmissible
  obtain ⟨hv, ha, ho⟩ := h3 _ σ hΩ inter_subset_left
    ⟨hσ.contDiffOn.mono (subset_univ _), fun t x g _ => hσ.apply_action_eq t x g trivial, fun t x _ => hσ.isFiniteRankLimit_fderiv t x trivial⟩
  exact ⟨hv, ha hG.cutoffPerturbable, ho 0 R hG.invariantOrientation⟩
end

end RealizationPerturbation
end MonopoleEquations
