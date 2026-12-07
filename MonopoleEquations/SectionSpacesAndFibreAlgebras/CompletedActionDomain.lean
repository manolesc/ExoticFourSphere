import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbationEquivarianceEstimates
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedActionDomain
open RealizationPerturbation

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

def actionOnHk (k : ℕ) (t : ℝ) (h : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : 𝒮.configScale.CompletedLevel (k + 1)) : 𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep h x +
    𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) h) h

theorem action_eq_actionOnHk (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (g : G) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.action t g x = actionOnHk 𝒮 k t (val g) x := by
  rw [hR.action_eq, hR.configurationAction_eq]; rfl

theorem continuous_actionOnHk (hV : 𝒮.IsAdmissible) :
    Continuous (fun p : ℝ × 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) => actionOnHk 𝒮 k p.1 p.2.1 p.2.2) := by
  have hn : Continuous fun t => 𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) :=
    ((hV.smoothFirstOrder_covariantDeriv (k + 1)).2).continuous
  unfold actionOnHk
  refine Continuous.add ?_ ?_
  · exact (continuous_const.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  · exact (continuous_const.clm_apply ((hn.comp continuous_fst).clm_apply continuous_snd.fst)).clm_apply
      continuous_snd.fst

theorem actionOnHk_toCompletedLevel (hE : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (t : ℝ) (w : SA) (u : SX) :
    actionOnHk 𝒮 k t (𝒮.algebraScale.toCompletedLevel (k + 2) w) (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction t w u) := by
  unfold actionOnHk ScaledGaugeSystem.gaugeAction
  rw [extBilinear_toCompletedLevel hE _ _ _ _ _ _ _ (hV.configRep_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).1,
    ext_toCompletedLevel hE _ _ _ _ _ ((hV.smoothFirstOrder_covariantDeriv (k + 1)).1 t),
    extBilinear_toCompletedLevel hE _ _ _ _ _ _ _ (hV.derivCoupling_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).2, map_add]

theorem action_mem_completionInteriorDomain (hE : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hG : 𝒢.SatisfiesGlobalAxioms)
    (O : Set (ℝ × SX)) (hO : ∀ t u w, w ∈ 𝒮.gaugeGroup → (t, 𝒮.gaugeAction t w u) ∈ O → (t, u) ∈ O)
    (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (g : G) (hx : (t, x) ∈ completionInteriorDomain 𝒮.configScale (k + 1) O) :
    (t, 𝒢.action t g x) ∈ completionInteriorDomain 𝒮.configScale (k + 1) O := by
  obtain ⟨ε, hε, hO'⟩ := hx
  have hx0 : actionOnHk 𝒮 k t (val g⁻¹) (𝒢.action t g x) = x := by
    rw [← action_eq_actionOnHk 𝒮 hR, ← hG.action_mul, inv_mul_cancel, hG.action_one]
  have hc := (continuous_actionOnHk 𝒮 hV).continuousAt (x := (t, val g⁻¹, 𝒢.action t g x))
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (ε / 2) (half_pos hε)
  have hmem : val g⁻¹ ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) := hR.range_eq_closure ▸ ⟨g⁻¹, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hwd⟩ :=
    Metric.mem_closure_iff.1 hmem (min δ (ε / 2)) (lt_min hδ (half_pos hε))
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun z' hz' => ?_⟩
  apply hO z'.1 z'.2 w hw
  apply hO'
  rw [Prod.dist_eq] at hz'
  have hz1 := (le_max_left _ _).trans_lt hz'
  have hz2 := (le_max_right _ _).trans_lt hz'
  have h1 : dist ((z'.1, 𝒮.algebraScale.toCompletedLevel (k + 2) w, 𝒮.configScale.toCompletedLevel (k + 1) z'.2) : ℝ × 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1))
      (t, val g⁻¹, 𝒢.action t g x) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt (hz1.trans_le (min_le_left _ _)) (max_lt ?_ (hz2.trans_le (min_le_left _ _)))
    rw [dist_comm]; exact hwd.trans_le (min_le_left _ _)
  have h2 := hδ' h1
  simp only at h2
  rw [actionOnHk_toCompletedLevel 𝒮 hE hV hk, hx0] at h2
  rw [Prod.dist_eq]
  refine max_lt ?_ (by linarith)
  have := hz1.trans_le (min_le_right _ _)
  simp only at this ⊢
  linarith
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem norm_toCompletedLevel_eight_le (hE : ContinuousExtensionProperties) {k : ℕ} (hk : 7 ≤ k) (v : B.configCocycle.smoothSections) :
    ‖𝒮.configScale.toCompletedLevel (7 + 1) v‖ ≤ ‖𝒮.configScale.toCompletedLevel (k + 1) v‖ := by
  rw [norm_toCompletedLevel hE, norm_toCompletedLevel hE, InnerProductScale.levelNorm, InnerProductScale.levelNorm]
  exact Real.sqrt_le_sqrt (ip_apply_self_le_of_le _ (by omega) v)

theorem toCompletedLevel_mem_completionInteriorDomain (hjet : ChartJetNormBound) (hE : ContinuousExtensionProperties) (hK : BundleCocyclesOrthogonal) (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮)
    {k : ℕ} (hk : 7 ≤ k) {O : Set (ℝ × B.configCocycle.smoothSections)} (hO : 𝒟.IsAdmissibleDomain O) (t : ℝ) (u : B.configCocycle.smoothSections) (h : (t, u) ∈ O) :
    (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ completionInteriorDomain 𝒮.configScale (k + 1) O := by
  obtain ⟨K, ε, hε, hK'⟩ := hO.exists_jetNormSq_ball_subset (t, u) h
  obtain ⟨M, hM0, hbound⟩ := exists_jet_le_mul_norm_sq hjet hE hK hP geo K
  have hM1 : 0 < M + 1 := by linarith
  have hδ0 : 0 < min 1 (ε / (M + 1)) := lt_min one_pos (div_pos hε hM1)
  refine ⟨min ε (min 1 (ε / (M + 1))), lt_min hε hδ0, fun z' hz' => hK' z' ?_ ?_⟩
  · rw [Prod.dist_eq] at hz'
    have := (le_max_left _ _).trans_lt hz'
    rw [Real.dist_eq] at this
    exact this.trans_le (min_le_left _ _)
  · intro a x hx
    rw [Prod.dist_eq] at hz'
    have hz2 := ((le_max_right _ _).trans_lt hz').trans_le (min_le_right _ _)
    rw [dist_eq_norm, ← map_sub] at hz2
    have hz3 := (norm_toCompletedLevel_eight_le (𝒮 := 𝒮) hE hk (z'.2 - u)).trans_lt hz2
    have hb := hbound (z'.2 - u) a x hx
    have hn0 : 0 ≤ ‖𝒮.configScale.toCompletedLevel (7 + 1) (z'.2 - u)‖ := norm_nonneg _
    have hn1 : ‖𝒮.configScale.toCompletedLevel (7 + 1) (z'.2 - u)‖ ≤ 1 := hz3.le.trans (min_le_left _ _)
    have hn2 : ‖𝒮.configScale.toCompletedLevel (7 + 1) (z'.2 - u)‖ < ε / (M + 1) := hz3.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hM1] at hn2
    have e : (z'.2 - u).1 a = z'.2.1 a - u.1 a := rfl
    rw [e] at hb
    exact hb.trans_lt (mul_sq_lt_of_mul_add_one_lt _ _ _ hM0 hn0 hn1 hn2)
end

end CompletedActionDomain
open CompletedActionDomain RealizationPerturbation

theorem completionInteriorDomain_spec [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact LevelCompletionGlobalAxioms] [Fact ContinuousExtensionProperties] [Fact ChartJetNormBound]
    [Fact BundleCocyclesOrthogonal] : CompletedDomainOpenInvariant := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 geo k hk J G _ 𝒢 val hR O hO
  have hE : ContinuousExtensionProperties := Fact.out
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 𝒮 geo
  have hG : 𝒢.SatisfiesGlobalAxioms := (Fact.out : LevelCompletionGlobalAxioms) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR
  have hinv := mem_of_gaugeAction_mem Fact.out Fact.out hP geo hO
  exact ⟨⟨isOpen_completionInteriorDomain _ _ _, fun t x g hx => action_mem_completionInteriorDomain 𝒮 hE hV hk hR hG O hinv t x g hx⟩,
    fun t u => ⟨mem_of_mem_completionInteriorDomain _ _ _, toCompletedLevel_mem_completionInteriorDomain Fact.out hE Fact.out hP geo hk hO t u⟩⟩

instance instFactHkActionDomain
    [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact LevelCompletionGlobalAxioms] [Fact ContinuousExtensionProperties] [Fact ChartJetNormBound]
    [Fact BundleCocyclesOrthogonal] : Fact CompletedDomainOpenInvariant := ⟨completionInteriorDomain_spec⟩
end MonopoleEquations
