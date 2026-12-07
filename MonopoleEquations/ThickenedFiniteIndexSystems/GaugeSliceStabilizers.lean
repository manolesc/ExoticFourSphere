import MonopoleEquations.ThickenedFiniteIndexSystems.GaugeSliceContinuity
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.GaugeSliceProperties

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem eventually_forall_actsTrivially_of_fixes (hP : 𝒢.SatisfiesGlobalAxioms) (hPr : 𝒢.IsProperAction) (z0 : ℝ × X)
    (hinv : (𝒢.gaugeFixing z0.1 z0.2 ∘L 𝒢.infinitesimalAction z0.1 z0.2).IsInvertible)
    (hfree : ∀ g, 𝒢.action z0.1 g z0.2 = z0.2 → 𝒢.ActsTrivially g) :
    ∀ᶠ z in 𝓝 z0, ∀ g, 𝒢.action z.1 g z.2 = z.2 → 𝒢.ActsTrivially g := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨z, hz, hbad⟩ := exists_seq_forall_of_frequently hne
  push Not at hbad
  choose g hg hng using hbad
  have hlim : Tendsto (fun n => 𝒢.action (z n).1 (g n) (z n).2) atTop (𝓝 z0.2) := by
    have e : (fun n => 𝒢.action (z n).1 (g n) (z n).2) = fun n => (z n).2 := funext hg
    rw [e]; exact (continuous_snd.tendsto _).comp hz
  obtain ⟨φ, g0, ξ, hφ, hξ, hgφ⟩ := hPr z g z0 z0.2 hz hlim
  set w := z ∘ φ with hw_def
  have hw : Tendsto w atTop (𝓝 z0) := hz.comp hφ.tendsto_atTop
  have hA : Continuous (fun q : L × (ℝ × X) => 𝒢.action q.2.1 (𝒢.expMap q.1) q.2.2) := (contDiff_action_expMap hP).continuous
  have h1 : Tendsto (fun n => 𝒢.action (w n).1 (𝒢.expMap (ξ n)) (w n).2) atTop (𝓝 z0.2) := by
    have := (hA.tendsto ((0 : L), z0)).comp (hξ.prodMk_nhds hw)
    simpa [Function.comp_def, hP.expMap_zero, hP.action_one] using this
  have h2 : ∀ n, 𝒢.action (w n).1 g0 (𝒢.action (w n).1 (𝒢.expMap (ξ n)) (w n).2) = (w n).2 := fun n => by
    rw [← hP.action_mul, ← hgφ n]; exact hg (φ n)
  have hcont : Continuous (fun q : ℝ × X => 𝒢.action q.1 g0 q.2) := by
    have e : (fun q : ℝ × X => 𝒢.action q.1 g0 q.2) = fun q => 𝒢.action q.1 g0 0 + 𝒢.configurationAction g0 q.2 := by
      funext q
      have := hP.action_sub q.1 g0 q.2 0
      rw [sub_zero] at this
      rw [← this]; abel
    rw [e]
    exact ((hP.contDiff_action_zero g0).continuous.comp continuous_fst).add ((𝒢.configurationAction g0).continuous.comp continuous_snd)
  have hT0 : 𝒢.action z0.1 g0 z0.2 = z0.2 := by
    have l1 : Tendsto (fun n => 𝒢.action (w n).1 g0 (𝒢.action (w n).1 (𝒢.expMap (ξ n)) (w n).2)) atTop
        (𝓝 (𝒢.action z0.1 g0 z0.2)) :=
      (hcont.tendsto (z0.1, z0.2)).comp (((continuous_fst.tendsto _).comp hw).prodMk_nhds h1)
    have l2 : Tendsto (fun n => 𝒢.action (w n).1 g0 (𝒢.action (w n).1 (𝒢.expMap (ξ n)) (w n).2)) atTop
        (𝓝 z0.2) := by
      simp_rw [h2]; exact (continuous_snd.tendsto _).comp hw
    exact tendsto_nhds_unique l1 l2
  have hg0 := hfree g0 hT0
  have h3 : ∀ n, 𝒢.action (w n).1 (𝒢.expMap (ξ n)) (w n).2 = (w n).2 := fun n =>
    (hg0.1 _ _).symm.trans (h2 n)
  have hli := eventually_eq_zero_of_map_eq_of_isInvertible (fun p : L × (ℝ × X) => 𝒢.action p.2.1 (𝒢.expMap p.1) p.2.2) (contDiff_action_expMap hP)
    (fun z => by simp [hP.expMap_zero, hP.action_one]) (𝒢.gaugeFixing z0.1 z0.2) z0 hinv
  have hev := (hξ.prodMk_nhds hw).eventually hli
  obtain ⟨n, hn⟩ := hev.exists
  have hξn : ξ n = 0 := hn (h3 n)
  apply hng (φ n)
  rw [hgφ n, hξn, hP.expMap_zero, mul_one]; exact hg0

omit [CompleteSpace X] [CompleteSpace L] in
theorem isInvertible_gaugeFixing_comp_infinitesimalAction_action (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) (g : G)
    (h : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible) :
    (𝒢.gaugeFixing t (𝒢.action t g x) ∘L 𝒢.infinitesimalAction t (𝒢.action t g x)).IsInvertible := by
  obtain ⟨a, ha⟩ := hP.infinitesimalAction_equivariant g
  have e : 𝒢.gaugeFixing t (𝒢.action t g x) ∘L 𝒢.infinitesimalAction t (𝒢.action t g x) =
      (𝒢.gaugeFixingAction g : L' →L[ℝ] L') ∘L (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) ∘L (a.symm : L →L[ℝ] L) := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    calc 𝒢.gaugeFixing t (𝒢.action t g x) (𝒢.infinitesimalAction t (𝒢.action t g x) ξ)
        = 𝒢.gaugeFixing t (𝒢.action t g x) (𝒢.infinitesimalAction t (𝒢.action t g x) (a (a.symm ξ))) := by
          rw [ContinuousLinearEquiv.apply_symm_apply]
      _ = 𝒢.gaugeFixing t (𝒢.action t g x) (𝒢.configurationAction g (𝒢.infinitesimalAction t x (a.symm ξ))) := by rw [ha]
      _ = 𝒢.gaugeFixingAction g (𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x (a.symm ξ))) := hP.gaugeFixing_equivariant _ _ _ _
  rw [e]
  exact ContinuousLinearMap.IsInvertible.comp ⟨𝒢.gaugeFixingAction g, rfl⟩ (h.comp ⟨a.symm, rfl⟩)

omit [CompleteSpace X] [CompleteSpace L] in
theorem forall_actsTrivially_of_fixes_action (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) (g : G)
    (h : ∀ k, 𝒢.action t k x = x → 𝒢.ActsTrivially k) :
    ∀ k, 𝒢.action t k (𝒢.action t g x) = 𝒢.action t g x → 𝒢.ActsTrivially k := by
  intro k hk
  have h1 : 𝒢.action t (g⁻¹ * k * g) x = x := by
    rw [hP.action_mul, hP.action_mul, hk, ← hP.action_mul, inv_mul_cancel, hP.action_one]
  have T := h _ h1
  have ek : k = g * (g⁻¹ * k * g) * g⁻¹ := by group
  refine ⟨fun t' y => ?_, ?_, ?_⟩
  · rw [ek, hP.action_mul, hP.action_mul, T.1, ← hP.action_mul, mul_inv_cancel, hP.action_one]
  · rw [ek, map_mul, map_mul, T.2.1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [ek, map_mul, map_mul, T.2.2, mul_one, ← map_mul, mul_inv_cancel, map_one]

end MonopoleEquations.GaugeSliceProperties
