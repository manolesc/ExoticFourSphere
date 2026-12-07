import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.GaugeSliceProperties

section
variable {X L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L']

theorem eventually_eq_zero_of_map_eq_of_isInvertible (A : L × (ℝ × X) → X) (hA : ContDiff ℝ 1 A) (h0 : ∀ z, A (0, z) = z.2)
    (δ0 : X →L[ℝ] L') (z0 : ℝ × X)
    (hinv : (δ0 ∘L fderiv ℝ (fun ξ => A (ξ, z0)) 0).IsInvertible) :
    ∀ᶠ p in 𝓝 ((0 : L), z0), A p = p.2.2 → p.1 = 0 := by
  obtain ⟨Me, hMe⟩ := hinv
  let f : L × (ℝ × X) → L' := fun p => δ0 (A p - p.2.2)
  have hfC : ContDiff ℝ 1 f := δ0.contDiff.comp (hA.sub (contDiff_snd.comp contDiff_snd))
  let Φ : L × (ℝ × X) → L' × (ℝ × X) := fun p => (f p, p.2)
  have hΦC : ContDiff ℝ 1 Φ := hfC.prodMk contDiff_snd
  let Φe : (L × (ℝ × X)) ≃L[ℝ] (L' × (ℝ × X)) := Me.prodCongr (ContinuousLinearEquiv.refl ℝ _)
  set p0 : L × (ℝ × X) := ((0 : L), z0) with hp0
  have hfd : HasFDerivAt f (fderiv ℝ f p0) p0 :=
    (hfC.differentiable one_ne_zero p0).hasFDerivAt
  have hAz : DifferentiableAt ℝ (fun ξ => A (ξ, z0)) 0 :=
    ((hA.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) 0
  have hfd' : HasFDerivAt f (fderiv ℝ f p0) ((0 : L), z0) := hfd
  have hl1 : HasFDerivAt (fun ξ : L => f (ξ, z0)) (fderiv ℝ f p0 ∘L ContinuousLinearMap.inl ℝ L (ℝ × X)) 0 :=
    HasFDerivAt.comp (g := f) (f := fun e : L => (e, z0)) (0 : L) hfd'
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : L) z0)
  have hl2 : HasFDerivAt (fun ξ : L => f (ξ, z0)) (δ0 ∘L fderiv ℝ (fun ξ => A (ξ, z0)) 0) 0 := by
    have := δ0.hasFDerivAt.comp (0 : L) (hAz.hasFDerivAt.sub_const z0.2)
    exact this
  have hl := hl1.unique hl2
  have hr1 : HasFDerivAt (fun z : ℝ × X => f ((0 : L), z)) (fderiv ℝ f p0 ∘L ContinuousLinearMap.inr ℝ L (ℝ × X)) z0 :=
    HasFDerivAt.comp (g := f) (f := fun z : ℝ × X => ((0 : L), z)) z0 hfd'
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : L) z0)
  have hr2 : HasFDerivAt (fun z : ℝ × X => f ((0 : L), z)) (0 : ℝ × X →L[ℝ] L') z0 := by
    have e : (fun z : ℝ × X => f ((0 : L), z)) = fun _ => (0 : L') := by
      funext z; simp [f, h0]
    rw [e]; exact hasFDerivAt_const _ _
  have hr := hr1.unique hr2
  have key : ∀ (ξ : L) (w : ℝ × X), fderiv ℝ f p0 (ξ, w) = Me ξ := by
    intro ξ w
    have e1 : ((ξ, w) : L × (ℝ × X)) = (ξ, 0) + (0, w) := by simp
    have ea := congrArg (fun T : L →L[ℝ] L' => T ξ) hl
    have eb := congrArg (fun T : ℝ × X →L[ℝ] L' => T w) hr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.zero_apply] at ea eb
    rw [e1, map_add, ea, eb, add_zero]
    exact (congrArg (fun T : L →L[ℝ] L' => T ξ) hMe).symm
  have hder : HasFDerivAt Φ (Φe : _ →L[ℝ] _) p0 := by
    have := hfd.prodMk (hasFDerivAt_snd (p := p0))
    have heq : (fderiv ℝ f p0).prod (ContinuousLinearMap.snd ℝ L (ℝ × X)) = (Φe : _ →L[ℝ] _) := by
      refine ContinuousLinearMap.ext fun p => ?_
      obtain ⟨ξ, w⟩ := p
      simp [Φe, ContinuousLinearEquiv.prodCongr_apply, key]
    rw [← heq]; exact this
  let P := hΦC.contDiffAt.toOpenPartialHomeomorph Φ hder one_ne_zero
  have hsrc : p0 ∈ P.source := hΦC.contDiffAt.mem_toOpenPartialHomeomorph_source hder one_ne_zero
  have hU : P.source ∈ 𝓝 p0 := P.open_source.mem_nhds hsrc
  have hc : Continuous (fun p : L × (ℝ × X) => ((0 : L), p.2)) := continuous_const.prodMk continuous_snd
  have hU2 : (fun p : L × (ℝ × X) => ((0 : L), p.2)) ⁻¹' P.source ∈ 𝓝 p0 :=
    hc.continuousAt.preimage_mem_nhds hU
  filter_upwards [hU, hU2] with p hp hp2 hAp
  have hΦp : P p = P ((0 : L), p.2) := by
    show Φ p = Φ ((0 : L), p.2)
    simp only [Φ, f, hAp, sub_self, map_zero, h0]
  exact congrArg Prod.fst (P.injOn hp hp2 hΦp)

end

theorem isOpen_setOf_isInvertible {E F S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace S] (T : S → E →L[ℝ] F)
    (hT : Continuous T) : IsOpen {s | (T s).IsInvertible} :=
  ContinuousLinearEquiv.isOpen.preimage hT

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem contDiff_action_expMap (hP : 𝒢.SatisfiesGlobalAxioms) : ContDiff ℝ 1 (fun p : L × (ℝ × X) => 𝒢.action p.2.1 (𝒢.expMap p.1) p.2.2) :=
  hP.contDiff_action_expMap.of_le (by exact_mod_cast le_top)

theorem continuous_infinitesimalAction (hP : 𝒢.SatisfiesGlobalAxioms) : Continuous (fun z : ℝ × X => 𝒢.infinitesimalAction z.1 z.2) := by
  have h : ContDiff ℝ 1 (Function.uncurry fun (z : ℝ × X) (ξ : L) => 𝒢.action z.1 (𝒢.expMap ξ) z.2) :=
    (contDiff_action_expMap hP).comp (contDiff_snd.prodMk contDiff_fst)
  have := ContDiff.fderiv (n := 0) (g := fun _ => (0 : L)) h contDiff_const (by norm_num)
  exact this.continuous

theorem continuous_gaugeFixing_comp_infinitesimalAction (hP : 𝒢.SatisfiesGlobalAxioms) : Continuous (fun z : ℝ × X => 𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2) :=
  hP.contDiff_gaugeFixing.continuous.clm_comp (continuous_infinitesimalAction hP)

end
end MonopoleEquations.GaugeSliceProperties
