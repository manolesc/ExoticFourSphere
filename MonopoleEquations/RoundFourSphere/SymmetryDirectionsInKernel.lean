import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrbitDirectionsKernel

section
variable {X Y L L' G Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem differentiable_fieldEquation (hP : 𝒢.SatisfiesGlobalAxioms) : Differentiable ℝ (𝒢.fieldEquation 0) := by
  have h := hP.contDiff_fieldEquation.differentiable (by simp)
  have h2 : Differentiable ℝ fun x : X => (((0 : ℝ), x) : ℝ × X) := by fun_prop
  exact h.comp h2

theorem map_infinitesimalAction_eq_zero_of_invariant (hP : 𝒢.SatisfiesGlobalAxioms) (n : X → Z) (n' : X →L[ℝ] Z) (x₀ : X) (hn : HasFDerivAt n n' x₀)
    (ξ : L) (hc : ∀ s : ℝ, n (𝒢.action 0 (𝒢.expMap (s • ξ)) x₀) = n x₀) : n' (𝒢.infinitesimalAction 0 x₀ ξ) = 0 := by
  set f : L → X := fun ξ => 𝒢.action 0 (𝒢.expMap ξ) x₀ with hf
  have f0 : f 0 = x₀ := by simp only [hf, hP.expMap_zero, hP.action_one]
  have hdiff : Differentiable ℝ f := by
    have h := hP.contDiff_action_expMap.differentiable (by simp)
    have h2 : Differentiable ℝ fun ξ : L => ((ξ, (0 : ℝ), x₀) : L × ℝ × X) := by fun_prop
    exact h.comp h2
  have hd : HasFDerivAt f (𝒢.infinitesimalAction 0 x₀) 0 := (hdiff 0).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => s • ξ) ξ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  have hd' : HasFDerivAt f (𝒢.infinitesimalAction 0 x₀) ((0 : ℝ) • ξ) := by rwa [zero_smul]
  have hγ := hd'.comp_hasDerivAt (0 : ℝ) hl
  have hn' : HasFDerivAt n n' (f ((0 : ℝ) • ξ)) := by rwa [zero_smul, f0]
  have hnγ := hn'.comp_hasDerivAt (0 : ℝ) hγ
  have hconst : (n ∘ f ∘ fun s : ℝ => s • ξ) = fun _ => n x₀ := by
    funext s; exact hc s
  rw [hconst] at hnγ
  exact (hnγ.unique (hasDerivAt_const _ _)).symm ▸ rfl

theorem map_infinitesimalAction_eq_zero_of_mem_closure {M : Type} [AddCommGroup M] [Module ℝ M] (hP : 𝒢.SatisfiesGlobalAxioms) (n : X → Z) (n' : X →L[ℝ] Z)
    (x₀ : X) (hn : HasFDerivAt n n' x₀) (φ : M →ₗ[ℝ] L) (Msub : Submodule ℝ M)
    (hc : ∀ m ∈ Msub, n (𝒢.action 0 (𝒢.expMap (φ m)) x₀) = n x₀) (ξ : L)
    (hξ : ξ ∈ closure {η | ∃ m, φ m = η ∧ m ∈ Msub}) : n' (𝒢.infinitesimalAction 0 x₀ ξ) = 0 := by
  have hcl : IsClosed {ξ : L | n' (𝒢.infinitesimalAction 0 x₀ ξ) = 0} :=
    isClosed_eq ((n'.comp (𝒢.infinitesimalAction 0 x₀)).continuous) continuous_const
  refine closure_minimal ?_ hcl hξ
  rintro _ ⟨m, rfl, hm⟩
  refine map_infinitesimalAction_eq_zero_of_invariant 𝒢 hP n n' x₀ hn (φ m) fun s => ?_
  rw [← map_smul]
  exact hc _ (Msub.smul_mem s hm)

theorem exists_fderiv_fieldEquation_eq_zero_of_curve (hP : 𝒢.SatisfiesGlobalAxioms) (n : X → Z) (n' : X →L[ℝ] Z) (x₀ : X) (hn : HasFDerivAt n n' x₀)
    (c : ℝ → X) (hc : ContDiff ℝ ∞ c) (h0 : c 0 = x₀) (y₀ : Y) (hF : ∀ t, 𝒢.fieldEquation 0 (c t) = y₀) (z : Z)
    (hz : HasDerivAt (fun t => n (c t)) z 0) : ∃ a, 𝒢.linearizedEquation 0 x₀ a = 0 ∧ n' a = z := by
  have hca : HasDerivAt c (deriv c 0) 0 := ((hc.differentiable (by simp)) 0).hasDerivAt
  refine ⟨deriv c 0, ?_, ?_⟩
  · have hF' : HasFDerivAt (𝒢.fieldEquation 0) (𝒢.linearizedEquation 0 x₀) (c 0) := by
      rw [h0]; exact ((differentiable_fieldEquation 𝒢 hP) x₀).hasFDerivAt
    have h := hF'.comp_hasDerivAt (0 : ℝ) hca
    have hconst : (𝒢.fieldEquation 0 ∘ c) = fun _ => y₀ := by funext t; exact hF t
    rw [hconst] at h
    exact (h.unique (hasDerivAt_const _ _))
  · have hn' : HasFDerivAt n n' (c 0) := by rwa [h0]
    exact (hn'.comp_hasDerivAt (0 : ℝ) hca).unique hz

end
end OrbitDirectionsKernel
open OrbitDirectionsKernel

def adjointSectionsVanishingAtInfinity {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {v : TwoChartConnection r s} {T : InversionChartPair X}
    (Γ : AntiSelfDualGaugeSystem v T) : Submodule ℝ Γ.bundleData.bundle.adjointCocycle.smoothSections where
  carrier := {ζ | ζ.1 T.infinityChartIndex 0 = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Submodule.coe_add, Pi.add_apply] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Submodule.coe_smul, Pi.smul_apply] at *
    rw [ha, smul_zero]

set_option maxHeartbeats 1000000 in
theorem exists_kernel_element_of_symmetry_direction [Fact FiniteIndexLinearConditions] [Fact ZeroSetCorrespondence] [Fact BasedGaugeActionCompatible] [Fact CompletionTopologyCompatible] : InvariantFunctionalDerivCondition := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ Z _ _ _ N n n' hn hnN hN hon
  have lin := (Fact.out : FiniteIndexLinearConditions) X T r s v hv Γ
  have zer := (Fact.out : ZeroSetCorrespondence) X T r s v hv Γ
  have iso := (Fact.out : BasedGaugeActionCompatible) X T r s v hv Γ
  have top := (Fact.out : CompletionTopologyCompatible) X T r s v hv Γ
  have hP : Γ.gaugeSystem.SatisfiesGlobalAxioms := lin.1
  have hι0 : Γ.toConfigCompletion 0 = 0 := map_zero _
  have t1 : Γ.gaugeSystem.fieldEquation 0 (Γ.toConfigCompletion 0) = 0 := by rw [hι0]; exact lin.2.1
  have hasd₀ : (Γ.connectionOfSection 0).IsSmoothAntiSelfDual := by rw [zer.1]; exact hv
  refine ⟨fun ξ hξ => ?_, fun z => ?_⟩
  · refine map_infinitesimalAction_eq_zero_of_mem_closure Γ.gaugeSystem hP n n' 0 hn (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2)) (adjointSectionsVanishingAtInfinity Γ) ?_ ξ (lin.2.2.2.2.2.2.2 ξ hξ)
    intro ζ hζ
    obtain ⟨u', hu'⟩ := iso.2.1 ζ 0
    have hev : Γ.evalAtInfinity (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = 0 := by
      rw [lin.2.2.2.2.2.2.1 ζ]; exact hζ
    have hI := iso.1 _ 0 u' hev hu'
    obtain ⟨h0, h1, hiso⟩ := hI
    have hmemF := iso.2.2 (Γ.gaugeSystem.expMap (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ)) (Γ.toConfigCompletion 0) t1
    rw [hu'] at hmemF
    have hasd₁ : (Γ.connectionOfSection u').IsSmoothAntiSelfDual := (zer.2.1 u').1 hmemF
    have e1 := (congrArg n hu').trans ((hnN u' hasd₁).trans ((hN _ _ h0 h1 hasd₀ hasd₁ hiso).trans
      (hnN 0 hasd₀).symm))
    rw [hι0] at e1
    exact e1
  · have htop : Submodule.span ℝ {z | ∃ w, v.IsSmoothCurve w ∧ HasDerivAt (fun t => N (w t)) z 0} ≤
        (LinearMap.ker (Γ.gaugeSystem.linearizedEquation 0 0).toLinearMap).map n'.toLinearMap := by
      rw [Submodule.span_le]
      rintro z' ⟨w, hw, hz'⟩
      have htw := top.2.2 w hw
      obtain ⟨u, hu, hu0, hcd⟩ := htw
      have hF : ∀ t, Γ.gaugeSystem.fieldEquation 0 (Γ.toConfigCompletion (u t)) = 0 := fun t =>
        (zer.2.1 (u t)).2 (by rw [hu t]; exact (hw.isSmoothAntiSelfDual_and_clutchingMap_eq t).1)
      have hz'' : HasDerivAt (fun t => n (Γ.toConfigCompletion (u t))) z' 0 := by
        have : (fun t => n (Γ.toConfigCompletion (u t))) = fun t => N (w t) := by
          funext t; rw [hnN (u t) (by rw [hu t]; exact (hw.isSmoothAntiSelfDual_and_clutchingMap_eq t).1), hu t]
        rw [this]; exact hz'
      have hc0 : Γ.toConfigCompletion (u 0) = 0 := (congrArg Γ.toConfigCompletion hu0).trans hι0
      have hcm := exists_fderiv_fieldEquation_eq_zero_of_curve Γ.gaugeSystem hP n n' 0 hn (fun t => Γ.toConfigCompletion (u t)) hcd hc0 0 hF z' hz''
      obtain ⟨a, ha, hna⟩ := hcm
      exact ⟨a, LinearMap.mem_ker.2 ha, hna⟩
    have hz : z ∈ Submodule.span ℝ {z | ∃ w, v.IsSmoothCurve w ∧ HasDerivAt (fun t => N (w t)) z 0} :=
      hon ▸ Submodule.mem_top
    have hz2 := htop hz
    obtain ⟨a, ha, hna⟩ := hz2
    exact ⟨a, LinearMap.mem_ker.1 ha, hna⟩

instance instFactInvariantFunctionalDerivCondition [Fact FiniteIndexLinearConditions] [Fact ZeroSetCorrespondence] [Fact BasedGaugeActionCompatible]
    [Fact CompletionTopologyCompatible] : Fact InvariantFunctionalDerivCondition := ⟨exists_kernel_element_of_symmetry_direction⟩

end MonopoleEquations
