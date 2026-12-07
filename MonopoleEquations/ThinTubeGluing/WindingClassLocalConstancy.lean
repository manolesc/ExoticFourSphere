import MonopoleEquations.ThinTubeGluing.QuaternionGroupActionSeedOrbit
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace WindingClassRadialStability

def rotatingModel (g : ℝ → GaugeAmbientAlgebra 2 2) (θ : ℝ) : MatterSpace := bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor)

theorem continuous_rotatingModel {g : ℝ → GaugeAmbientAlgebra 2 2} (hg : Continuous g) : Continuous (rotatingModel g) := by
  have hact : Continuous bifundamentalDoubletFirstRep.groupAction := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.contDiff_groupAction.continuous
  have h1 : Continuous fun θ => bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor := (hact.comp hg).clm_apply continuous_const
  have h2 : Continuous fun θ : ℝ => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) :=
    bifundamentalDoubletFirstRep.quaternionMul.continuous.comp (continuous_quaternionExpJ.comp (by fun_prop))
  exact h2.clm_apply h1

def clampToInterval (R R' t : ℝ) : ℝ := max R (min R' t)

theorem clampToInterval_mem_Icc {R R' : ℝ} (hRR : R ≤ R') (t : ℝ) : clampToInterval R R' t ∈ Icc R R' :=
  ⟨le_max_left _ _, max_le hRR (min_le_left _ _)⟩

theorem clampToInterval_eq_self_of_mem {R R' t : ℝ} (ht : t ∈ Icc R R') : clampToInterval R R' t = t := by
  unfold clampToInterval; rw [min_eq_right ht.2, max_eq_right ht.1]

theorem eventually_hasWindingClass_nhds {w R R' r δ : ℝ} {Φ : ℂ → MatterSpace} (hR : 0 < R) (hRR : R ≤ R')
    (hc : ContinuousOn Φ {u | R ≤ ‖u‖ ∧ ‖u‖ ≤ R'}) (hr : r ∈ Icc R R') (h : HasWindingClass w r δ Φ) :
    ∀ᶠ r' in 𝓝 r, r' ∈ Icc R R' → HasWindingClass w r' δ Φ := by
  obtain ⟨g, hgc, hgu, hcl, hw⟩ := h
  set F : ℝ × ℝ → ℝ := fun p => ‖Φ ((clampToInterval R R' p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) - rotatingModel g p.2‖
    with hFdef
  have hcl_cont : Continuous (clampToInterval R R') := by unfold clampToInterval; fun_prop
  have hF : Continuous F := by
    have hm : Continuous fun p : ℝ × ℝ => ((clampToInterval R R' p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) := by
      fun_prop
    have hΦ : Continuous fun p : ℝ × ℝ => Φ ((clampToInterval R R' p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) := by
      refine hc.comp_continuous hm fun p => ?_
      rw [Set.mem_setOf_eq, norm_ofReal_mul_exp_mul_I (hR.le.trans (clampToInterval_mem_Icc hRR _).1)]
      exact clampToInterval_mem_Icc hRR _
    exact (hΦ.sub ((continuous_rotatingModel hgc).comp continuous_snd)).norm
  have key : ∀ᶠ r' in 𝓝 r, ∀ θ ∈ Icc 0 (2 * Real.pi), F (r', θ) < δ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have : F (r, θ) < δ := by
      simp only [hFdef, clampToInterval_eq_self_of_mem hr, rotatingModel]; exact hcl θ hθ
    filter_upwards [hF.continuousAt.eventually (gt_mem_nhds this)] with z hz
    exact hz
  filter_upwards [key] with r' hr' hmem
  refine ⟨g, hgc, hgu, fun θ hθ => ?_, hw⟩
  have := hr' θ hθ
  simpa only [hFdef, clampToInterval_eq_self_of_mem hmem, rotatingModel] using this

theorem hasWindingClass_iff_of_unique_sign {δ R R' : ℝ} {Φ : ℂ → MatterSpace} (hR : 0 < R) (hRR : R ≤ R')
    (hc : ContinuousOn Φ {u | R ≤ ‖u‖ ∧ ‖u‖ ≤ R'})
    (hex : ∀ r ∈ Icc R R', HasWindingClass 1 r δ Φ ∨ HasWindingClass (-1) r δ Φ)
    (huq : ∀ r ∈ Icc R R', ¬ (HasWindingClass 1 r δ Φ ∧ HasWindingClass (-1) r δ Φ)) :
    ∀ w, IsSign w → (HasWindingClass w R δ Φ ↔ HasWindingClass w R' δ Φ) := by
  classical
  let f : ℝ → Bool := fun r => decide (HasWindingClass 1 r δ Φ)
  have hf : ContinuousOn f (Icc R R') := by
    intro r hr
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    by_cases h1 : HasWindingClass 1 r δ Φ
    · have := eventually_hasWindingClass_nhds hR hRR hc hr h1
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with r' h' hm
      simp [f, h1, h' hm]
    · have h2 : HasWindingClass (-1) r δ Φ := (hex r hr).resolve_left h1
      have := eventually_hasWindingClass_nhds hR hRR hc hr h2
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with r' h' hm
      have h3 : ¬ HasWindingClass 1 r' δ Φ := fun h => huq r' hm ⟨h, h' hm⟩
      simp [f, h1, h3]
  have hRR' : f R = f R' := isPreconnected_Icc.constant hf ⟨le_rfl, hRR⟩ ⟨hRR, le_rfl⟩
  have h1 : HasWindingClass 1 R δ Φ ↔ HasWindingClass 1 R' δ Φ := by simpa [f] using hRR'
  rintro w (rfl | rfl)
  · exact h1
  · have e : ∀ r ∈ Icc R R', (HasWindingClass (-1) r δ Φ ↔ ¬ HasWindingClass 1 r δ Φ) := fun r hr =>
      ⟨fun h h' => huq r hr ⟨h', h⟩, fun h => (hex r hr).resolve_left h⟩
    rw [e R ⟨le_rfl, hRR⟩, e R' ⟨hRR, le_rfl⟩, h1]

end WindingClassRadialStability
end MonopoleEquations
