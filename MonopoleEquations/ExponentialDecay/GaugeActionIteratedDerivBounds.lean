import MonopoleEquations.ExponentialDecay.GaugeTransformedComponentDerivBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology Nat
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformedComponentBounds
open PlanarFieldEquations
set_option synthInstance.maxHeartbeats 400000

theorem coordComponents_gaugeAction_eq_gaugeTransformedComponents (hGF : GaugeActionCoordFormulas) {k : MatterSpace → GaugeAmbientAlgebra 2 2} {r : ℝ} (hk : ContDiffOn ℝ ∞ k (ball basePointSpinor r))
    (hku : ∀ v ∈ ball basePointSpinor r, k v ∈ unitary (GaugeAmbientAlgebra 2 2)) {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace}
    (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) (hU : ∀ x ∈ U, spinorField c x ∈ ball basePointSpinor r) {x : ℂ}
    (hx : x ∈ U) :
    PlanarFieldEquations.coordComponents m (planarGaugeAction m (fun y => k (spinorField c y)) c) x = gaugeTransformedComponents k (PlanarFieldEquations.coordComponents m c x, fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) := by
  have hcm := contDiffOn_coordComponents hm hc
  have hph : ContDiffOn ℝ ∞ (spinorField c) U := hcm.snd.snd.snd.snd
  have hg : IsSmoothUnitaryGauge U (fun y => k (spinorField c y)) := ⟨hk.comp hph hU, fun y hy => hku _ (hU y hy)⟩
  obtain ⟨-, -, -, hz⟩ := hGF m U hm _ hg c hc
  obtain ⟨hAt, hAh, h1, h3, hph', -⟩ := hz x hx
  have hD : HasFDerivAt (PlanarFieldEquations.coordComponents m c) (fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) x :=
    ((hcm.contDiffAt (hm.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hK : HasFDerivAt k (fderiv ℝ k (spinorField c x)) (spinorField c x) :=
    ((hk.contDiffAt (isOpen_ball.mem_nhds (hU x hx))).differentiableAt (by simp)).hasFDerivAt
  have hG := hK.comp x hD.snd.snd.snd.snd
  have e : ∀ w, fderiv ℝ (fun y => k (spinorField c y)) x w =
      fderiv ℝ k (spinorField c x) (fderiv ℝ (PlanarFieldEquations.coordComponents m c) x w).2.2.2.2 := by
    intro w
    rw [show (fun y => k (spinorField c y)) = k ∘ spinorField c from rfl, hG.fderiv]
    rfl
  show (potentialRe m _ x, potentialIm m _ x, firstFiberPotential _ x, secondFiberPotential _ x, spinorField _ x) = _
  rw [hAt, hAh, h1, h3, hph', adjointAction_apply, adjointAction_apply, adjointAction_apply, adjointAction_apply]
  simp only [derivAlongReal, derivAlongImag, e]
  rfl

theorem exists_iteratedFDerivBoundedOn_gaugeAction (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hGF : GaugeActionCoordFormulas) {k : MatterSpace → GaugeAmbientAlgebra 2 2} {r r' : ℝ}
    (hk : ContDiffOn ℝ ∞ k (ball basePointSpinor r)) (hku : ∀ v ∈ ball basePointSpinor r, k v ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hr : r' < r) (j : ℕ) (K : ℝ) : ∃ C, ∀ (m : WarpedMetric) (U : Set ℂ) (c : ℂ → FieldSpace) (z : ℂ), m.IsSmoothPositiveOn U →
      z ∈ U → ContDiffOn ℝ ∞ c U → spinorField c z ∈ closedBall basePointSpinor r' → IteratedFDerivBoundedOn (j + 1) K (PlanarFieldEquations.coordComponents m c) {z} →
      IteratedFDerivBoundedOn j C (PlanarFieldEquations.coordComponents m (planarGaugeAction m (fun x => k (spinorField c x)) c)) {z} := by
  choose Cf hCf using fun i => exists_bound_iteratedFDeriv_gaugeTransformedComponents hV hk hr i K
  set CG := ∑ i ∈ Finset.range (j + 1), |Cf i| with hCGdef
  set D := max 1 K with hDdef
  refine ⟨j ! * CG * D ^ j, fun m U c z hm hz hc hz' hK => ?_⟩
  have hcm := contDiffOn_coordComponents hm hc
  have hph : ContDiffOn ℝ ∞ (spinorField c) U := hcm.snd.snd.snd.snd
  have hU'o : IsOpen (U ∩ spinorField c ⁻¹' ball basePointSpinor r) :=
    hph.continuousOn.isOpen_inter_preimage hm.isOpen isOpen_ball
  have hzU' : z ∈ U ∩ spinorField c ⁻¹' ball basePointSpinor r := ⟨hz, closedBall_subset_ball hr hz'⟩
  have hm' := isSmoothPositiveOn_mono hm hU'o Set.inter_subset_left
  have hc' := hc.mono (Set.inter_subset_left : U ∩ spinorField c ⁻¹' ball basePointSpinor r ⊆ U)
  have hdc : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) U :=
    hcm.fderiv_of_isOpen hm.isOpen (m := ∞) (by simp)
  have hF : ContDiffOn ℝ ∞ (fun x => ((PlanarFieldEquations.coordComponents m c x, fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) : CoordinateJet))
      (U ∩ spinorField c ⁻¹' ball basePointSpinor r) := (hcm.prodMk hdc).mono Set.inter_subset_left
  have heq : PlanarFieldEquations.coordComponents m (planarGaugeAction m (fun x => k (spinorField c x)) c) =ᶠ[𝓝 z]
      gaugeTransformedComponents k ∘ fun x => ((PlanarFieldEquations.coordComponents m c x, fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) : CoordinateJet) :=
    Filter.eventuallyEq_of_mem (hU'o.mem_nhds hzU') fun x hx =>
      coordComponents_gaugeAction_eq_gaugeTransformedComponents hGF hk hku hm' hc' (fun y hy => hy.2) hx
  have hO : IsOpen {y : CoordinateJet | matterComponent y ∈ ball basePointSpinor r} := isOpen_ball.preimage contDiff_matterComponent.continuous
  have hcz : ContDiffAt ℝ ∞ (PlanarFieldEquations.coordComponents m c) z := hcm.contDiffAt (hm.isOpen.mem_nhds hz)
  have hdz : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) z := hdc.contDiffAt (hm.isOpen.mem_nhds hz)
  have hKn : ∀ i ≤ j + 1, ‖iteratedFDeriv ℝ i (PlanarFieldEquations.coordComponents m c) z‖ ≤ K := fun i hi => hK i hi z rfl
  have hFz : ‖((PlanarFieldEquations.coordComponents m c z, fderiv ℝ (PlanarFieldEquations.coordComponents m c) z) : CoordinateJet)‖ ≤ K := by
    rw [norm_prod_le_iff]
    refine ⟨?_, ?_⟩
    · simpa [norm_iteratedFDeriv_zero] using hKn 0 (by omega)
    · have := hKn 1 (by omega)
      rwa [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] at this
  have hD1 : 1 ≤ D := le_max_left _ _
  have hFD : ∀ l, 1 ≤ l → l ≤ j →
      ‖iteratedFDeriv ℝ l (fun x => ((PlanarFieldEquations.coordComponents m c x, fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) : CoordinateJet)) z‖ ≤ D ^ l := by
    intro l h1 hl
    rw [iteratedFDeriv_prodMk hcz hdz (natCast_le_coe_top l), ContinuousMultilinearMap.opNorm_prod]
    have hKD : K ≤ D ^ l := (le_max_right 1 K).trans (le_self_pow₀ hD1 (by omega))
    refine max_le ?_ ?_
    · exact (hKn l (by omega)).trans hKD
    rw [norm_iteratedFDeriv_fderiv]
    exact (hKn (l + 1) (by omega)).trans hKD
  have hCG : 0 ≤ CG := Finset.sum_nonneg fun i _ => abs_nonneg _
  intro i hi x hx
  rw [Set.mem_singleton_iff.1 hx, (heq.iteratedFDeriv ℝ i).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen i hU'o hzU']
  have hmaps : Set.MapsTo (fun x => ((PlanarFieldEquations.coordComponents m c x, fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) : CoordinateJet))
      (U ∩ spinorField c ⁻¹' ball basePointSpinor r) {y : CoordinateJet | matterComponent y ∈ ball basePointSpinor r} := fun x hx => hx.2
  refine (norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := gaugeTransformedComponents k)
    (f := fun x => ((PlanarFieldEquations.coordComponents m c x, fderiv ℝ (PlanarFieldEquations.coordComponents m c) x) : CoordinateJet)) (n := i)
    (s := U ∩ spinorField c ⁻¹' ball basePointSpinor r) (t := {y : CoordinateJet | matterComponent y ∈ ball basePointSpinor r}) (x := z) (N := ∞)
    (contDiffOn_gaugeTransformedComponents hV hk) hF (natCast_le_coe_top i) hO.uniqueDiffOn
    hU'o.uniqueDiffOn hmaps hzU' (C := CG) (D := D) ?_ ?_).trans ?_
  · intro l hl
    have hmem : ((PlanarFieldEquations.coordComponents m c z, fderiv ℝ (PlanarFieldEquations.coordComponents m c) z) : CoordinateJet) ∈ {y : CoordinateJet | matterComponent y ∈ ball basePointSpinor r} :=
      closedBall_subset_ball hr hz'
    rw [iteratedFDerivWithin_of_isOpen l hO hmem]
    exact (hCf l _ hFz hz').trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Cf i|) (fun i _ => abs_nonneg (Cf i))
        (Finset.mem_range.2 (by omega))))
  · intro l h1 hl
    rw [iteratedFDerivWithin_of_isOpen l hU'o hzU']
    exact hFD l h1 (hl.trans hi)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hCG)
      (pow_le_pow_right₀ hD1 hi) (by positivity) (by positivity)

end GaugeTransformedComponentBounds
end MonopoleEquations
