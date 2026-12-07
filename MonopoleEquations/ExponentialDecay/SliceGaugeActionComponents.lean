import MonopoleEquations.ExponentialDecay.GaugeActionIteratedDerivBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformedComponentBounds
open PlanarFieldEquations
set_option synthInstance.maxHeartbeats 400000

theorem coordComponents_eventuallyEq_gaugeAction_of_inSlice (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hGF : GaugeActionCoordFormulas) (hKer : BifundamentalDoubletFirstRepKernel) {δ₀ C₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hC₀ : 1 ≤ C₀)
    (hB : ∀ v, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), InSlice (C₀ * δ₀) v → InSlice (C₀ * δ₀) (bifundamentalDoubletFirstRep.groupAction g v) →
      bifundamentalDoubletFirstRep.groupAction g = 1)
    {k : MatterSpace → GaugeAmbientAlgebra 2 2} (hk : ContDiffOn ℝ ∞ k (ball basePointSpinor (2 * δ₀)))
    (hkv : ∀ v ∈ ball basePointSpinor (2 * δ₀), k v ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ InSlice (C₀ * ‖v - basePointSpinor‖) (bifundamentalDoubletFirstRep.groupAction (k v) v))
    {m : WarpedMetric} {U : Set ℂ} {c c2 : ℂ → FieldSpace} {p : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ}
    (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) (hc : ContDiffOn ℝ ∞ c U) (hc2 : ContDiffOn ℝ ∞ c2 U) (hp : IsSmoothUnitaryGauge U p)
    (hsl : ∀ x ∈ U, InSlice (δ₀ / 2) (spinorField c x)) (he : ∀ x ∈ U, c2 x = planarGaugeAction m p c x)
    (hzz : spinorField c2 z = spinorField c z) :
    PlanarFieldEquations.coordComponents m c =ᶠ[𝓝 z] PlanarFieldEquations.coordComponents m (planarGaugeAction m (fun x => k (spinorField c2 x)) c2) := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → GaugeAmbientAlgebra 2 2, g = fun x => k (spinorField c2 x) := ⟨_, rfl⟩
  rw [← hg]
  have hphc2 : ∀ x ∈ U, spinorField c2 x = bifundamentalDoubletFirstRep.groupAction (p x) (spinorField c x) := by
    intro x hx
    obtain ⟨-, -, -, hzp⟩ := hGF m U hm p hp c hc
    rw [show spinorField c2 x = spinorField (planarGaugeAction m p c) x by simp only [spinorField, he x hx], (hzp x hx).2.2.2.2.1]
  have hph2 : ContDiffOn ℝ ∞ (spinorField c2) U := (contDiffOn_coordComponents hm hc2).snd.snd.snd.snd
  set W := U ∩ spinorField c2 ⁻¹' ball basePointSpinor δ₀ with hWdef
  have hWo : IsOpen W := hph2.continuousOn.isOpen_inter_preimage hm.isOpen isOpen_ball
  have hzW : z ∈ W := by
    refine ⟨hz, ?_⟩
    rw [Set.mem_preimage, mem_ball, dist_eq_norm, hzz]
    linarith [(hsl z hz).1]
  have hWb : ∀ x ∈ W, spinorField c2 x ∈ ball basePointSpinor (2 * δ₀) := fun x hx => ball_subset_ball (by linarith) hx.2
  have hgW : IsSmoothUnitaryGauge W g := by
    rw [hg]
    exact ⟨hk.comp (hph2.mono Set.inter_subset_left) hWb, fun x hx => (hkv _ (hWb x hx)).1⟩
  have hψW : IsSmoothUnitaryGauge W (g * p) :=
    ⟨hgW.contDiffOn.mul (hp.contDiffOn.mono Set.inter_subset_left),
      fun x hx => (unitary (GaugeAmbientAlgebra 2 2)).mul_mem (hgW.mem_unitary x hx) (hp.mem_unitary x hx.1)⟩
  have hker : ∀ x ∈ W, (g * p) x ∈ signCentralElements := by
    intro x hx
    have hψu := hψW.mem_unitary x hx
    have hv := (hkv _ (hWb x hx)).2
    have hact : bifundamentalDoubletFirstRep.groupAction ((g * p) x) (spinorField c x) = bifundamentalDoubletFirstRep.groupAction (g x) (spinorField c2 x) := by
      rw [hphc2 x hx.1, Pi.mul_apply, hV.groupAction_mul]
      rfl
    have h1 : InSlice (C₀ * δ₀) (spinorField c x) := inSlice_mono (by nlinarith) (hsl x hx.1)
    have h2 : InSlice (C₀ * δ₀) (bifundamentalDoubletFirstRep.groupAction ((g * p) x) (spinorField c x)) := by
      rw [hact, hg]
      refine inSlice_mono ?_ hv
      have : ‖spinorField c2 x - basePointSpinor‖ < δ₀ := by simpa [dist_eq_norm] using hx.2
      nlinarith [norm_nonneg (spinorField c2 x - basePointSpinor)]
    exact (hKer _ hψu).1 (hB _ _ hψu h1 h2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo z hzW
  have hconst : ∀ x ∈ ball z ε, (g * p) x = (g * p) z :=
    fun x hx => (convex_ball z ε).isPreconnected.constant_of_mapsTo signCentralElements_finite.isDiscrete
      (hψW.contDiffOn.continuousOn.mono hball) (fun y hy => hker y (hball hy)) hx (mem_ball_self hε)
  have hγK := hker z hzW
  have hγu := hψW.mem_unitary z hzW
  have hact1 := (hKer _ hγu).2 hγK
  have hBU : ball z ε ⊆ U := fun x hx => (hball hx).1
  have hmB := isSmoothPositiveOn_mono hm isOpen_ball hBU
  refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun x hx => ?_
  have e2 : planarGaugeAction m g c2 x = planarGaugeAction m (g * p) c x := by
    obtain ⟨-, hcomp, -⟩ := hGF m (ball z ε) hmB g (isSmoothUnitaryGauge_mono hgW hball) c (hc.mono hBU)
    rw [gaugeAction_congr m g (he x (hBU hx)), hcomp p (isSmoothUnitaryGauge_mono hp hBU) x hx]
  rw [coordComponents_congr m e2]
  obtain ⟨-, -, -, hzB⟩ := hGF m (ball z ε) hmB (g * p) (isSmoothUnitaryGauge_mono hψW hball) c (hc.mono hBU)
  obtain ⟨hAt, hAh, h1, h3, hph, -⟩ := hzB x hx
  have hψev : (g * p) =ᶠ[𝓝 x] fun _ => (g * p) z :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) hconst
  have hd : fderiv ℝ (g * p) x = 0 := by
    rw [hψev.fderiv_eq]
    exact fderiv_const_apply _
  simp only [PlanarFieldEquations.coordComponents, hAt, hAh, h1, h3, hph, derivAlongReal, derivAlongImag, hd, hconst x hx, adjointAction_eq_self_of_mem_signCentralElements hγK hγu, hact1,
    ContinuousLinearMap.zero_apply, zero_mul, map_zero, sub_zero, ContinuousLinearMap.one_apply]

end GaugeTransformedComponentBounds
end MonopoleEquations
