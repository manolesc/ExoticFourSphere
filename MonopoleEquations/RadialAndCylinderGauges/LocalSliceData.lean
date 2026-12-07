import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations
namespace SliceGaugeCoveringLift
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem groupAction_mul (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl

theorem groupAction_one (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl

theorem groupAction_star_groupAction_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := by
  rw [← groupAction_mul, Unitary.star_mul_self_of_mem hg, groupAction_one]

def unitaryActionKernel : Set (GaugeAmbientAlgebra 2 2) := {γ | γ ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction γ = 1}

theorem unitaryActionKernel_finite : unitaryActionKernel.Finite := by
  have hK : BifundamentalDoubletFirstRepKernel := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel
  refine ((Set.toFinite ({1, -1} ×ˢ {1, -1} : Set (ℝ × ℝ))).image
    (fun p : ℝ × ℝ => centralElement ![p.1, p.2] ![(p.1 : ℂ), (p.1 : ℂ)])).subset ?_
  rintro γ ⟨hu, ha⟩
  obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := (hK γ hu).1 ha
  refine ⟨(e₁, e₂), ⟨?_, ?_⟩, rfl⟩
  · rcases h₁ with h | h <;> simp [h]
  · rcases h₂ with h | h <;> simp [h]

theorem inSlice_mono {a b : ℝ} {v : MatterSpace} (h : InSlice a v) (hab : a ≤ b) : InSlice b v := ⟨h.1.trans hab, h.2⟩

structure LocalSliceData where
  radius : ℝ
  sliceConstant : ℝ
  gaugeToSlice : MatterSpace → GaugeAmbientAlgebra 2 2
  radius_pos : 0 < radius
  one_le_sliceConstant : 1 ≤ sliceConstant
  exists_unitary_inSlice_of_near : ∀ δ ≤ radius, ∀ v, NearBasePointOrbit δ v → ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), InSlice (sliceConstant * δ) (bifundamentalDoubletFirstRep.groupAction g v)
  groupAction_eq_one_of_inSlice : ∀ v, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), InSlice (sliceConstant * radius) v → InSlice (sliceConstant * radius) (bifundamentalDoubletFirstRep.groupAction g v) → bifundamentalDoubletFirstRep.groupAction g = 1
  contDiffOn_gaugeToSlice : ContDiffOn ℝ ∞ gaugeToSlice (ball basePointSpinor (2 * radius))
  gaugeToSlice_mem_unitary_inSlice : ∀ v ∈ ball basePointSpinor (2 * radius), gaugeToSlice v ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ InSlice (sliceConstant * ‖v - basePointSpinor‖) (bifundamentalDoubletFirstRep.groupAction (gaugeToSlice v) v)

theorem nonempty_localSliceData [Fact ExistsPointwiseUnitaryGauge] : Nonempty LocalSliceData := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, h1, h2, κ, hκs, -, hκ⟩ := (Fact.out : ExistsPointwiseUnitaryGauge)
  exact ⟨⟨δ₁, C₁, κ, hδ₁, hC₁, h1, h2, hκs, hκ⟩⟩

def sliceGaugePairs (D : LocalSliceData) (Φ : ℂ → MatterSpace) (U : Set ℂ) : Set (ℂ × GaugeAmbientAlgebra 2 2) :=
  {p | p.1 ∈ U ∧ p.2 ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ InSlice (D.sliceConstant * D.radius) (bifundamentalDoubletFirstRep.groupAction p.2 (Φ p.1))}

theorem mul_mem_sliceGaugePairs_of_mem_unitaryActionKernel {D : LocalSliceData} {Φ : ℂ → MatterSpace} {U : Set ℂ} {w : ℂ} {g γ : GaugeAmbientAlgebra 2 2}
    (hp : (w, g) ∈ sliceGaugePairs D Φ U) (hγ : γ ∈ unitaryActionKernel) : (w, γ * g) ∈ sliceGaugePairs D Φ U := by
  refine ⟨hp.1, Submonoid.mul_mem _ hγ.1 hp.2.1, ?_⟩
  have : bifundamentalDoubletFirstRep.groupAction (γ * g) (Φ w) = bifundamentalDoubletFirstRep.groupAction g (Φ w) := by rw [groupAction_mul, hγ.2]; rfl
  rw [this]; exact hp.2.2

theorem mul_star_mem_unitaryActionKernel {D : LocalSliceData} {Φ : ℂ → MatterSpace} {U : Set ℂ} {w : ℂ} {g h : GaugeAmbientAlgebra 2 2}
    (hp : (w, g) ∈ sliceGaugePairs D Φ U) (hq : (w, h) ∈ sliceGaugePairs D Φ U) : h * star g ∈ unitaryActionKernel := by
  refine ⟨Submonoid.mul_mem _ hq.2.1 (Unitary.star_mem hp.2.1), ?_⟩
  refine D.groupAction_eq_one_of_inSlice (bifundamentalDoubletFirstRep.groupAction g (Φ w)) _ (Submonoid.mul_mem _ hq.2.1 (Unitary.star_mem hp.2.1)) hp.2.2 ?_
  rw [groupAction_mul, groupAction_star_groupAction_of_mem_unitary hp.2.1]; exact hq.2.2

theorem exists_local_contDiffOn_section_sliceGaugePairs (D : LocalSliceData) {U : Set ℂ} {Φ : ℂ → MatterSpace} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    {z : ℂ} (hz : z ∈ U) {g₀ : GaugeAmbientAlgebra 2 2} (hg₀ : g₀ ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hn : ‖bifundamentalDoubletFirstRep.groupAction g₀ (Φ z) - basePointSpinor‖ < D.radius) :
    ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ ∃ s : ℂ → GaugeAmbientAlgebra 2 2, ContDiffOn ℝ ∞ s W ∧
      ∀ w ∈ W, (w, s w) ∈ sliceGaugePairs D Φ U := by
  have hc : ContDiffOn ℝ ∞ (fun w => bifundamentalDoubletFirstRep.groupAction g₀ (Φ w)) U := (bifundamentalDoubletFirstRep.groupAction g₀).contDiff.comp_contDiffOn hΦ
  refine ⟨U ∩ (fun w => bifundamentalDoubletFirstRep.groupAction g₀ (Φ w)) ⁻¹' ball basePointSpinor D.radius,
    hc.continuousOn.isOpen_inter_preimage hU isOpen_ball, ⟨hz, by simpa [mem_ball, dist_eq_norm] using hn⟩,
    Set.inter_subset_left, fun w => D.gaugeToSlice (bifundamentalDoubletFirstRep.groupAction g₀ (Φ w)) * g₀, ?_, ?_⟩
  · have hmaps : Set.MapsTo (fun w => bifundamentalDoubletFirstRep.groupAction g₀ (Φ w)) (U ∩ (fun w => bifundamentalDoubletFirstRep.groupAction g₀ (Φ w)) ⁻¹' ball basePointSpinor D.radius)
        (ball basePointSpinor (2 * D.radius)) := fun w hw => ball_subset_ball (by linarith [D.radius_pos]) hw.2
    exact (D.contDiffOn_gaugeToSlice.comp (hc.mono Set.inter_subset_left) hmaps).mul contDiffOn_const
  · intro w hw
    have hb : bifundamentalDoubletFirstRep.groupAction g₀ (Φ w) ∈ ball basePointSpinor (2 * D.radius) := ball_subset_ball (by linarith [D.radius_pos]) hw.2
    have hlt : ‖bifundamentalDoubletFirstRep.groupAction g₀ (Φ w) - basePointSpinor‖ < D.radius := by simpa [mem_ball, dist_eq_norm] using hw.2
    refine ⟨hw.1, Submonoid.mul_mem _ (D.gaugeToSlice_mem_unitary_inSlice _ hb).1 hg₀, ?_⟩
    show InSlice _ (bifundamentalDoubletFirstRep.groupAction (D.gaugeToSlice (bifundamentalDoubletFirstRep.groupAction g₀ (Φ w)) * g₀) (Φ w))
    rw [groupAction_mul]
    exact inSlice_mono (D.gaugeToSlice_mem_unitary_inSlice _ hb).2 (mul_le_mul_of_nonneg_left hlt.le (by linarith [D.one_le_sliceConstant]))

end SliceGaugeCoveringLift
end MonopoleEquations
