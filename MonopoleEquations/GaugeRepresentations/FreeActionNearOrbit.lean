import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.GaugeRepresentations.FirstRepOrbitMapNormBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace NearOrbitFreeness
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem bifundamentalDoubletFirstRep_groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl

theorem bifundamentalDoubletFirstRep_groupAction_one_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl

theorem bifundamentalDoubletFirstRep_groupAction_star_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := by
  rw [← bifundamentalDoubletFirstRep_groupAction_mul_apply, Unitary.star_mul_self_of_mem hg, bifundamentalDoubletFirstRep_groupAction_one_apply]

theorem groupAction_infinitesimalAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) = bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hg ξ); simpa using this

theorem adjointAction_adjointAction_star {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
  rw [show InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = (InfinitesimalGaugeAlgebra.adjointAction g * InfinitesimalGaugeAlgebra.adjointAction (star g)) ξ from rfl, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
    Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

theorem quaternionBasis_zero : quaternionBasis 0 = 1 := by ext <;> simp [quaternionBasis]

theorem norm_le_norm_infinitesimalAction_basePointSpinor (ξ : InfinitesimalGaugeAlgebra 2 2) : ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ basePointSpinor‖ := by
  have h := sum_norm_sq_le_norm_sq_quaternionicOrbitMap_firstRepBasePoint (σ := 1) (Or.inl rfl) (fun m => if m = 0 then ξ else 0)
  have hM : bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint 1) (fun m => if m = 0 then ξ else 0) = bifundamentalDoubletFirstRep.infinitesimalAction ξ basePointSpinor := by
    simp only [QuaternionicRepresentation.quaternionicOrbitMap, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.flip_apply]
    rw [Fin.sum_univ_four]
    simp [quaternionBasis_zero, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, basePointSpinor]
  rw [hM] at h
  have hs : ∑ m : Fin 4, ‖(if m = 0 then ξ else 0 : InfinitesimalGaugeAlgebra 2 2)‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simp [Fin.sum_univ_four]
  rw [hs] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_le_norm_infinitesimalAction_groupAction_basePointSpinor {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.groupAction g basePointSpinor)‖ := by
  have h1 := groupAction_infinitesimalAction hg (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) basePointSpinor
  rw [adjointAction_adjointAction_star hg] at h1
  rw [← h1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg]
  have h2 := norm_le_norm_infinitesimalAction_basePointSpinor (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ)
  rwa [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (Unitary.star_mem hg)] at h2

theorem eq_zero_of_infinitesimalAction_basePointSpinor_eq_zero : ∀ ξ, bifundamentalDoubletFirstRep.infinitesimalAction ξ basePointSpinor = 0 → ξ = 0 := by
  intro ξ hξ
  have := norm_le_norm_infinitesimalAction_basePointSpinor ξ
  rw [hξ, norm_zero] at this
  exact norm_le_zero_iff.1 this

theorem groupAction_eq_one_of_groupAction_basePointSpinor_eq : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction g basePointSpinor = basePointSpinor → bifundamentalDoubletFirstRep.groupAction g = 1 :=
  QuaternionicRepresentationFacts.firstRepBasePointStabilizerTrivial 1 (Or.inl rfl)

theorem groupAction_eq_one_of_isSliceOfRadius_of_nearBasePointOrbit {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius basePointSpinor δ) {v : MatterSpace} (hv : NearBasePointOrbit δ v)
    {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hgv : bifundamentalDoubletFirstRep.groupAction g v = v) : bifundamentalDoubletFirstRep.groupAction g = 1 := by
  obtain ⟨g₀, hg₀, hd⟩ := hv
  have hinf : Metric.infDist v (bifundamentalDoubletFirstRep.orbit basePointSpinor) < δ := by
    refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (y := bifundamentalDoubletFirstRep.groupAction g₀ basePointSpinor) ⟨g₀, hg₀, rfl⟩) ?_
    rwa [dist_eq_norm]
  obtain ⟨W, γ, -, hvW, -, hW⟩ := hS.exists_smooth_gauge_into_slice v hinf
  obtain ⟨hγ, hsl, hn⟩ := hW v hvW
  have hΦ : basePointSpinor + (bifundamentalDoubletFirstRep.groupAction (γ v) v - basePointSpinor) = bifundamentalDoubletFirstRep.groupAction (γ v) v := by abel
  have hh : γ v * g * star (γ v) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    mul_mem (mul_mem hγ hg) (Unitary.star_mem hγ)
  have hfix : bifundamentalDoubletFirstRep.groupAction (γ v * g * star (γ v)) (basePointSpinor + (bifundamentalDoubletFirstRep.groupAction (γ v) v - basePointSpinor)) =
      basePointSpinor + (bifundamentalDoubletFirstRep.groupAction (γ v) v - basePointSpinor) := by
    rw [hΦ, bifundamentalDoubletFirstRep_groupAction_mul_apply, bifundamentalDoubletFirstRep_groupAction_mul_apply, bifundamentalDoubletFirstRep_groupAction_star_groupAction hγ, hgv]
  obtain ⟨-, h1⟩ := hS.eq_and_groupAction_eq_one_of_mem_slice _ hh _ hsl _ hsl hn hn hfix
  have hgeq : g = star (γ v) * (γ v * g * star (γ v)) * γ v := by
    have e1 := Unitary.star_mul_self_of_mem hγ
    calc g = (star (γ v) * γ v) * g * (star (γ v) * γ v) := by rw [e1]; simp
      _ = _ := by simp only [mul_assoc]
  rw [hgeq, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, h1, mul_one, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul,
    Unitary.star_mul_self_of_mem hγ, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]

theorem mul_norm_le_norm_infinitesimalAction_of_nearBasePointOrbit {δ : ℝ} (hδ : δ * (‖(bifundamentalDoubletFirstRep.infinitesimalAction : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ + 1) ≤ 1)
    {v : MatterSpace} (hv : NearBasePointOrbit δ v) (ξ : InfinitesimalGaugeAlgebra 2 2) : δ * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ v‖ := by
  obtain ⟨g₀, hg₀, hd⟩ := hv
  have h1 := norm_le_norm_infinitesimalAction_groupAction_basePointSpinor hg₀ ξ
  have h2 : ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (v - bifundamentalDoubletFirstRep.groupAction g₀ basePointSpinor)‖ ≤
      ‖(bifundamentalDoubletFirstRep.infinitesimalAction : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ * ‖ξ‖ * δ :=
    ((bifundamentalDoubletFirstRep.infinitesimalAction.le_opNorm₂ ξ _).trans (mul_le_mul_of_nonneg_left hd.le (by positivity)))
  have h3 : bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.groupAction g₀ basePointSpinor) = bifundamentalDoubletFirstRep.infinitesimalAction ξ v - bifundamentalDoubletFirstRep.infinitesimalAction ξ (v - bifundamentalDoubletFirstRep.groupAction g₀ basePointSpinor) := by
    rw [map_sub]; abel
  have h4 : ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.groupAction g₀ basePointSpinor)‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ v‖ + ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (v - bifundamentalDoubletFirstRep.groupAction g₀ basePointSpinor)‖ := by
    rw [h3]; exact norm_sub_le _ _
  have h5 := mul_le_mul_of_nonneg_right hδ (norm_nonneg ξ)
  nlinarith

end NearOrbitFreeness
open NearOrbitFreeness PlanarFieldEquations

theorem freeActionNearOrbit_of_existsSliceOfFreeOrbit [Fact ExistsSliceOfFreeOrbit] : FreeActionNearOrbit := by
  obtain ⟨δ₁, hδ₁, hS⟩ := (Fact.out : ExistsSliceOfFreeOrbit) 2 2 MatterSpace bifundamentalDoubletFirstRep basePointSpinor NearOrbitFreeness.bifundamentalDoubletFirstRep_isQuaternionicUnitary NearOrbitFreeness.eq_zero_of_infinitesimalAction_basePointSpinor_eq_zero NearOrbitFreeness.groupAction_eq_one_of_groupAction_basePointSpinor_eq
  set K := ‖(bifundamentalDoubletFirstRep.infinitesimalAction : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ with hK
  have hK1 : 0 < K + 1 := by positivity
  have hδ : 0 < min δ₁ (1 / (K + 1)) := lt_min hδ₁ (by positivity)
  refine ⟨min δ₁ (1 / (K + 1)), hδ, fun v hv => ⟨fun g hg hgv => ?_, fun ξ => ?_⟩⟩
  · exact groupAction_eq_one_of_isSliceOfRadius_of_nearBasePointOrbit (hS _ hδ (min_le_left _ _)) hv hg hgv
  · refine mul_norm_le_norm_infinitesimalAction_of_nearBasePointOrbit ?_ hv ξ
    calc min δ₁ (1 / (K + 1)) * (K + 1) ≤ 1 / (K + 1) * (K + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hK1.le
      _ = 1 := by field_simp

instance instFactFreeActionNearOrbit [Fact ExistsSliceOfFreeOrbit] : Fact FreeActionNearOrbit := ⟨freeActionNearOrbit_of_existsSliceOfFreeOrbit⟩

end MonopoleEquations
