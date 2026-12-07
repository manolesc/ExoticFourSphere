import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section

namespace MonopoleEquations.FreeOrbitSlice
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orbit_eq_image_unitary (P : QuaternionicRepresentation r s V) (v₀ : V) :
    P.orbit v₀ = (fun g => P.groupAction g v₀) '' (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) := by
  ext v
  simp only [QuaternionicRepresentation.orbit, Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩

theorem isCompact_orbit {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (v₀ : V) : IsCompact (P.orbit v₀) := by
  rw [orbit_eq_image_unitary]
  have hc : Continuous P.groupAction := h.contDiff_groupAction.continuous
  exact isCompact_coe_unitary.image (hc.clm_apply continuous_const)

theorem groupAction_mem_orbit {P : QuaternionicRepresentation r s V} (v₀ : V) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    P.groupAction g v₀ ∈ P.orbit v₀ := ⟨g, hg, rfl⟩

theorem self_mem_orbit {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (v₀ : V) : v₀ ∈ P.orbit v₀ :=
  ⟨1, one_mem _, by rw [h.groupAction_one, ContinuousLinearMap.one_apply]⟩

theorem exists_unitary_norm_sub_eq_infDist_orbit {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (v₀ x : V) :
    ∃ g ∈ unitary (GaugeAmbientAlgebra r s), ‖P.groupAction (star g) x - v₀‖ = Metric.infDist x (P.orbit v₀) ∧
      ∀ k ∈ unitary (GaugeAmbientAlgebra r s), ‖P.groupAction (star g) x - v₀‖ ≤ ‖P.groupAction (star g) x - P.groupAction k v₀‖ := by
  obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ :=
    (isCompact_orbit h v₀).exists_infDist_eq_dist ⟨v₀, self_mem_orbit h v₀⟩ x
  have e0 : P.groupAction g (P.groupAction (star g) x) = x := by
    show (P.groupAction g * P.groupAction (star g)) x = x
    rw [h.groupAction_mul_star_self hg, ContinuousLinearMap.one_apply]
  have key : ∀ w, ‖P.groupAction (star g) x - w‖ = ‖x - P.groupAction g w‖ := by
    intro w
    rw [← h.norm_groupAction hg (P.groupAction (star g) x - w), map_sub, e0]
  refine ⟨g, hg, ?_, fun k hk => ?_⟩
  · rw [key, hy, dist_eq_norm]
  · rw [key, key]
    have e1 : P.groupAction g (P.groupAction k v₀) = P.groupAction (g * k) v₀ := by rw [h.groupAction_mul]; rfl
    rw [e1, ← dist_eq_norm, ← dist_eq_norm, ← hy]
    exact Metric.infDist_le_dist_of_mem (groupAction_mem_orbit v₀ (mul_mem hg hk))

theorem sub_mem_slice_of_forall_norm_sub_le (hC : UnitaryChartSmoothLocalInverse) {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (v₀ u : V)
    (hu : ∀ k ∈ unitary (GaugeAmbientAlgebra r s), ‖u - v₀‖ ≤ ‖u - P.groupAction k v₀‖) : u - v₀ ∈ P.slice v₀ := by
  simp only [QuaternionicRepresentation.slice, Set.mem_setOf_eq]
  intro ξ
  obtain ⟨_, hc0, hcU, hcd, -⟩ := hC r s
  have h1 : HasDerivAt (fun t : ℝ => t • ξ) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcd h1 (by simp)
  have h3 := (ContinuousLinearMap.apply ℝ V v₀).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction h 1)
  have h4 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 h2 (by simp [hc0])
  have hF : HasDerivAt (fun t : ℝ => P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (t • ξ)) v₀) (P.infinitesimalAction ξ v₀) 0 := h4
  have hG := (hF.const_sub u).norm_sq
  have hmin : IsLocalMin (fun t : ℝ => ‖u - P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (t • ξ)) v₀‖ ^ 2) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [zero_smul, hc0, h.groupAction_one, ContinuousLinearMap.one_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu _ (hcU _).1) 2
  have := hmin.hasDerivAt_eq_zero hG
  simp only [zero_smul, hc0, h.groupAction_one, ContinuousLinearMap.one_apply, inner_neg_right] at this
  rw [real_inner_comm]
  linarith

end MonopoleEquations.FreeOrbitSlice
