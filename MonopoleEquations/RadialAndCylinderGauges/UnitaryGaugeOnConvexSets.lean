import MonopoleEquations.RadialAndCylinderGauges.LocalSliceData
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations
namespace SliceGaugeCoveringLift
open PlanarFieldEquations

variable (D : LocalSliceData) (Φ : ℂ → MatterSpace) (U : Set ℂ)

abbrev SliceGaugePairSpace := {p : ℂ × GaugeAmbientAlgebra 2 2 // p ∈ sliceGaugePairs D Φ U}

def projBase (e : SliceGaugePairSpace D Φ U) : ℂ := e.1.1

abbrev UnitaryActionKernelType := {γ : GaugeAmbientAlgebra 2 2 // γ ∈ unitaryActionKernel}

instance instFiniteUnitaryActionKernelType : Finite UnitaryActionKernelType := unitaryActionKernel_finite.to_subtype

theorem isEvenlyCovered_projBase_of_continuousOn_section {z : ℂ} {W : Set ℂ} (hW : IsOpen W) (hz : z ∈ W) {s : ℂ → GaugeAmbientAlgebra 2 2}
    (hs : ContinuousOn s W) (hg : ∀ w ∈ W, (w, s w) ∈ sliceGaugePairs D Φ U) :
    IsEvenlyCovered (projBase D Φ U) z UnitaryActionKernelType := by
  have hp : Continuous (projBase D Φ U) := continuous_fst.comp continuous_subtype_val
  refine ⟨inferInstance, W, hz, hW, hW.preimage hp, ?_⟩
  have c1 : Continuous fun x : projBase D Φ U ⁻¹' W => x.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have c2 : Continuous fun x : projBase D Φ U ⁻¹' W => s x.1.1.1 := hs.comp_continuous c1 fun x => x.2
  have c3 : Continuous fun x : projBase D Φ U ⁻¹' W => x.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have d1 : Continuous fun y : W × UnitaryActionKernelType => y.1.1 := continuous_subtype_val.comp continuous_fst
  have d2 : Continuous fun y : W × UnitaryActionKernelType => s y.1.1 := hs.comp_continuous d1 fun y => y.1.2
  have d3 : Continuous fun y : W × UnitaryActionKernelType => y.2.1 := continuous_subtype_val.comp continuous_snd
  refine ⟨{ toFun := fun x => (⟨x.1.1.1, x.2⟩, ⟨x.1.1.2 * star (s x.1.1.1), mul_star_mem_unitaryActionKernel (hg _ x.2) x.1.2⟩)
            invFun := fun y => ⟨⟨(y.1.1, y.2.1 * s y.1.1), mul_mem_sliceGaugePairs_of_mem_unitaryActionKernel (hg _ y.1.2) y.2.2⟩, y.1.2⟩
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ },
    fun x => rfl⟩
  · intro x
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext rfl ?_
    show x.1.1.2 * star (s x.1.1.1) * s x.1.1.1 = x.1.1.2
    have hu : s x.1.1.1 ∈ unitary (GaugeAmbientAlgebra 2 2) := (hg _ x.2).2.1
    rw [mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]
  · intro y
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    show y.2.1 * s y.1.1 * star (s y.1.1) = y.2.1
    have hu : s y.1.1 ∈ unitary (GaugeAmbientAlgebra 2 2) := (hg _ y.1.2).2.1
    rw [mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  · exact (c1.subtype_mk _).prodMk ((c3.mul c2.star).subtype_mk _)
  · exact ((d1.prodMk (d3.mul d2)).subtype_mk _).subtype_mk _

theorem isCoveringMapOn_projBase (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hloc : ∀ z ∈ U, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖bifundamentalDoubletFirstRep.groupAction g (Φ z) - basePointSpinor‖ < D.radius) :
    IsCoveringMapOn (projBase D Φ U) U := fun z hz => by
  obtain ⟨g, hg, hn⟩ := hloc z hz
  obtain ⟨W, hW, hzW, -, s, hs, hgd⟩ := exists_local_contDiffOn_section_sliceGaugePairs D hU hΦ hz hg hn
  exact (isEvenlyCovered_projBase_of_continuousOn_section D Φ U hW hzW hs.continuousOn hgd).to_isEvenlyCovered_preimage

open scoped Classical in
theorem exists_continuousOn_section_sliceGaugePairs_of_convex (hU : IsOpen U) (hc : Convex ℝ U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hloc : ∀ z ∈ U, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖bifundamentalDoubletFirstRep.groupAction g (Φ z) - basePointSpinor‖ < D.radius) :
    ∃ k : ℂ → GaugeAmbientAlgebra 2 2, ContinuousOn k U ∧ ∀ z ∈ U, (z, k z) ∈ sliceGaugePairs D Φ U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => 1, continuousOn_empty _, fun z hz => hz.elim⟩
  have : ContractibleSpace U := hc.contractibleSpace ⟨z₀, hz₀⟩
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨g, hg, hn⟩ := hloc z₀ hz₀
  obtain ⟨W, hW, hzW, -, s, hs, hgd⟩ := exists_local_contDiffOn_section_sliceGaugePairs D hU hΦ hz₀ hg hn
  let e₀ : SliceGaugePairSpace D Φ U := ⟨(z₀, s z₀), hgd z₀ hzW⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMapOn_projBase D Φ U hU hΦ hloc).existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, ℂ)) (a₀ := ⟨z₀, hz₀⟩) (e₀ := e₀) rfl (fun a => a.2)
  refine ⟨fun z => if h : z ∈ U then (F ⟨z, h⟩).1.2 else 1, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict (fun z => if h : z ∈ U then (F ⟨z, h⟩).1.2 else 1) = fun a => (F a).1.2 := by
      funext a; simp [Set.domRestrict, a.2]
    rw [this]; exact continuous_snd.comp (continuous_subtype_val.comp F.continuous)
  · intro z hz
    have h1 : (F ⟨z, hz⟩).1.1 = z := congr_fun hF ⟨z, hz⟩
    have h2 := (F ⟨z, hz⟩).2
    simp only [dif_pos hz]
    have : (z, (F ⟨z, hz⟩).1.2) = (F ⟨z, hz⟩).1 := Prod.ext h1.symm rfl
    rw [this]; exact h2

theorem contDiffOn_of_continuousOn_mem_sliceGaugePairs (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hloc : ∀ z ∈ U, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖bifundamentalDoubletFirstRep.groupAction g (Φ z) - basePointSpinor‖ < D.radius) {k : ℂ → GaugeAmbientAlgebra 2 2}
    (hk : ContinuousOn k U) (hgk : ∀ z ∈ U, (z, k z) ∈ sliceGaugePairs D Φ U) : ContDiffOn ℝ ∞ k U := by
  intro z hz
  obtain ⟨g, hg, hn⟩ := hloc z hz
  obtain ⟨W, hW, hzW, hWU, s, hs, hgd⟩ := exists_local_contDiffOn_section_sliceGaugePairs D hU hΦ hz hg hn
  have hγc : ContinuousAt (fun w => k w * star (s w)) z :=
    (hk.continuousAt (hU.mem_nhds hz)).mul ((hs.continuousOn.continuousAt (hW.mem_nhds hzW)).star)
  have hfin : IsClosed (unitaryActionKernel \ {k z * star (s z)}) := (unitaryActionKernel_finite.subset Set.sdiff_subset).isClosed
  have hev : ∀ᶠ w in 𝓝 z, k w * star (s w) = k z * star (s z) := by
    have h1 : ∀ᶠ w in 𝓝 z, k w * star (s w) ∈ (unitaryActionKernel \ {k z * star (s z)})ᶜ :=
      hγc (hfin.isOpen_compl.mem_nhds fun h => h.2 rfl)
    filter_upwards [h1, hW.mem_nhds hzW] with w h1 hw
    by_contra hne
    exact h1 ⟨mul_star_mem_unitaryActionKernel (hgd w hw) (hgk w (hWU hw)), hne⟩
  have hk' : k =ᶠ[𝓝 z] fun w => (k z * star (s z)) * s w := by
    filter_upwards [hev, hW.mem_nhds hzW] with w h hw
    rw [← h, mul_assoc, Unitary.star_mul_self_of_mem (hgd w hw).2.1, mul_one]
  exact ((contDiffAt_const.mul (hs.contDiffAt (hW.mem_nhds hzW))).congr_of_eventuallyEq hk').contDiffWithinAt

end SliceGaugeCoveringLift
open SliceGaugeCoveringLift PlanarFieldEquations

theorem unitaryGaugeOnConvex_of_pointwiseUnitaryGauge [Fact ExistsPointwiseUnitaryGauge] : UnitaryGaugeOnConvex := by
  obtain ⟨D⟩ := nonempty_localSliceData
  have hC : 0 < D.sliceConstant := by linarith [D.one_le_sliceConstant]
  refine ⟨D.radius / (2 * D.sliceConstant), by have := D.radius_pos; positivity, D.sliceConstant, D.one_le_sliceConstant, ?_⟩
  intro U Φ δ hU hc hΦ hδ hN
  have hδ₁ : δ ≤ D.radius := hδ.trans (div_le_self D.radius_pos.le (by linarith [D.one_le_sliceConstant]))
  have hCδ : D.sliceConstant * δ ≤ D.radius / 2 := by
    calc D.sliceConstant * δ ≤ D.sliceConstant * (D.radius / (2 * D.sliceConstant)) := mul_le_mul_of_nonneg_left hδ hC.le
      _ = D.radius / 2 := by field_simp
  have hex : ∀ z ∈ U, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), InSlice (D.sliceConstant * δ) (bifundamentalDoubletFirstRep.groupAction g (Φ z)) :=
    fun z hz => D.exists_unitary_inSlice_of_near δ hδ₁ _ (hN z hz)
  have hloc : ∀ z ∈ U, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖bifundamentalDoubletFirstRep.groupAction g (Φ z) - basePointSpinor‖ < D.radius := by
    intro z hz; obtain ⟨g, hg, hs⟩ := hex z hz
    exact ⟨g, hg, lt_of_le_of_lt (hs.1.trans hCδ) (by linarith [D.radius_pos])⟩
  obtain ⟨k, hkc, hkg⟩ := exists_continuousOn_section_sliceGaugePairs_of_convex D Φ U hU hc hΦ hloc
  refine ⟨k, ⟨contDiffOn_of_continuousOn_mem_sliceGaugePairs D Φ U hU hΦ hloc hkc hkg, fun z hz => (hkg z hz).2.1⟩, fun z hz => ?_⟩
  obtain ⟨g, hg, hs⟩ := hex z hz
  have hsl : InSlice (D.sliceConstant * D.radius) (bifundamentalDoubletFirstRep.groupAction g (Φ z)) := inSlice_mono hs (mul_le_mul_of_nonneg_left hδ₁ hC.le)
  have hG := mul_star_mem_unitaryActionKernel (hkg z hz) (show (z, g) ∈ sliceGaugePairs D Φ U from ⟨hz, hg, hsl⟩)
  have he : bifundamentalDoubletFirstRep.groupAction g (Φ z) = bifundamentalDoubletFirstRep.groupAction (k z) (Φ z) := by
    have h := congrArg (fun A => A (bifundamentalDoubletFirstRep.groupAction (k z) (Φ z))) hG.2
    rw [groupAction_mul, groupAction_star_groupAction_of_mem_unitary (hkg z hz).2.1, ContinuousLinearMap.one_apply] at h
    exact h
  rw [← he]; exact hs

instance instFactUnitaryGaugeOnConvexOfPointwiseUnitaryGauge [Fact ExistsPointwiseUnitaryGauge] : Fact UnitaryGaugeOnConvex := ⟨unitaryGaugeOnConvex_of_pointwiseUnitaryGauge⟩

end MonopoleEquations
