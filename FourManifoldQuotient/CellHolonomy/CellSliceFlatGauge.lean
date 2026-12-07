import FourManifoldQuotient.CellHolonomy.CellPaths

open Set Topology Metric unitInterval

namespace FourManifoldQuotient

noncomputable section

namespace CellGaugeExtension

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X}
  (S : FundamentalPiece c) {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg]
  [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg) {G : Type} [Group G]

def cellSliceMap (i : Fin 2) (t : CircleProdCircle) : C(↥(ball (0 : ℝ × ℝ) 40), ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) :=
  (cellMap S Fl i).comp ⟨fun r => ⟨(t, r.1), mem_univ _, r.2⟩, by
    apply Continuous.subtype_mk; fun_prop⟩

theorem zero_mem_ball_forty : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) 40 := mem_ball_self (by norm_num)

def radialSegmentPath (r : ℝ × ℝ) (hr : r ∈ ball (0 : ℝ × ℝ) 40) :
    Path (⟨0, zero_mem_ball_forty⟩ : ↥(ball (0 : ℝ × ℝ) 40)) ⟨r, hr⟩ :=
  ⟨⟨fun s => ⟨(1 - (s : ℝ)) • (0 : ℝ × ℝ) + (s : ℝ) • r,
      convex_ball (0 : ℝ × ℝ) 40 zero_mem_ball_forty hr (by linarith [s.2.2]) s.2.1 (by ring)⟩,
    by apply Continuous.subtype_mk; fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩

open scoped Classical in
def holonomyAlongSegment (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (i : Fin 2) (t : CircleProdCircle) (r : ℝ × ℝ) : G :=
  if hr : r ∈ ball (0 : ℝ × ℝ) 40 then H.toFun ((radialSegmentPath r hr).map (cellSliceMap S Fl i t).continuous) else 1

open scoped Classical in
def sliceFlatGauge (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (i : Fin 2) (t : CircleProdCircle) (p : ComplexTwoSpace) : G :=
  if h : p ∈ cellSliceSet c S.map (S.cellChart i) t then holonomyAlongSegment S Fl H i t (Classical.choose h) else 1

theorem quotientMap_map_eq_cellMap (i : Fin 2) (t : CircleProdCircle) (p : ComplexTwoSpace) (r : ℝ × ℝ) (hr : ‖r‖ < 40)
    (h : S.map p = S.cellChart i (t, r) ∨ S.map p = c.involution (S.cellChart i (t, r))) :
    Fl.quotientMap (S.map p) = (cellMap S Fl i ⟨(t, r), mem_univ _, mem_ball_zero_iff.mpr hr⟩).1 := by
  rw [coe_cellMap]
  rcases h with h | h
  · rw [h]
  · rw [h, quotientMap_involution Fl (involution_cellChart_ne S i ⟨(t, r), mem_univ _, mem_ball_zero_iff.mpr hr⟩)]

theorem involution_map_ne_self_of_cellChart (i : Fin 2) (t : CircleProdCircle) (p : ComplexTwoSpace) (r : ℝ × ℝ) (hr : ‖r‖ < 40)
    (h : S.map p = S.cellChart i (t, r) ∨ S.map p = c.involution (S.cellChart i (t, r))) : c.involution (S.map p) ≠ S.map p := by
  have := involution_cellChart_ne S i ⟨(t, r), mem_univ _, mem_ball_zero_iff.mpr hr⟩
  rcases h with h | h
  · rw [h]; exact this
  · rw [h, c.involution_involution]; exact fun h' => this h'.symm

theorem cellCoord_eq_of_quotientMap_eq (i : Fin 2) (t : CircleProdCircle) (p p' : ComplexTwoSpace) (r r' : ℝ × ℝ) (hr : ‖r‖ < 40) (hr' : ‖r'‖ < 40)
    (h : S.map p = S.cellChart i (t, r) ∨ S.map p = c.involution (S.cellChart i (t, r)))
    (h' : S.map p' = S.cellChart i (t, r') ∨ S.map p' = c.involution (S.cellChart i (t, r')))
    (hq : Fl.quotientMap (S.map p) = Fl.quotientMap (S.map p')) : r = r' := by
  rw [quotientMap_map_eq_cellMap S Fl i t p r hr h, quotientMap_map_eq_cellMap S Fl i t p' r' hr' h'] at hq
  have := (eq_and_eq_of_cellMap_eq S Fl i i _ _ (Subtype.ext hq)).2
  exact congrArg (fun x : ↥cellDomain => x.1.2) this

theorem sliceFlatGauge_const_and_gaugeTransform_eq (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (g0 : ↥genericLocus → G) (i : Fin 2) (t : CircleProdCircle) :
    (∀ p ∈ cellSliceSet c S.map (S.cellChart i) t, ∀ p' ∈ cellSliceSet c S.map (S.cellChart i) t,
      SameQuotientImage c S.map p p' → sliceFlatGauge S Fl H i t p = sliceFlatGauge S Fl H i t p') ∧
    ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q),
      (∀ s, (γ s).1 ∈ offFixedLocus c S.piece S.map ∧ (γ s).1 ∈ cellSliceSet c S.map (S.cellChart i) t) →
      ((holonomyPullbackAlongRetraction S Fl H).gaugeTransform g0).toFun γ =
        gaugeMulInvRetractionHolonomy S Fl H g0 p * (sliceFlatGauge S Fl H i t p)⁻¹ * (gaugeMulInvRetractionHolonomy S Fl H g0 q * (sliceFlatGauge S Fl H i t q)⁻¹)⁻¹ := by
  refine ⟨?_, ?_⟩
  · intro p hp p' hp' hpp
    have e1 := Classical.choose_spec hp
    have e2 := Classical.choose_spec hp'
    have hq : Fl.quotientMap (S.map p) = Fl.quotientMap (S.map p') := by
      rcases hpp with h | h
      · rw [h]
      · rw [h, quotientMap_involution Fl (involution_map_ne_self_of_cellChart S i t p _ e1.1 e1.2)]
    simp only [sliceFlatGauge, dif_pos hp, dif_pos hp']
    rw [cellCoord_eq_of_quotientMap_eq S Fl i t p p' _ _ e1.1 e2.1 e1.2 e2.2 hq]
  · intro p q γ h
    let f : C(I, ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) := (mapToZeroSectionTorusCompl S Fl).comp
      ⟨fun s => ⟨(γ s).1, (h s).1⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    let δ : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
    have hc := gaugeTransform_toFun_eq_of_quotientMap_path S Fl H g0 γ δ fun s => ⟨(h s).1, rfl⟩
    have hδr : ∀ s r (hr : ‖r‖ < 40), (S.map (γ s).1 = S.cellChart i (t, r) ∨
        S.map (γ s).1 = c.involution (S.cellChart i (t, r))) →
        δ s = cellMap S Fl i ⟨(t, r), mem_univ _, mem_ball_zero_iff.mpr hr⟩ :=
      fun s r hr hm => Subtype.ext (quotientMap_map_eq_cellMap S Fl i t _ r hr hm)
    have hV : ∀ s, δ s ∈ cellImage S Fl i := fun s => by
      obtain ⟨r, hr, hm⟩ := (h s).2; exact ⟨_, (hδr s r hr hm).symm⟩
    set ψ := cellCoordPath S Fl i δ hV
    have hψ := cellMap_cellCoordPath S Fl i δ hV
    have hψr : ∀ s r (hr : ‖r‖ < 40), (S.map (γ s).1 = S.cellChart i (t, r) ∨
        S.map (γ s).1 = c.involution (S.cellChart i (t, r))) → (ψ s).1 = (t, r) := by
      intro s r hr hm
      have := (eq_and_eq_of_cellMap_eq S Fl i i _ _ ((hψ s).trans (hδr s r hr hm))).2
      rw [this]
    have hψt : ∀ s, (ψ s).1.1 = t := fun s => by
      obtain ⟨r, hr, hm⟩ := (h s).2; rw [hψr s r hr hm]
    let β : Path (⟨(ψ 0).1.2, (ψ 0).2.2⟩ : ↥(ball (0 : ℝ × ℝ) 40)) ⟨(ψ 1).1.2, (ψ 1).2.2⟩ :=
      ⟨⟨fun s => ⟨(ψ s).1.2, (ψ s).2.2⟩, by
        apply Continuous.subtype_mk
        exact continuous_snd.comp (continuous_subtype_val.comp ψ.continuous)⟩, rfl, rfl⟩
    have hβ : ∀ s, cellSliceMap S Fl i t (β s) = δ s := by
      intro s
      rw [← hψ s]
      show cellMap S Fl i ⟨(t, (ψ s).1.2), _⟩ = _
      congr 1; apply Subtype.ext; rw [← hψt s]
    have hp0 : (p : ComplexTwoSpace) ∈ cellSliceSet c S.map (S.cellChart i) t := by simpa using (h 0).2
    have hq1 : (q : ComplexTwoSpace) ∈ cellSliceSet c S.map (S.cellChart i) t := by simpa using (h 1).2
    have ep := Classical.choose_spec hp0
    have eq' := Classical.choose_spec hq1
    have hγ0 : (γ 0).1 = (p : ComplexTwoSpace) := by simp
    have hγ1 : (γ 1).1 = (q : ComplexTwoSpace) := by simp
    have hrp : (ψ 0).1.2 = Classical.choose hp0 := by
      rw [hψr 0 _ ep.1 (by rw [hγ0]; exact ep.2)]
    have hrq : (ψ 1).1.2 = Classical.choose hq1 := by
      rw [hψr 1 _ eq'.1 (by rw [hγ1]; exact eq'.2)]
    have bp : Classical.choose hp0 ∈ ball (0 : ℝ × ℝ) 40 := mem_ball_zero_iff.mpr ep.1
    have bq : Classical.choose hq1 ∈ ball (0 : ℝ × ℝ) 40 := mem_ball_zero_iff.mpr eq'.1
    let βc := β.cast (x' := ⟨_, bp⟩) (y' := ⟨_, bq⟩) (Subtype.ext hrp.symm)
      (Subtype.ext hrq.symm)
    have hP := H.toFun_eq_of_factor_convex (convex_ball (0 : ℝ × ℝ) 40) (cellSliceMap S Fl i t)
      ((radialSegmentPath _ bp).trans βc).toContinuousMap (radialSegmentPath _ bq).toContinuousMap (by simp) (by simp)
      (((radialSegmentPath _ bp).trans βc).map (cellSliceMap S Fl i t).continuous)
      ((radialSegmentPath _ bq).map (cellSliceMap S Fl i t).continuous) (fun _ => rfl) (fun _ => rfl)
    rw [Path.map_trans, H.map_trans] at hP
    have hβδ : H.toFun (βc.map (cellSliceMap S Fl i t).continuous) = H.toFun δ := H.toFun_eq_of_coe_eq _ _ (funext hβ)
    rw [hβδ] at hP
    have lp : sliceFlatGauge S Fl H i t p = H.toFun ((radialSegmentPath _ bp).map (cellSliceMap S Fl i t).continuous) := by
      simp only [sliceFlatGauge, dif_pos hp0, holonomyAlongSegment, dif_pos bp]
    have lq : sliceFlatGauge S Fl H i t q = H.toFun ((radialSegmentPath _ bq).map (cellSliceMap S Fl i t).continuous) := by
      simp only [sliceFlatGauge, dif_pos hq1, holonomyAlongSegment, dif_pos bq]
    have hd : H.toFun δ = (sliceFlatGauge S Fl H i t p)⁻¹ * sliceFlatGauge S Fl H i t q := by
      rw [lp, lq, ← hP]; group
    rw [hc, hd]; group

end CellGaugeExtension

end

end FourManifoldQuotient
