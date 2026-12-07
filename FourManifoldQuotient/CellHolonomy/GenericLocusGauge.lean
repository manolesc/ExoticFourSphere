import FourManifoldQuotient.CellHolonomy.GenericLocusPolydiscs

open Set unitInterval Metric

namespace FourManifoldQuotient
namespace GenericLocusHolonomy

noncomputable def halfRadiusPoint (p : ↥genericLocus) : ↥genericLocus :=
  ⟨(p.1.1, ((halfVerticalDiscRadius p.1.1 : ℝ) : ℂ)), mem_genericLocus_of_ne_zero_of_norm_lt p.2.1 (by rw [norm_halfVerticalDiscRadius]; exact halfVerticalDiscRadius_lt_verticalDiscRadius _)⟩

theorem halfRadiusPoint_snd_ne_zero (p : ↥genericLocus) : (halfRadiusPoint p).1.2 ≠ 0 := by
  simp [halfRadiusPoint, (halfVerticalDiscRadius_pos _).ne']

theorem halfRadiusPoint_mem_verticalDisc (p : ↥genericLocus) : (halfRadiusPoint p).1 ∈ verticalDisc p.1.1 :=
  mem_verticalDisc.2 ⟨rfl, by simp only [halfRadiusPoint]; rw [norm_halfVerticalDiscRadius]; exact halfVerticalDiscRadius_lt_verticalDiscRadius _⟩

theorem mem_verticalDisc_self_of_norm_lt (p : ↥genericLocus) (h : ‖p.1.2‖ < verticalDiscRadius p.1.1) : p.1 ∈ verticalDisc p.1.1 := mem_verticalDisc.2 ⟨rfl, h⟩

theorem affineSegment_to_halfRadiusPoint_mem (p : ↥genericLocus) (h : ‖p.1.2‖ < verticalDiscRadius p.1.1) : ∀ t, affineSegment p.1 (halfRadiusPoint p).1 t ∈ genericLocus := fun t =>
  verticalDisc_subset_genericLocus p.2.1 (affineSegment_mem (convex_verticalDisc _) (mem_verticalDisc_self_of_norm_lt p h) (halfRadiusPoint_mem_verticalDisc p) t)

theorem affineSegment_from_halfRadiusPoint_mem (p : ↥genericLocus) (h : ‖p.1.2‖ < verticalDiscRadius p.1.1) : ∀ t, affineSegment (halfRadiusPoint p).1 p.1 t ∈ genericLocus := fun t =>
  verticalDisc_subset_genericLocus p.2.1 (affineSegment_mem (convex_verticalDisc _) (halfRadiusPoint_mem_verticalDisc p) (mem_verticalDisc_self_of_norm_lt p h) t)

theorem norm_lt_verticalDiscRadius_of_snd_eq_zero (p : ↥genericLocus) (h : p.1.2 = 0) : ‖p.1.2‖ < verticalDiscRadius p.1.1 := by
  rw [h, norm_zero]; exact verticalDiscRadius_pos _

noncomputable def liftToArrangementComplement (p : ↥genericLocus) (h : p.1.2 ≠ 0) : ↥arrangementComplement := ⟨coordChangeInv p.1, coordChangeInv_mem_arrangementComplement p.2 h⟩

variable {G : Type} [Group G] (K : Holonomy ↥genericLocus G) (g0 : ↥arrangementComplement → G)

noncomputable def holonomyGauge (p : ↥genericLocus) : G :=
  if h : p.1.2 = 0 then
    g0 (liftToArrangementComplement (halfRadiusPoint p) (halfRadiusPoint_snd_ne_zero p)) * (K.toFun (segmentPath p (halfRadiusPoint p) (affineSegment_to_halfRadiusPoint_mem p (norm_lt_verticalDiscRadius_of_snd_eq_zero p h))))⁻¹
  else g0 (liftToArrangementComplement p h)

theorem gauge_eq_of_snd_ne_zero (p : ↥genericLocus) (h : p.1.2 ≠ 0) : holonomyGauge K g0 p = g0 (liftToArrangementComplement p h) := dif_neg h

theorem gaugeTransform_segmentPath_halfRadiusPoint_eq_one (p : ↥genericLocus) (h : p.1.2 = 0) (h' : ∀ t, affineSegment p.1 (halfRadiusPoint p).1 t ∈ genericLocus) :
    (K.gaugeTransform (holonomyGauge K g0)).toFun (segmentPath p (halfRadiusPoint p) h') = 1 := by
  show holonomyGauge K g0 p * K.toFun _ * (holonomyGauge K g0 (halfRadiusPoint p))⁻¹ = 1
  rw [gauge_eq_of_snd_ne_zero K g0 (halfRadiusPoint p) (halfRadiusPoint_snd_ne_zero p)]
  unfold holonomyGauge
  rw [dif_pos h]
  group

variable (v : FiveTuple G) (hstd : IsStandardGauge ((K.comap coordChangeMap).gaugeTransform g0) v)
include hstd

theorem gaugeTransform_mem_vertexSubgroup_of_snd_ne_zero {a b : ↥genericLocus} (γ : Path a b) (hγ : ∀ t, (γ t).1.2 ≠ 0) :
    (K.gaugeTransform (holonomyGauge K g0)).toFun γ ∈ v.vertexSubgroup := by
  have ha : a.1.2 ≠ 0 := by simpa using hγ 0
  have hb : b.1.2 ≠ 0 := by simpa using hγ 1
  have hc : Continuous fun t => (γ t).1 := continuous_subtype_val.comp γ.continuous
  let Γ : Path (liftToArrangementComplement a ha) (liftToArrangementComplement b hb) :=
    { toFun := fun t => liftToArrangementComplement (γ t) (hγ t)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        unfold coordChangeInv
        exact (continuous_fst.comp hc).prodMk ((continuous_const.add (continuous_fst.comp hc)).sub
          (continuous_const.div (continuous_snd.comp hc) hγ))
      source' := by ext : 1; simp [liftToArrangementComplement]
      target' := by ext : 1; simp [liftToArrangementComplement] }
  have hK : K.toFun γ = K.toFun (Γ.map coordChangeMap.continuous) :=
    K.toFun_eq_of_coe_eq _ _ (funext fun t => Subtype.ext (coordChange_coordChangeInv (hγ t)).symm)
  have := hstd.toFun_mem_vertexSubgroup Γ
  show holonomyGauge K g0 a * K.toFun γ * (holonomyGauge K g0 b)⁻¹ ∈ v.vertexSubgroup
  rw [gauge_eq_of_snd_ne_zero K g0 a ha, gauge_eq_of_snd_ne_zero K g0 b hb, hK]
  exact this

theorem gaugeTransform_segmentPath_from_halfRadiusPoint_mem (q : ↥genericLocus) (hq : ‖q.1.2‖ < verticalDiscRadius q.1.1) (h : ∀ t, affineSegment (halfRadiusPoint q).1 q.1 t ∈ genericLocus) :
    (K.gaugeTransform (holonomyGauge K g0)).toFun (segmentPath (halfRadiusPoint q) q h) ∈ v.vertexSubgroup := by
  have hx : q.1.1 ≠ 0 := q.2.1
  have hτ := halfVerticalDiscRadius_pos q.1.1
  by_cases h0 : q.1.2 = 0
  · rw [holonomy_eq_of_mem_convex _ (convex_verticalDisc q.1.1) (verticalDisc_subset_genericLocus hx) (segmentPath (halfRadiusPoint q) q h) (segmentPath q (halfRadiusPoint q) (affineSegment_to_halfRadiusPoint_mem q hq)).symm
      (fun t => affineSegment_mem (convex_verticalDisc _) (halfRadiusPoint_mem_verticalDisc q) (mem_verticalDisc_self_of_norm_lt q hq) t)
      (fun t => affineSegment_mem (convex_verticalDisc _) (mem_verticalDisc_self_of_norm_lt q hq) (halfRadiusPoint_mem_verticalDisc q) _), Holonomy.toFun_symm,
      gaugeTransform_segmentPath_halfRadiusPoint_eq_one K g0 q h0]
    simpa using v.vertexSubgroup.one_mem
  by_cases hs : q.1.2 ∈ Complex.slitPlane
  · apply gaugeTransform_mem_vertexSubgroup_of_snd_ne_zero K g0 v hstd
    intro t
    rw [segmentPath_apply, affineSegment_snd]
    exact segment_pos_to_slitPlane_ne_zero hτ hs t
  · have hre : q.1.2.re < 0 ∧ q.1.2.im = 0 := by
      rw [Complex.mem_slitPlane_iff] at hs; push_neg at hs
      refine ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩
      intro he; apply h0; exact Complex.ext he hs.2
    have hmn : ‖Complex.I * ((halfVerticalDiscRadius q.1.1 : ℝ) : ℂ)‖ < verticalDiscRadius q.1.1 := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_halfVerticalDiscRadius]; exact halfVerticalDiscRadius_lt_verticalDiscRadius _
    let m : ↥genericLocus := ⟨(q.1.1, Complex.I * ((halfVerticalDiscRadius q.1.1 : ℝ) : ℂ)), mem_genericLocus_of_ne_zero_of_norm_lt hx hmn⟩
    have hm : m.1 ∈ verticalDisc q.1.1 := mem_verticalDisc.2 ⟨rfl, hmn⟩
    have h1 : ∀ t, affineSegment (halfRadiusPoint q).1 m.1 t ∈ genericLocus := fun t =>
      verticalDisc_subset_genericLocus hx (affineSegment_mem (convex_verticalDisc _) (halfRadiusPoint_mem_verticalDisc q) hm t)
    have h2 : ∀ t, affineSegment m.1 q.1 t ∈ genericLocus := fun t =>
      verticalDisc_subset_genericLocus hx (affineSegment_mem (convex_verticalDisc _) hm (mem_verticalDisc_self_of_norm_lt q hq) t)
    rw [holonomy_eq_of_mem_convex _ (convex_verticalDisc q.1.1) (verticalDisc_subset_genericLocus hx) (segmentPath (halfRadiusPoint q) q h)
      ((segmentPath (halfRadiusPoint q) m h1).trans (segmentPath m q h2))
      (fun t => affineSegment_mem (convex_verticalDisc _) (halfRadiusPoint_mem_verticalDisc q) (mem_verticalDisc_self_of_norm_lt q hq) t)
      (trans_apply_mem_of_forall_mem _ _ (fun t => affineSegment_mem (convex_verticalDisc _) (halfRadiusPoint_mem_verticalDisc q) hm t)
        (fun t => affineSegment_mem (convex_verticalDisc _) hm (mem_verticalDisc_self_of_norm_lt q hq) t)), Holonomy.map_trans]
    refine v.vertexSubgroup.mul_mem (gaugeTransform_mem_vertexSubgroup_of_snd_ne_zero K g0 v hstd _ fun t => ?_) (gaugeTransform_mem_vertexSubgroup_of_snd_ne_zero K g0 v hstd _ fun t => ?_)
    · rw [segmentPath_apply, affineSegment_snd]; exact segment_pos_to_I_mul_ne_zero hτ t
    · rw [segmentPath_apply, affineSegment_snd]; exact segment_I_mul_to_neg_real_ne_zero hτ hre t

theorem gaugeTransform_mem_vertexSubgroup_of_mem_polydisc (x0 : ℂ) {a b : ↥genericLocus} (γ : Path a b) (hγ : ∀ t, (γ t).1 ∈ polydisc x0) :
    (K.gaugeTransform (holonomyGauge K g0)).toFun γ ∈ v.vertexSubgroup := by
  have ha : a.1 ∈ polydisc x0 := by simpa using hγ 0
  have hb : b.1 ∈ polydisc x0 := by simpa using hγ 1
  obtain ⟨-, ha2, ha3⟩ := fst_ne_zero_and_norm_snd_lt_of_mem_polydisc ha
  obtain ⟨-, hb2, hb3⟩ := fst_ne_zero_and_norm_snd_lt_of_mem_polydisc hb
  have hpa : (halfRadiusPoint a).1 ∈ polydisc x0 :=
    mem_polydisc.2 ⟨(mem_polydisc.1 ha).1, by simp only [halfRadiusPoint]; rw [norm_halfVerticalDiscRadius]; exact ha3⟩
  have hpb : (halfRadiusPoint b).1 ∈ polydisc x0 :=
    mem_polydisc.2 ⟨(mem_polydisc.1 hb).1, by simp only [halfRadiusPoint]; rw [norm_halfVerticalDiscRadius]; exact hb3⟩
  have s1 : ∀ t, affineSegment a.1 (halfRadiusPoint a).1 t ∈ genericLocus := fun t =>
    polydisc_subset_genericLocus x0 (affineSegment_mem (convex_polydisc x0) ha hpa t)
  have s2 : ∀ t, affineSegment (halfRadiusPoint a).1 (halfRadiusPoint b).1 t ∈ genericLocus := fun t =>
    polydisc_subset_genericLocus x0 (affineSegment_mem (convex_polydisc x0) hpa hpb t)
  have s3 : ∀ t, affineSegment (halfRadiusPoint b).1 b.1 t ∈ genericLocus := fun t =>
    polydisc_subset_genericLocus x0 (affineSegment_mem (convex_polydisc x0) hpb hb t)
  rw [holonomy_eq_of_mem_convex _ (convex_polydisc x0) (polydisc_subset_genericLocus x0) γ
    ((segmentPath a (halfRadiusPoint a) s1).trans ((segmentPath (halfRadiusPoint a) (halfRadiusPoint b) s2).trans (segmentPath (halfRadiusPoint b) b s3))) hγ
    (trans_apply_mem_of_forall_mem _ _ (fun t => affineSegment_mem (convex_polydisc x0) ha hpa t)
      (trans_apply_mem_of_forall_mem _ _ (fun t => affineSegment_mem (convex_polydisc x0) hpa hpb t)
        (fun t => affineSegment_mem (convex_polydisc x0) hpb hb t))), Holonomy.map_trans, Holonomy.map_trans]
  refine v.vertexSubgroup.mul_mem ?_ (v.vertexSubgroup.mul_mem ?_ ?_)
  · rw [holonomy_eq_of_mem_convex _ (convex_verticalDisc a.1.1) (verticalDisc_subset_genericLocus a.2.1) (segmentPath a (halfRadiusPoint a) s1)
      (segmentPath (halfRadiusPoint a) a (affineSegment_from_halfRadiusPoint_mem a ha2)).symm
      (fun t => affineSegment_mem (convex_verticalDisc _) (mem_verticalDisc_self_of_norm_lt a ha2) (halfRadiusPoint_mem_verticalDisc a) t)
      (fun t => affineSegment_mem (convex_verticalDisc _) (halfRadiusPoint_mem_verticalDisc a) (mem_verticalDisc_self_of_norm_lt a ha2) _), Holonomy.toFun_symm]
    exact v.vertexSubgroup.inv_mem (gaugeTransform_segmentPath_from_halfRadiusPoint_mem K g0 v hstd a ha2 _)
  · apply gaugeTransform_mem_vertexSubgroup_of_snd_ne_zero K g0 v hstd
    intro t
    rw [segmentPath_apply, affineSegment_snd]
    exact segment_pos_to_pos_ne_zero (halfVerticalDiscRadius_pos _) (halfVerticalDiscRadius_pos _) t
  · exact gaugeTransform_segmentPath_from_halfRadiusPoint_mem K g0 v hstd b hb2 s3

def openCover : Option ℂ → Set ↥genericLocus
  | none => {p | p.1.2 ≠ 0}
  | some x0 => {p | p.1 ∈ polydisc x0}

theorem gaugeTransform_mem_vertexSubgroup {a b : ↥genericLocus} (γ : Path a b) : (K.gaugeTransform (holonomyGauge K g0)).toFun γ ∈ v.vertexSubgroup := by
  refine Holonomy.toFun_mem_of_isOpen_cover (K.gaugeTransform (holonomyGauge K g0)) openCover ?_ ?_ v.vertexSubgroup.toSubmonoid ?_ γ
  · rintro (_ | x0)
    · exact isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const
    · exact (isOpen_polydisc x0).preimage continuous_subtype_val
  · intro p
    by_cases h : p.1.2 = 0
    · refine ⟨some p.1.1, ?_⟩
      show p.1 ∈ polydisc p.1.1
      rw [mem_polydisc, sub_self, norm_zero, h, norm_zero]
      exact ⟨by have := norm_pos_iff.2 p.2.1; linarith, polydiscFiberRadius_pos _⟩
    · exact ⟨none, h⟩
  · rintro (_ | x0) p q δ hδ
    · exact gaugeTransform_mem_vertexSubgroup_of_snd_ne_zero K g0 v hstd δ hδ
    · exact gaugeTransform_mem_vertexSubgroup_of_mem_polydisc K g0 v hstd x0 δ hδ

theorem isStandardGauge_comap_gaugeTransform (f : C(↥arrangementComplement, ↥genericLocus)) (hf : ∀ p, (f p).1 = coordChange p.1) :
    IsStandardGauge ((K.gaugeTransform (holonomyGauge K g0)).comap f) v := by
  obtain rfl := eq_coordChangeMap_of_apply_eq f hf
  have e : ∀ r : ↥arrangementComplement, holonomyGauge K g0 (coordChangeMap r) = g0 r := fun r => by
    rw [gauge_eq_of_snd_ne_zero K g0 (coordChangeMap r) (coordChange_snd_ne_zero r.2)]; congr 1; exact Subtype.ext (coordChangeInv_coordChange r.2)
  have key : ∀ {p q : ↥arrangementComplement} (γ : Path p q),
      ((K.gaugeTransform (holonomyGauge K g0)).comap coordChangeMap).toFun γ = ((K.comap coordChangeMap).gaugeTransform g0).toFun γ := by
    intro p q γ
    show holonomyGauge K g0 (coordChangeMap p) * K.toFun (γ.map coordChangeMap.continuous) * (holonomyGauge K g0 (coordChangeMap q))⁻¹ =
      g0 p * K.toFun (γ.map coordChangeMap.continuous) * (g0 q)⁻¹
    rw [e, e]
  exact ⟨hstd.satisfiesPureMappingClassRelations, fun C D D' p q γ hp hq hγ => by rw [key]; exact hstd.toFun_eq_of_mem_chamberSlitSet C D D' γ hp hq hγ,
    fun p q γ => by rw [key]; exact hstd.toFun_mem_vertexSubgroup γ⟩

end GenericLocusHolonomy
end FourManifoldQuotient
