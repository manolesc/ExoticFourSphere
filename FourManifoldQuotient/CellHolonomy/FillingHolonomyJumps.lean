import FourManifoldQuotient.CellHolonomy.CellSliceFlatGauge

open Set Topology Metric unitInterval

namespace FourManifoldQuotient

noncomputable section

namespace CellGaugeExtension

theorem trans_apply_mem {Z : Type} [TopologicalSpace Z] {W : Set Z} {x y z : Z} (γ : Path x y)
    (δ : Path y z) (hγ : ∀ s, γ s ∈ W) (hδ : ∀ s, δ s ∈ W) : ∀ s, (γ.trans δ) s ∈ W := by
  intro s
  rw [Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

theorem symm_apply_mem {Z : Type} [TopologicalSpace Z] {W : Set Z} {x y : Z} (γ : Path x y)
    (hγ : ∀ s, γ s ∈ W) : ∀ s, γ.symm s ∈ W := fun s => by
  rw [Path.symm_apply]; exact hγ _

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X}
  (S : FundamentalPiece c) {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg]
  [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg) {G : Type} [Group G]

theorem exists_path_from_complUnionCellInnerImage (e : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) : ∃ c' : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ, ∃ _ : c' ∈ complUnionCellInnerImage S Fl, ∃ ν : Path c' e,
    (∀ j, e ∈ cellImage S Fl j → ∀ s, ν s ∈ cellImage S Fl j) ∧ (e ∈ complUnionCellInnerImage S Fl → ∀ s, ν s ∈ complUnionCellInnerImage S Fl) := by
  by_cases he : e ∈ complUnionCellInnerImage S Fl
  · exact ⟨e, he, Path.refl e, fun j hj _ => hj, fun _ _ => he⟩
  · obtain ⟨i, hi⟩ := (mem_complUnionCellInnerImage_or_exists_mem_cellImage S Fl e).resolve_left he
    obtain ⟨c', hc', ν, hν⟩ := exists_path_from_complUnionCellInnerImage_of_mem S Fl i e hi
    refine ⟨c', hc', ν, fun j hj s => ?_, fun h => absurd h he⟩
    rw [← eq_of_mem_cellImage_of_mem_cellImage S Fl i j e hi hj]; exact hν s

include S in
theorem pathConnectedSpace_compl_zeroSectionTorus [PathConnectedSpace ↥genericLocus] : PathConnectedSpace ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ := by
  have := pathConnectedSpace_offFixedLocus S
  have hj : ∀ e, ∃ y, Joined (mapToZeroSectionTorusCompl S Fl y) e := by
    intro e
    obtain ⟨c', hc', ν, -⟩ := exists_path_from_complUnionCellInnerImage S Fl e
    obtain ⟨y, -, hy⟩ := exists_mapToZeroSectionTorusCompl_eq_of_mem S Fl c' hc'
    exact ⟨y, by rw [hy]; exact ⟨ν⟩⟩
  obtain ⟨c0, -⟩ := complUnionCellInnerImage_nonempty S Fl
  refine ⟨⟨c0⟩, fun e1 e2 => ?_⟩
  obtain ⟨y1, h1⟩ := hj e1
  obtain ⟨y2, h2⟩ := hj e2
  exact (h1.symm.trans ⟨(PathConnectedSpace.somePath y1 y2).map (mapToZeroSectionTorusCompl S Fl).continuous⟩).trans h2

theorem gauge_mul_toFun_mul_inv_mem [PathConnectedSpace ↥genericLocus] (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (g0 : ↥genericLocus → G) (L : Subgroup G)
    (hK : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), ((holonomyPullbackAlongRetraction S Fl H).gaugeTransform g0).toFun γ ∈ L)
    (hJ : ∀ p ∈ offFixedLocus c S.cornerFreePart S.map, ∀ p' ∈ offFixedLocus c S.cornerFreePart S.map, SameQuotientImage c S.map p p' →
      gaugeMulInvRetractionHolonomy S Fl H g0 p * (gaugeMulInvRetractionHolonomy S Fl H g0 p')⁻¹ ∈ L)
    (p : ComplexTwoSpace) (hp : p ∈ offFixedLocus c S.piece S.map) (a : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) (δ : Path a a)
    (ha : a.1 = Fl.quotientMap (S.map p)) : gaugeMulInvRetractionHolonomy S Fl H g0 p * H.toFun δ * (gaugeMulInvRetractionHolonomy S Fl H g0 p)⁻¹ ∈ L := by
  have := locallyPathConnectedSpace_offFixedLocus S
  have := pathConnectedSpace_offFixedLocus S
  set G' : ↥(offFixedLocus c S.piece S.map) → G := fun y => gaugeMulInvRetractionHolonomy S Fl H g0 y.1 with hG'
  have hYL : ∀ ⦃y z : ↥(offFixedLocus c S.piece S.map)⦄ (γ : Path y z),
      ((H.comap (mapToZeroSectionTorusCompl S Fl)).gaugeTransform G').toFun γ ∈ L := by
    intro y z γ
    let ι : C(↥(offFixedLocus c S.piece S.map), ↥genericLocus) :=
      ⟨fun y => ⟨y.1, S.subset_genericLocus y.2.1⟩, (continuous_subtype_val).subtype_mk _⟩
    have e := gaugeTransform_toFun_eq_of_quotientMap_path S Fl H g0 (γ.map ι.continuous) (γ.map (mapToZeroSectionTorusCompl S Fl).continuous)
      fun t => ⟨(γ t).2, rfl⟩
    show gaugeMulInvRetractionHolonomy S Fl H g0 y.1 * H.toFun (γ.map (mapToZeroSectionTorusCompl S Fl).continuous) * (gaugeMulInvRetractionHolonomy S Fl H g0 z.1)⁻¹ ∈ L
    exact e ▸ hK _
  set C : Set ↥(offFixedLocus c S.piece S.map) := {y | y.1 ∈ S.cornerFreePart} with hCdef
  have hC : IsClosed C := S.isCompact_cornerFreePart.isClosed.preimage continuous_subtype_val
  have hJC : ∀ y ∈ C, ∀ y' ∈ C, mapToZeroSectionTorusCompl S Fl y = mapToZeroSectionTorusCompl S Fl y' → G' y * (G' y')⁻¹ ∈ L := by
    intro y hy y' hy' hyy
    have h1 : Fl.quotientMap (S.map y.1) = Fl.quotientMap (S.map y'.1) := congrArg Subtype.val hyy
    exact hJ y.1 ⟨hy, y.2.2⟩ y'.1 ⟨hy', y'.2.2⟩ (eq_or_eq_involution_of_quotientMap_eq Fl y.2.2 y'.2.2 h1)
  have QG := mul_toFun_mul_inv_mem_of_forall_mem_image (mapToZeroSectionTorusCompl S Fl) H G' L (isClosedMap_mapToZeroSectionTorusCompl S Fl) (exists_mem_nhds_toFun_eq_of_forall_mem Fl H) hYL C hC hJC
  have hσ : ∀ e, e ∈ complUnionCellInnerImage S Fl → ∃ y, y ∈ C ∧ mapToZeroSectionTorusCompl S Fl y = e := fun e he => exists_mapToZeroSectionTorusCompl_eq_of_mem S Fl e he
  choose σU hσC hσE using hσ
  have keyU : ∀ (c1 c2 : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) (h1 : c1 ∈ complUnionCellInnerImage S Fl) (h2 : c2 ∈ complUnionCellInnerImage S Fl)
      (ρ : Path c1 c2), (∀ s, ρ s ∈ complUnionCellInnerImage S Fl) →
      G' (σU c1 h1) * H.toFun ρ * (G' (σU c2 h2))⁻¹ ∈ L := by
    intro c1 c2 h1 h2 ρ hρ
    have := QG (σU c1 h1) (hσC c1 h1) (σU c2 h2) (hσC c2 h2)
      (ρ.cast (hσE c1 h1) (hσE c2 h2)) (fun s => ⟨σU _ (hρ s), hσC _ _, hσE _ _⟩)
    rwa [H.toFun_cast] at this
  choose cE hcE νE hνV hνU using exists_path_from_complUnionCellInnerImage S Fl
  let Γ : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ → G := fun e => G' (σU (cE e) (hcE e)) * H.toFun (νE e)
  have hloc : ∀ ⦃x y : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ⦄ (γ : Path x y), Γ x * H.toFun γ * (Γ y)⁻¹ ∈ L := by
    intro x y γ
    have := Holonomy.toFun_mem_of_isOpen_cover (H.gaugeTransform Γ)
      (fun o : Option (Fin 2) => o.elim (complUnionCellInnerImage S Fl) (cellImage S Fl))
      (fun o => by cases o with
        | none => exact isOpen_complUnionCellInnerImage S Fl
        | some i => exact isOpen_cellImage S Fl i)
      (fun e => by
        rcases mem_complUnionCellInnerImage_or_exists_mem_cellImage S Fl e with h | ⟨i, h⟩
        · exact ⟨none, h⟩
        · exact ⟨some i, h⟩)
      L.toSubmonoid ?_ γ
    · exact this
    intro o a b γ hγ
    let ρ := ((νE a).trans γ).trans (νE b).symm
    have hρ : H.toFun ρ = H.toFun (νE a) * H.toFun γ * (H.toFun (νE b))⁻¹ := by
      simp only [ρ, H.map_trans, H.toFun_symm]
    have key : (H.gaugeTransform Γ).toFun γ =
        G' (σU (cE a) (hcE a)) * H.toFun ρ * (G' (σU (cE b) (hcE b)))⁻¹ := by
      rw [hρ]; simp only [Holonomy.gaugeTransform, Γ]; group
    rw [key]
    cases o with
    | none =>
      have hγ' : ∀ s, γ s ∈ complUnionCellInnerImage S Fl := hγ
      have ha' : a ∈ complUnionCellInnerImage S Fl := by simpa using hγ' 0
      have hb' : b ∈ complUnionCellInnerImage S Fl := by simpa using hγ' 1
      exact keyU _ _ _ _ ρ (trans_apply_mem _ _ (trans_apply_mem _ _ (hνU a ha') hγ')
        (symm_apply_mem _ (hνU b hb')))
    | some i =>
      have hγ' : ∀ s, γ s ∈ cellImage S Fl i := hγ
      have ha' : a ∈ cellImage S Fl i := by simpa using hγ' 0
      have hb' : b ∈ cellImage S Fl i := by simpa using hγ' 1
      obtain ⟨ρ', hρ'U, hρρ'⟩ := exists_path_mem_compl_toFun_eq_of_mem_cellImage S Fl H i ρ (trans_apply_mem _ _ (trans_apply_mem _ _
        (hνV a i ha') hγ') (symm_apply_mem _ (hνV b i hb'))) (hcE a) (hcE b)
      rw [hρρ']
      exact keyU _ _ _ _ ρ' hρ'U
  obtain ⟨c0, hc0⟩ := complUnionCellInnerImage_nonempty S Fl
  set y0 := σU c0 hc0
  have he0 : mapToZeroSectionTorusCompl S Fl y0 ∈ complUnionCellInnerImage S Fl := by rw [hσE]; exact hc0
  obtain ⟨β⟩ := PathConnectedSpace.joined (⟨p, hp⟩ : ↥(offFixedLocus c S.piece S.map)) y0
  have X1 := hYL β
  simp only [Holonomy.gaugeTransform, Holonomy.comap] at X1
  have X2 := hloc (β.map (mapToZeroSectionTorusCompl S Fl).continuous)
  have X3 := keyU _ _ (hcE _) he0 (νE (mapToZeroSectionTorusCompl S Fl y0)) (hνU _ he0)
  have X3' := hJC _ (hσC _ he0) y0 (hσC _ hc0) (by rw [hσE, hσE])
  have ha' : a = mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩ := Subtype.ext ha
  subst ha'
  have X4 := hloc δ
  have hpa : gaugeMulInvRetractionHolonomy S Fl H g0 p * (Γ (mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩))⁻¹ ∈ L := by
    have : gaugeMulInvRetractionHolonomy S Fl H g0 p * (Γ (mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩))⁻¹ =
        (G' ⟨p, hp⟩ * H.toFun (β.map (mapToZeroSectionTorusCompl S Fl).continuous) * (G' y0)⁻¹) *
        ((G' (σU (cE (mapToZeroSectionTorusCompl S Fl y0)) (hcE _)) * H.toFun (νE (mapToZeroSectionTorusCompl S Fl y0)) *
          (G' (σU (mapToZeroSectionTorusCompl S Fl y0) he0))⁻¹) *
         (G' (σU (mapToZeroSectionTorusCompl S Fl y0) he0) * (G' y0)⁻¹))⁻¹ *
        (Γ (mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩) * H.toFun (β.map (mapToZeroSectionTorusCompl S Fl).continuous) *
          (Γ (mapToZeroSectionTorusCompl S Fl y0))⁻¹)⁻¹ := by
      simp only [Γ, G']; group
    rw [this]
    exact L.mul_mem (L.mul_mem X1 (L.inv_mem (L.mul_mem X3 X3'))) (L.inv_mem X2)
  have : gaugeMulInvRetractionHolonomy S Fl H g0 p * H.toFun δ * (gaugeMulInvRetractionHolonomy S Fl H g0 p)⁻¹ =
      (gaugeMulInvRetractionHolonomy S Fl H g0 p * (Γ (mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩))⁻¹) *
      (Γ (mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩) * H.toFun δ * (Γ (mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩))⁻¹) *
      (gaugeMulInvRetractionHolonomy S Fl H g0 p * (Γ (mapToZeroSectionTorusCompl S Fl ⟨p, hp⟩))⁻¹)⁻¹ := by group
  rw [this]
  exact L.mul_mem (L.mul_mem hpa X4) (L.inv_mem hpa)

end CellGaugeExtension

theorem fillingHolonomyHasJumps_of_holonomyAdmitsStandardGauge [Fact HolonomyAdmitsStandardGauge] : FillingHolonomyHasJumps := by
  intro X _ _ _ c S A Sg _ _ _ Fl
  obtain ⟨_, hpc, hMp⟩ := (Fact.out : HolonomyAdmitsStandardGauge)
  refine ⟨CellGaugeExtension.pathConnectedSpace_compl_zeroSectionTorus S Fl, fun G _ H => ?_⟩
  obtain ⟨g0, v, hstd⟩ := hMp G (CellGaugeExtension.holonomyPullbackAlongRetraction S Fl H)
  refine ⟨⟨(CellGaugeExtension.holonomyPullbackAlongRetraction S Fl H).gaugeTransform g0, v, CellGaugeExtension.gaugeMulInvRetractionHolonomy S Fl H g0, hstd,
    fun p q p' q' γ γ' h => CellGaugeExtension.gaugeTransform_toFun_eq_conj_of_sameQuotientImage S Fl H g0 γ γ' h⟩,
    fun p q γ a b δ h => CellGaugeExtension.gaugeTransform_toFun_eq_of_quotientMap_path S Fl H g0 γ δ h,
    fun i t => ⟨CellGaugeExtension.sliceFlatGauge S Fl H i t, (CellGaugeExtension.sliceFlatGauge_const_and_gaugeTransform_eq S Fl H g0 i t).1,
      (CellGaugeExtension.sliceFlatGauge_const_and_gaugeTransform_eq S Fl H g0 i t).2⟩, ?_⟩
  intro L hAL hJ p hp a δ ha
  exact CellGaugeExtension.gauge_mul_toFun_mul_inv_mem S Fl H g0 L (fun p q γ => hAL (hstd.mem_vertexSubgroup γ)) hJ p hp a δ ha

instance instFactFillingHolonomyHasJumps [Fact HolonomyAdmitsStandardGauge] : Fact FillingHolonomyHasJumps := ⟨fillingHolonomyHasJumps_of_holonomyAdmitsStandardGauge⟩

end

end FourManifoldQuotient
