import FourManifoldQuotient.CellHolonomy.RetractionGaugeTransform

open Set Topology Metric unitInterval

namespace FourManifoldQuotient

noncomputable section

namespace CellGaugeExtension

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X}
  (S : FundamentalPiece c) {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg]
  [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg) {G : Type} [Group G]

def cellCoordPath (i : Fin 2) {a b : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ} (ρ : Path a b) (hρ : ∀ s, ρ s ∈ cellImage S Fl i) :
    C(I, ↥cellDomain) :=
  ⟨fun s => (isOpenEmbedding_cellMap S Fl i).toIsEmbedding.toHomeomorph.symm ⟨ρ s, hρ s⟩,
    (isOpenEmbedding_cellMap S Fl i).toIsEmbedding.toHomeomorph.symm.continuous.comp
      (ρ.continuous.subtype_mk _)⟩

theorem cellMap_cellCoordPath (i : Fin 2) {a b : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ} (ρ : Path a b)
    (hρ : ∀ s, ρ s ∈ cellImage S Fl i) (s : I) : cellMap S Fl i (cellCoordPath S Fl i ρ hρ s) = ρ s := by
  have := (isOpenEmbedding_cellMap S Fl i).toIsEmbedding.toHomeomorph.apply_symm_apply ⟨ρ s, hρ s⟩
  exact congrArg Subtype.val this

theorem cellMap_mk (i : Fin 2) (p : ↥cellDomain) (h : (p.1.1, p.1.2) ∈ cellDomain) :
    cellMap S Fl i ⟨(p.1.1, p.1.2), h⟩ = cellMap S Fl i p := rfl

theorem exists_path_mem_compl_toFun_eq_of_mem_cellImage (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (i : Fin 2) {a b : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ} (ρ : Path a b)
    (hρ : ∀ s, ρ s ∈ cellImage S Fl i) (ha : a ∈ complUnionCellInnerImage S Fl) (hb : b ∈ complUnionCellInnerImage S Fl) :
    ∃ ρ' : Path a b, (∀ s, ρ' s ∈ complUnionCellInnerImage S Fl) ∧ H.toFun ρ = H.toFun ρ' := by
  set ψ := cellCoordPath S Fl i ρ hρ
  have hψ := cellMap_cellCoordPath S Fl i ρ hρ
  have hout : ∀ s, ρ s ∈ complUnionCellInnerImage S Fl → 36 < ‖(ψ s).1.2‖ := by
    intro s hs
    by_contra hle
    apply hs
    simp only [mem_iUnion]
    exact ⟨i, ψ s, not_lt.mp hle, hψ s⟩
  have h0 : 36 < ‖(ψ 0).1.2‖ := hout 0 (by simpa using ha)
  have h1 : 36 < ‖(ψ 1).1.2‖ := hout 1 (by simpa using hb)
  have hin : ∀ s, ‖(ψ s).1.2‖ < 40 := fun s => mem_ball_zero_iff.mp (ψ s).2.2
  obtain ⟨ω, hω⟩ := isPathConnected_annulus.joinedIn _ ⟨h0, hin 0⟩ _ ⟨h1, hin 1⟩
  have hmem : ∀ (s u : I), ((ψ s).1.1, (1 - (u : ℝ)) • (ψ s).1.2 + (u : ℝ) • ω s) ∈ cellDomain :=
    fun s u => ⟨mem_univ _, convex_ball (0 : ℝ × ℝ) 40 (ψ s).2.2
      (mem_ball_zero_iff.mpr (hω s).2) (by linarith [u.2.2]) u.2.1 (by ring)⟩
  let F : C(I × I, ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) := (cellMap S Fl i).comp
    ⟨fun su => ⟨_, hmem su.1 su.2⟩, by
      apply Continuous.subtype_mk
      have hψc : Continuous fun s => (ψ s).1 := continuous_subtype_val.comp ψ.continuous
      fun_prop⟩
  have hFs : ∀ s u, F (s, u) = cellMap S Fl i ⟨_, hmem s u⟩ := fun _ _ => rfl
  have hend : ∀ (s u : I), ω s = (ψ s).1.2 →
      F (s, u) = ρ s := by
    intro s u hs
    rw [hFs, ← hψ s]
    congr 1
    apply Subtype.ext
    show ((ψ s).1.1, (1 - (u : ℝ)) • (ψ s).1.2 + (u : ℝ) • ω s) = (ψ s).1
    rw [hs, ← add_smul]; simp
  have hF0 : ∀ u, F (0, u) = a := fun u => by
    rw [hend 0 u (by rw [ω.source])]; simp
  have hF1 : ∀ u, F (1, u) = b := fun u => by
    rw [hend 1 u (by rw [ω.target])]; simp
  let ρ' : Path a b := ⟨⟨fun s => F (s, 1), by fun_prop⟩, hF0 1, hF1 1⟩
  refine ⟨ρ', fun s => ?_, ?_⟩
  · show F (s, 1) ∈ complUnionCellInnerImage S Fl
    rw [hFs]
    apply cellMap_mem_complUnionCellInnerImage
    show 36 < ‖(1 - ((1 : I) : ℝ)) • (ψ s).1.2 + ((1 : I) : ℝ) • ω s‖
    simpa using (hω s).1
  · have sq := H.toFun_mul_eq_of_square F ρ (Path.refl b) (Path.refl a) ρ'
      (fun s => by
        rw [hFs, ← hψ s]; congr 1; apply Subtype.ext
        show (ψ s).1 = ((ψ s).1.1, (1 - ((0 : I) : ℝ)) • (ψ s).1.2 + ((0 : I) : ℝ) • ω s)
        simp)
      (fun t => (hF1 t).symm) (fun t => (hF0 t).symm) (fun s => rfl)
    rw [H.toFun_refl, H.toFun_refl, mul_one, one_mul] at sq
    exact sq

def annulusBasePoint : ℝ × ℝ := (38, 0)

theorem norm_annulusBasePoint : ‖annulusBasePoint‖ = 38 := by simp [annulusBasePoint, Prod.norm_def]

theorem mk_annulusBasePoint_mem_cellDomain (t : CircleProdCircle) : (t, annulusBasePoint) ∈ cellDomain :=
  ⟨mem_univ _, mem_ball_zero_iff.mpr (by rw [norm_annulusBasePoint]; norm_num)⟩

theorem complUnionCellInnerImage_nonempty : (complUnionCellInnerImage S Fl).Nonempty :=
  ⟨cellMap S Fl 0 ⟨((1, 1), annulusBasePoint), mk_annulusBasePoint_mem_cellDomain _⟩, cellMap_mem_complUnionCellInnerImage S Fl 0 _ (by
    show 36 < ‖annulusBasePoint‖; rw [norm_annulusBasePoint]; norm_num)⟩

theorem exists_path_from_complUnionCellInnerImage_of_mem (i : Fin 2) (e : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) (he : e ∈ cellImage S Fl i) :
    ∃ c' ∈ complUnionCellInnerImage S Fl, ∃ ν : Path c' e, ∀ s, ν s ∈ cellImage S Fl i := by
  obtain ⟨p, rfl⟩ := he
  have hmem : ∀ s : I, (p.1.1, (1 - (s : ℝ)) • annulusBasePoint + (s : ℝ) • p.1.2) ∈ cellDomain :=
    fun s => ⟨mem_univ _, convex_ball (0 : ℝ × ℝ) 40 (mk_annulusBasePoint_mem_cellDomain p.1.1).2 p.2.2
      (by linarith [s.2.2]) s.2.1 (by ring)⟩
  let σp : Path (⟨(p.1.1, annulusBasePoint), mk_annulusBasePoint_mem_cellDomain _⟩ : ↥cellDomain) p :=
    ⟨⟨fun s => ⟨_, hmem s⟩, by apply Continuous.subtype_mk; fun_prop⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
  refine ⟨_, cellMap_mem_complUnionCellInnerImage S Fl i _ (by show 36 < ‖annulusBasePoint‖; rw [norm_annulusBasePoint]; norm_num),
    σp.map (cellMap S Fl i).continuous, fun s => ⟨_, rfl⟩⟩

end CellGaugeExtension

end

end FourManifoldQuotient
