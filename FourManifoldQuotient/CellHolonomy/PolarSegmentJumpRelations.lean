import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps
import FourManifoldQuotient.CellHolonomy.HolonomyOfPolarLoops
import FourManifoldQuotient.CellHolonomy.LoopWordRelations

open Set unitInterval FaceGroupPresentation

namespace FourManifoldQuotient
namespace PolarSegmentPaths

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {c : TubularInvolution X} (S : FundamentalPiece c)

def smallPointFamily : SmallPointFamily := ⟨S.offsetOneFour, S.offsetTwoFour, S.continuousOn_offsetOneFour, S.continuousOn_offsetTwoFour, S.norm_offsetOneFour_lt_and_re_pos, S.norm_offsetTwoFour_lt_and_re_neg⟩

noncomputable def faceGluingOneFourFst : C(S.faceGluingOneFour.Param, ↥genericLocus) :=
  ⟨fun z => ⟨(S.faceGluingOneFour.fst z).1, S.subset_genericLocus (S.faceGluingOneFour.fst z).2.1⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp S.faceGluingOneFour.fst.continuous) _⟩

noncomputable def faceGluingOneFourSnd : C(S.faceGluingOneFour.Param, ↥genericLocus) :=
  ⟨fun z => ⟨(S.faceGluingOneFour.snd z).1, S.subset_genericLocus (S.faceGluingOneFour.snd z).2.1⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp S.faceGluingOneFour.snd.continuous) _⟩

variable {G : Type} [Group G] (D : S.JumpHolonomy G)

theorem holonomy_loop_map_eq_jump_conj (ML MR : C(↥midRegionProdCircle, ↥genericLocus))
    (hrel : ∀ p, (ML p).1 ∈ offFixedLocus c S.piece S.map ∧ (MR p).1 ∈ offFixedLocus c S.piece S.map ∧
      SameQuotientImage c S.map (ML p).1 (MR p).1) {b : ↥midRegionProdCircle} (Γ : Path b b) :
    D.holonomy.toFun (Γ.map MR.continuous) =
      (D.jump (ML b).1 (MR b).1)⁻¹ * D.holonomy.toFun (Γ.map ML.continuous) * D.jump (ML b).1 (MR b).1 :=
  D.toFun_eq_conj_jump (Γ.map ML.continuous) (Γ.map MR.continuous) (fun t => hrel (Γ t))

theorem holonomy_faceGluingOneFourSnd_eq_jump_conj {z0 z : S.faceGluingOneFour.Param} (δ : Path z0 z) :
    D.holonomy.toFun (δ.map (faceGluingOneFourSnd S).continuous) = (D.jump (S.faceGluingOneFour.fst z0).1 (S.faceGluingOneFour.snd z0).1)⁻¹ *
      D.holonomy.toFun (δ.map (faceGluingOneFourFst S).continuous) * D.jump (S.faceGluingOneFour.fst z).1 (S.faceGluingOneFour.snd z).1 :=
  D.toFun_eq_conj_jump (δ.map (faceGluingOneFourFst S).continuous) (δ.map (faceGluingOneFourSnd S).continuous)
    (fun t => ⟨(S.faceGluingOneFour.fst (δ t)).2, (S.faceGluingOneFour.snd (δ t)).2, S.faceGluingOneFour.rel (δ t)⟩)

end

end PolarSegmentPaths

open PolarSegmentPaths in
theorem jumpRelationsOneFour [Fact PantsTableFaceOneFour] [Fact PantsTableFaceTwoFour] [Fact HolonomyAdmitsStandardGauge] : JumpRelationsOneFour := by
  intro X _ _ c S G _ D
  obtain ⟨⟨fq, hfq⟩, -, -⟩ := (Fact.out : HolonomyAdmitsStandardGauge)
  have hstd := D.isStandardHolonomy.isStandardGauge_comap fq hfq
  obtain ⟨f14, hf14, hT14⟩ := (Fact.out : PantsTableFaceOneFour)
  obtain ⟨g14, hg14, hPT14⟩ := hT14 G (D.holonomy.comap fq) D.tuple hstd
  obtain ⟨f24, hf24, hT24⟩ := (Fact.out : PantsTableFaceTwoFour)
  obtain ⟨g24, hg24, hPT24⟩ := hT24 G (D.holonomy.comap fq) D.tuple hstd
  let Z := smallPointFamily S
  let ML : C(↥midRegionProdCircle, ↥genericLocus) := fq.comp (f14.comp Z.tubeMapOfPosPoint)
  let MR : C(↥midRegionProdCircle, ↥genericLocus) := fq.comp (f24.comp Z.tubeMapOfNegPoint)
  have hML : ∀ p, (ML p).1 = coordChange (p.1.1, -1 + p.1.1 + S.offsetOneFour p.1) := fun p => by
    show (fq (f14 (Z.tubeMapOfPosPoint p))).1 = _
    rw [hfq, hf14]; exact congrArg coordChange (Z.tubeMapOfPosPoint_coords_eq p)
  have hMR : ∀ p, (MR p).1 = coordChange (negInvConj p.1.1, 1 + negInvConj p.1.1 + S.offsetTwoFour p.1) := fun p => by
    show (fq (f24 (Z.tubeMapOfNegPoint p))).1 = _
    rw [hfq, hf24]; exact congrArg coordChange (Z.tubeMapOfNegPoint_coords_eq p)
  have hrel : ∀ p, (ML p).1 ∈ offFixedLocus c S.piece S.map ∧ (MR p).1 ∈ offFixedLocus c S.piece S.map ∧
      SameQuotientImage c S.map (ML p).1 (MR p).1 := by
    intro p
    obtain ⟨z, ha, hb, -⟩ := S.faceGluingOneFour_has_middle p.1.1 p.2 p.1.2
    have e1 : (ML p).1 = (S.faceGluingOneFour.fst z).1 := (hML p).trans ha.symm
    have e2 : (MR p).1 = (S.faceGluingOneFour.snd z).1 := (hMR p).trans hb.symm
    rw [e1, e2]; exact ⟨(S.faceGluingOneFour.fst z).2, (S.faceGluingOneFour.snd z).2, S.faceGluingOneFour.rel z⟩
  let J0 := D.jump (ML innerPointAnglePi).1 (MR innerPointAnglePi).1
  let s := g14 (Z.tubeMapOfPosPoint innerPointAnglePi) * J0 * (g24 (Z.tubeMapOfNegPoint innerPointAnglePi))⁻¹
  have key : ∀ Γ : Path innerPointAnglePi innerPointAnglePi,
      s⁻¹ * (((D.holonomy.comap fq).comap f14).gaugeTransform g14).toFun (Γ.map Z.tubeMapOfPosPoint.continuous) * s =
        (((D.holonomy.comap fq).comap f24).gaugeTransform g24).toFun (Γ.map Z.tubeMapOfNegPoint.continuous) := by
    intro Γ
    have hj := holonomy_loop_map_eq_jump_conj S D ML MR hrel Γ
    have eL : ((D.holonomy.comap fq).comap f14).toFun (Γ.map Z.tubeMapOfPosPoint.continuous) = D.holonomy.toFun (Γ.map ML.continuous) :=
      D.holonomy.toFun_eq_of_coe_eq _ _ rfl
    have eR : ((D.holonomy.comap fq).comap f24).toFun (Γ.map Z.tubeMapOfNegPoint.continuous) = D.holonomy.toFun (Γ.map MR.continuous) :=
      D.holonomy.toFun_eq_of_coe_eq _ _ rfl
    show s⁻¹ * (g14 (Z.tubeMapOfPosPoint innerPointAnglePi) * ((D.holonomy.comap fq).comap f14).toFun (Γ.map Z.tubeMapOfPosPoint.continuous) *
      (g14 (Z.tubeMapOfPosPoint innerPointAnglePi))⁻¹) * s = g24 (Z.tubeMapOfNegPoint innerPointAnglePi) * ((D.holonomy.comap fq).comap f24).toFun
        (Γ.map Z.tubeMapOfNegPoint.continuous) * (g24 (Z.tubeMapOfNegPoint innerPointAnglePi))⁻¹
    rw [eL, eR, hj]
    simp only [s, J0]
    group
  have hA := key fiberLoop
  rw [holonomy_fiberLoop_posPoint Z hPT14, holonomy_fiberLoop_negPoint Z hPT24] at hA
  have hB := key diagonalLoop
  rw [holonomy_diagonalLoop_posPoint Z hPT14, holonomy_diagonalLoop_negPoint Z hPT24] at hB
  have hC := key outerDetourLoop
  rw [holonomy_outerDetourLoop_posPoint Z hPT14, holonomy_outerDetourLoop_negPoint Z hPT24] at hC
  have hpm := hstd.satisfiesPureMappingClassRelations
  have hbA : D.tuple.second ∈ D.tuple.vertexSubgroup := by simpa using FiveTuple.letterValue_mem_vertexSubgroup D.tuple 2
  refine ⟨s, ?_, ⟨D.tuple.second⁻¹, D.tuple.vertexSubgroup.inv_mem hbA, ?_⟩, ⟨1, D.tuple.vertexSubgroup.one_mem, ?_⟩, ⟨1, D.tuple.vertexSubgroup.one_mem, ?_⟩⟩
  · intro p p' d hH
    obtain ⟨z, ha, hb, -⟩ := hH
    obtain ⟨z0, ha0, hb0, -⟩ := S.faceGluingOneFour_has_middle innerPointAnglePi.1.1 innerPointAnglePi.2 innerPointAnglePi.1.2
    have e0a : (S.faceGluingOneFour.fst z0).1 = (ML innerPointAnglePi).1 := ha0.trans (hML innerPointAnglePi).symm
    have e0b : (S.faceGluingOneFour.snd z0).1 = (MR innerPointAnglePi).1 := hb0.trans (hMR innerPointAnglePi).symm
    let δ : Path z0 z := PathConnectedSpace.somePath z0 z
    have hj := holonomy_faceGluingOneFourSnd_eq_jump_conj S D δ
    rw [e0a, e0b] at hj
    subst ha hb
    refine ⟨(D.holonomy.toFun (δ.map (faceGluingOneFourFst S).continuous))⁻¹ * (g14 (Z.tubeMapOfPosPoint innerPointAnglePi))⁻¹,
      D.tuple.vertexSubgroup.mul_mem (D.tuple.vertexSubgroup.inv_mem (D.isStandardHolonomy.mem_vertexSubgroup _)) (D.tuple.vertexSubgroup.inv_mem (hg14 _)),
      g24 (Z.tubeMapOfNegPoint innerPointAnglePi) * D.holonomy.toFun (δ.map (faceGluingOneFourSnd S).continuous), D.tuple.vertexSubgroup.mul_mem (hg24 _) (D.isStandardHolonomy.mem_vertexSubgroup _), ?_⟩
    rw [hj]
    simp only [s, J0]
    group
  · rw [twistOneFour_eq_evalWord, hA, evalWord_eq_conj_twistTwoFour hpm, inv_inv]
  · rw [← evalWord_mul_evalWord_eq_fourth, hB, evalWord_mul_evalWord_eq_inv_fifth hpm]; group
  · rw [← inv_mul_inv_mul_zpow_evalWord_eq_fifth_mul_inv_sq hpm, hC, inv_evalWord_mul_zpow_evalWord_eq_inv_third hpm]; group

instance instFactJumpRelationsOneFour [Fact PantsTableFaceOneFour] [Fact PantsTableFaceTwoFour] [Fact HolonomyAdmitsStandardGauge] :
    Fact JumpRelationsOneFour := ⟨jumpRelationsOneFour⟩

end FourManifoldQuotient
