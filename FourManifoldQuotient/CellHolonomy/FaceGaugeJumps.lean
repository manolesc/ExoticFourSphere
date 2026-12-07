import FourManifoldQuotient.CellHolonomy.TubeSegmentPaths

open Set unitInterval

namespace FourManifoldQuotient
namespace TubePathHolonomy

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {c : TubularInvolution X} (S : FundamentalPiece c)
  {G : Type} [Group G] (D : S.JumpHolonomy G)

theorem jumpsInDoubleCoset_of_jump_eq_mul (f : RelatedPairFamily (offFixedLocus c S.piece S.map) (SameQuotientImage c S.map)) (x : G) (z₀ : f.Param) (g g' : G)
    (hg : g ∈ D.tuple.vertexSubgroup) (hg' : g' ∈ D.tuple.vertexSubgroup) (hJ : D.jump (f.fst z₀).1 (f.snd z₀).1 = g * x * g') :
    D.JumpsInDoubleCoset f x := by
  rintro p p' d ⟨z, hpz, hpz', -⟩
  have hY : ∀ y : ↥(offFixedLocus c S.piece S.map), y.1 ∈ genericLocus := fun y => S.subset_genericLocus y.2.1
  let ι : C(↥(offFixedLocus c S.piece S.map), ↥genericLocus) := ⟨fun y => ⟨y.1, hY y⟩, by fun_prop⟩
  let sg : Path z₀ z := PathConnectedSpace.somePath z₀ z
  let γ := (sg.map f.fst.continuous).map ι.continuous
  let γ' := (sg.map f.snd.continuous).map ι.continuous
  have hj : D.holonomy.toFun γ' = (D.gaugeFn (f.fst z₀).1 * (D.gaugeFn (f.snd z₀).1)⁻¹)⁻¹ * D.holonomy.toFun γ *
      (D.gaugeFn (f.fst z).1 * (D.gaugeFn (f.snd z).1)⁻¹) :=
    D.toFun_eq_conj_jump γ γ' (fun t => ⟨(f.fst (sg t)).2, (f.snd (sg t)).2, f.rel (sg t)⟩)
  have hA := D.isStandardHolonomy.mem_vertexSubgroup γ
  have hA' := D.isStandardHolonomy.mem_vertexSubgroup γ'
  refine ⟨(D.holonomy.toFun γ)⁻¹ * g, D.tuple.vertexSubgroup.mul_mem (D.tuple.vertexSubgroup.inv_mem hA) hg, g' * D.holonomy.toFun γ',
    D.tuple.vertexSubgroup.mul_mem hg' hA', ?_⟩
  have e : D.gaugeFn (f.fst z).1 * (D.gaugeFn (f.snd z).1)⁻¹ =
      (D.holonomy.toFun γ)⁻¹ * (D.gaugeFn (f.fst z₀).1 * (D.gaugeFn (f.snd z₀).1)⁻¹) * D.holonomy.toFun γ' := by
    rw [hj]; group
  unfold StandardHolonomyWithJump.jump at hJ ⊢
  rw [← hpz, ← hpz', e, hJ]
  group

variable (fj : C(↥arrangementComplement, ↥genericLocus)) (f4 f1 : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement)) (g₄ g1 : ↥(pantsTube verticalTubeRadius) → G)

noncomputable def jumpInFaceGauges (q q' : ↥(pantsTube verticalTubeRadius)) : G := g₄ q * D.jump (fj (f4 q)).1 (fj (f1 q')).1 * (g1 q')⁻¹

theorem holonomy_tubePath_subThreeDivAddOneComp_eq (hfj : ∀ p, (fj p).1 = coordChange p.1)
    (hf4 : ∀ p : ↥(pantsTube verticalTubeRadius), (f4 p).1 =
      ((p.1.2.1 : ℂ) / (p.1.2.2 : ℂ), p.1.1 - (p.1.2.1 : ℂ) / (p.1.2.2 : ℂ)))
    (hf1 : ∀ p : ↥(pantsTube verticalTubeRadius), (f1 p).1 =
      ((p.1.2.2 : ℂ) * p.1.2.1, 1 + (p.1.2.2 : ℂ) * p.1.2.1 * p.1.1))
    (cc : C(I, ℂ)) (θ : C(I, ℝ)) (hc : IsAdmissibleBasePath cc) :
    (((D.holonomy.comap fj).comap f1).gaugeTransform g1).toFun
        (tubePath S.margin_pos S.margin_lt (subThreeDivAddOneComp cc (fun t => (hc t).2.1.2.1)) θ (fun t => (hc t).2.2)) =
      (jumpInFaceGauges S D fj f4 f1 g₄ g1 (mk S.margin (cc 0) (Circle.exp (θ 0)))
          (mk S.margin (subThreeDivAddOne (cc 0)) (Circle.exp (θ 0))))⁻¹ *
        (((D.holonomy.comap fj).comap f4).gaugeTransform g₄).toFun
          (tubePath S.margin_pos S.margin_lt cc θ (fun t => (hc t).2.1)) *
        jumpInFaceGauges S D fj f4 f1 g₄ g1 (mk S.margin (cc 1) (Circle.exp (θ 1)))
          (mk S.margin (subThreeDivAddOne (cc 1)) (Circle.exp (θ 1))) := by
  set P := tubePath S.margin_pos S.margin_lt cc θ (fun t => (hc t).2.1)
  set P' := tubePath S.margin_pos S.margin_lt (subThreeDivAddOneComp cc (fun t => (hc t).2.1.2.1)) θ (fun t => (hc t).2.2)
  have hP : ∀ t, (P t).1 = (cc t, Circle.exp (θ t), S.margin) := fun t => tubePath_val _ _ _ _ _ t
  have hP' : ∀ t, (P' t).1 = (subThreeDivAddOne (cc t), Circle.exp (θ t), S.margin) :=
    fun t => tubePath_val _ _ _ _ _ t
  let γ := (P.map f4.continuous).map fj.continuous
  let γ' := (P'.map f1.continuous).map fj.continuous
  have hγ : ∀ t, (γ t).1 = tubeAtInfinitySub S.margin (cc t) (Circle.exp (θ t)) := by
    intro t
    show (fj (f4 (P t))).1 = _
    rw [hfj, hf4, hP]
    rfl
  have hγ' : ∀ t, (γ' t).1 = tubeNearZeroOne S.margin (subThreeDivAddOne (cc t)) (Circle.exp (θ t)) := by
    intro t
    show (fj (f1 (P' t))).1 = _
    rw [hfj, hf1, hP']
    rfl
  have hrel : ∀ t, (γ t).1 ∈ offFixedLocus c S.piece S.map ∧ (γ' t).1 ∈ offFixedLocus c S.piece S.map ∧
      SameQuotientImage c S.map (γ t).1 (γ' t).1 := by
    intro t
    obtain ⟨z, ha, hb, -⟩ := S.faceGluingFourFive_has_middle (cc t) (hc t).1 (Circle.exp (θ t))
    rw [hγ, hγ', ← ha, ← hb]
    exact ⟨(S.faceGluingFourFive.fst z).2, (S.faceGluingFourFive.snd z).2, S.faceGluingFourFive.rel z⟩
  have hj : D.holonomy.toFun γ' =
      (D.gaugeFn (fj (f4 (mk S.margin (cc 0) (Circle.exp (θ 0))))).1 *
        (D.gaugeFn (fj (f1 (mk S.margin (subThreeDivAddOne (cc 0)) (Circle.exp (θ 0))))).1)⁻¹)⁻¹ * D.holonomy.toFun γ *
      (D.gaugeFn (fj (f4 (mk S.margin (cc 1) (Circle.exp (θ 1))))).1 *
        (D.gaugeFn (fj (f1 (mk S.margin (subThreeDivAddOne (cc 1)) (Circle.exp (θ 1))))).1)⁻¹) :=
    D.toFun_eq_conj_jump γ γ' hrel
  show g1 (mk S.margin (subThreeDivAddOne (cc 0)) (Circle.exp (θ 0))) * D.holonomy.toFun γ' *
      (g1 (mk S.margin (subThreeDivAddOne (cc 1)) (Circle.exp (θ 1))))⁻¹ = _ * (g₄ (mk S.margin (cc 0) (Circle.exp (θ 0))) *
      D.holonomy.toFun γ * (g₄ (mk S.margin (cc 1) (Circle.exp (θ 1))))⁻¹) * _
  rw [hj]
  simp only [jumpInFaceGauges, StandardHolonomyWithJump.jump]
  group

end

end TubePathHolonomy
end FourManifoldQuotient
