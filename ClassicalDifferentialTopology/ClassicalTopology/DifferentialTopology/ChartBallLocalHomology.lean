import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.LocalDegreeDerivative
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeSmallChains
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C) (n : ℕ)

section

open scoped unitInterval

variable {n}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

def puncturedOpenBall (E : Type) [NormedAddCommGroup E] (r : ℝ) : Set E := {v : E | v ∈ ball (0 : E) r ∧ v ≠ 0}

lemma radialHomotopyCoeff_half_smul_mem_puncturedOpenBall (hr : 0 < r) (t : I) {v : E} (hv : v ∈ puncturedOpenBall E r) :
    radialHomotopyCoeff (r / 2) t v • v ∈ puncturedOpenBall E r := by
  refine ⟨?_, radialHomotopyCoeff_smul_ne_zero (half_pos hr) t hv.2⟩
  rw [mem_ball, dist_zero_right, norm_radialHomotopyCoeff_smul (half_pos hr) t hv.2]
  have hvr : ‖v‖ < r := mem_ball_zero_iff.1 hv.1
  have h0 := unitInterval.nonneg t; have h1 := unitInterval.le_one t
  rcases eq_or_lt_of_le h1 with ht | ht
  · rw [ht]; simpa using hvr
  · have h2 : (1 - (t : ℝ)) * (r / 2) < (1 - (t : ℝ)) * r := by nlinarith
    have h3 : (t : ℝ) * ‖v‖ ≤ (t : ℝ) * r := mul_le_mul_of_nonneg_left hvr.le h0
    linarith

lemma half_mul_inv_norm_smul_mem_puncturedOpenBall (hr : 0 < r) (w : ↥({0}ᶜ : Set E)) :
    (r / 2 * ‖(w : E)‖⁻¹) • (w : E) ∈ puncturedOpenBall E r := by
  refine ⟨?_, smul_ne_zero (mul_ne_zero (half_pos hr).ne' (inv_ne_zero (norm_ne_zero_iff.2 w.2))) w.2⟩
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (half_pos hr) (inv_pos.2 (norm_pos_iff.2 w.2))), mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2), mul_one]
  linarith

def puncturedOpenBallHomotopyEquivCompl (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv ↥(puncturedOpenBall E r) ↥({0}ᶜ : Set E) where
  toFun := ⟨fun v => ⟨v.1, v.2.2⟩, continuous_subtype_val.subtype_mk fun v => v.2.2⟩
  invFun := ⟨fun w => ⟨(r / 2 * ‖(w : E)‖⁻¹) • (w : E), half_mul_inv_norm_smul_mem_puncturedOpenBall hr w⟩,
    (((continuous_const.mul ((continuous_subtype_val.norm).inv₀ fun w => norm_ne_zero_iff.2 w.2)).smul
      continuous_subtype_val).subtype_mk (half_mul_inv_norm_smul_mem_puncturedOpenBall hr))⟩
  left_inv :=
    ⟨{ toFun := fun q => ⟨radialHomotopyCoeff (r / 2) q.1 (q.2 : E) • (q.2 : E), radialHomotopyCoeff_half_smul_mem_puncturedOpenBall hr q.1 q.2.2⟩
       continuous_toFun := (continuous_radialHomotopyCoeff_smul fun v hv => hv.2).subtype_mk fun q => radialHomotopyCoeff_half_smul_mem_puncturedOpenBall hr q.1 q.2.2
       map_zero_left := fun v => by ext : 1; simp [radialHomotopyCoeff]
       map_one_left := fun v => by ext : 1; simp [radialHomotopyCoeff] }⟩
  right_inv :=
    ⟨{ toFun := fun q => ⟨radialHomotopyCoeff (r / 2) q.1 (q.2 : E) • (q.2 : E), radialHomotopyCoeff_smul_ne_zero (half_pos hr) q.1 q.2.2⟩
       continuous_toFun := (continuous_radialHomotopyCoeff_smul fun v hv => hv).subtype_mk fun q => radialHomotopyCoeff_smul_ne_zero (half_pos hr) q.1 q.2.2
       map_zero_left := fun v => by ext : 1; simp [radialHomotopyCoeff]
       map_one_left := fun v => by ext : 1; simp [radialHomotopyCoeff] }⟩

def ballTranslateToOrigin (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : C(↥(ball x r), EuclideanSpace ℝ (Fin n)) :=
  ⟨fun v => v.1 - x, continuous_subtype_val.sub continuous_const⟩

lemma ballTranslateToOrigin_mapsTo_puncturedSpace (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : MapsTo (ballTranslateToOrigin x r) {v | v.1 ≠ x} (puncturedSpace n) :=
  fun _ hv h0 => hv (sub_eq_zero.1 h0)

theorem isIso_relativeHomologyMap_ballTranslateToOrigin (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    IsIso (relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin x r) (ballTranslateToOrigin_mapsTo_puncturedSpace x r) k) := by
  refine isIso_relativeSingularHomologyMap C R _ _ _ _ _ (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) (fun j => ?_) (fun j => ?_) k
  · have h₁ : ∀ v : ↥({v : ↥(ball x r) | v.1 ≠ x}), v.1.1 - x ∈ puncturedOpenBall (EuclideanSpace ℝ (Fin n)) r := fun v => by
      refine ⟨?_, sub_ne_zero.2 v.2⟩
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact v.1.2
    have h₂ : ∀ w : ↥(puncturedOpenBall (EuclideanSpace ℝ (Fin n)) r), w.1 + x ∈ ball x r := fun w => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 w.2.1
    have h₃ : ∀ w : ↥(puncturedOpenBall (EuclideanSpace ℝ (Fin n)) r),
        (⟨w.1 + x, h₂ w⟩ : ↥(ball x r)) ∈ {v : ↥(ball x r) | v.1 ≠ x} := fun w h =>
      w.2.2 (by simpa using congrArg (· - x) h)
    let e : ↥({v : ↥(ball x r) | v.1 ≠ x}) ≃ₜ ↥(puncturedOpenBall (EuclideanSpace ℝ (Fin n)) r) :=
      { toFun := fun v => ⟨v.1.1 - x, h₁ v⟩
        invFun := fun w => ⟨⟨w.1 + x, h₂ w⟩, h₃ w⟩
        left_inv := fun v => by ext : 2; simp
        right_inv := fun w => by ext : 1; simp
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).subtype_mk h₁
        continuous_invFun := ((continuous_subtype_val.add continuous_const).subtype_mk h₂).subtype_mk h₃ }
    have hfac : restrictMapsToHom (ballTranslateToOrigin x r) (ballTranslateToOrigin_mapsTo_puncturedSpace x r) =
        TopCat.ofHom (e : C(_, _)) ≫ TopCat.ofHom (puncturedOpenBallHomotopyEquivCompl (EuclideanSpace ℝ (Fin n)) hr).toFun := by
      apply TopCat.ext; intro v; apply Subtype.ext; rfl
    show IsIso (singularHomologyMap C R (restrictMapsToHom (ballTranslateToOrigin x r) (ballTranslateToOrigin_mapsTo_puncturedSpace x r)) j)
    rw [hfac, singularHomologyMap_comp, ← singularHomologyIsoOfHomeomorph_hom, ← singularHomologyIsoOfHomotopyEquiv_hom]
    infer_instance
  · have : ContractibleSpace ↥(ball x r) := (convex_ball x r).contractibleSpace ⟨x, mem_ball_self hr⟩
    exact isIso_singularHomologyMap_of_contractibleSpace C R _ j

end

section

variable {n}

def localHomologyExcisionIso {M : Type} [TopologicalSpace M] [T1Space M] (x : M) {V : Set M} (hV : IsOpen V) (hx : x ∈ V) (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := TopCat.of M) ({x}ᶜ : Set M) V) k ≅ relativeSingularHomology C R (subspaceInclusion (TopCat.of M) ({x}ᶜ : Set M)) k :=
  excisionIso C R (TopCat.of M) ({x}ᶜ : Set M) V isOpen_compl_singleton hV
    (eq_univ_of_forall fun y => (em (y = x)).elim (fun h => Or.inr (h ▸ hx)) Or.inl) k

end

section

variable {n}
variable {M : Type} [TopologicalSpace M]

structure BallInChartTarget (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (x : M) where
  mem_source : x ∈ e.source
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset_target : ball (e x) radius ⊆ e.target

lemma nonempty_chartBall (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {x : M} (hx : x ∈ e.source) :
    Nonempty (BallInChartTarget e x) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  exact ⟨⟨hx, r, hr, hsub⟩⟩

namespace BallInChartTarget

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M} (B : BallInChartTarget e x)

def ballPreimage : Set M := e.source ∩ e ⁻¹' ball (e x) B.radius

lemma isOpen_ballPreimage : IsOpen B.ballPreimage := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball

lemma mem_ballPreimage : x ∈ B.ballPreimage := ⟨B.mem_source, show e x ∈ ball (e x) B.radius from mem_ball_self B.radius_pos⟩

lemma chart_mem_ball (y : ↥B.ballPreimage) : e y.1 ∈ ball (e x) B.radius := y.2.2

lemma symm_mem_ballPreimage (v : ↥(ball (e x) B.radius)) : e.symm v.1 ∈ B.ballPreimage := by
  have ht : v.1 ∈ e.target := B.ball_subset_target v.2
  refine ⟨e.map_target ht, ?_⟩
  show e (e.symm v.1) ∈ ball _ _
  rw [e.right_inv ht]; exact v.2

def ballPreimageHomeomorph : ↥B.ballPreimage ≃ₜ ↥(ball (e x) B.radius) where
  toFun y := ⟨e y.1, B.chart_mem_ball y⟩
  invFun v := ⟨e.symm v.1, B.symm_mem_ballPreimage v⟩
  left_inv y := Subtype.ext (e.left_inv y.2.1)
  right_inv v := Subtype.ext (e.right_inv (B.ball_subset_target v.2))
  continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val fun y => y.2.1).subtype_mk _
  continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val fun v => B.ball_subset_target v.2).subtype_mk _

@[simp] lemma ballPreimageHomeomorph_apply_coe (y : ↥B.ballPreimage) : (B.ballPreimageHomeomorph y : EuclideanSpace ℝ (Fin n)) = e y.1 := rfl

lemma mem_compl_singleton_iff_homeo_ne (y : ↥B.ballPreimage) : y.1 ∈ ({x}ᶜ : Set M) ↔ (B.ballPreimageHomeomorph y).1 ≠ e x := by
  rw [mem_compl_singleton_iff, not_iff_not.symm, not_not, not_not]
  constructor
  · intro h; rw [ballPreimageHomeomorph_apply_coe, h]
  · intro h; exact e.injOn y.2.1 B.mem_source h

def puncturedHomeomorph : ↥(({x}ᶜ : Set M) ∩ B.ballPreimage) ≃ₜ ↥({v : ↥(ball (e x) B.radius) | v.1 ≠ e x}) where
  toFun y := ⟨B.ballPreimageHomeomorph ⟨y.1, y.2.2⟩, (B.mem_compl_singleton_iff_homeo_ne ⟨y.1, y.2.2⟩).1 y.2.1⟩
  invFun v := ⟨(B.ballPreimageHomeomorph.symm v.1).1, ⟨(B.mem_compl_singleton_iff_homeo_ne _).2 (by rw [Homeomorph.apply_symm_apply]; exact v.2), (B.ballPreimageHomeomorph.symm v.1).2⟩⟩
  left_inv y := by
    apply Subtype.ext
    show (B.ballPreimageHomeomorph.symm (B.ballPreimageHomeomorph ⟨y.1, y.2.2⟩)).1 = y.1
    rw [B.ballPreimageHomeomorph.symm_apply_apply]
  right_inv v := Subtype.ext (B.ballPreimageHomeomorph.apply_symm_apply v.1)
  continuous_toFun := (B.ballPreimageHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk fun y => y.2.2)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (B.ballPreimageHomeomorph.symm.continuous.comp continuous_subtype_val)).subtype_mk _

def excisionIso [T1Space M] (k : ℕ) := localHomologyExcisionIso C R x B.isOpen_ballPreimage B.mem_ballPreimage k

def chartPairIso (k : ℕ) : relativeSingularHomology C R (interInclusionRight (X := TopCat.of M) ({x}ᶜ : Set M) B.ballPreimage) k ≅
    relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(ball (e x) B.radius)) {v | v.1 ≠ e x}) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R (interInclusionRight (X := TopCat.of M) ({x}ᶜ : Set M) B.ballPreimage)
    (subspaceInclusion (TopCat.of ↥(ball (e x) B.radius)) {v | v.1 ≠ e x})
    (TopCat.isoOfHomeo B.puncturedHomeomorph).hom (TopCat.isoOfHomeo B.ballPreimageHomeomorph).hom (by rfl)
    (interInclusionRight_injective _ _ _) (subspaceInclusion_injective _ _) k

def translationIso (k : ℕ) : relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(ball (e x) B.radius)) {v | v.1 ≠ e x}) k ≅ localHomology C R n k :=
  haveI := isIso_relativeHomologyMap_ballTranslateToOrigin C R (e x) B.radius_pos k
  asIso (relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin (e x) B.radius) (ballTranslateToOrigin_mapsTo_puncturedSpace (e x) B.radius) k)

def localHomologyIso [T1Space M] (k : ℕ) : relativeSingularHomology C R (subspaceInclusion (TopCat.of M) ({x}ᶜ : Set M)) k ≅ localHomology C R n k :=
  (B.excisionIso C R k).symm ≪≫ B.chartPairIso C R k ≪≫ B.translationIso C R k

def chartClass [T1Space M] : R ⟶ relativeSingularHomology C R (subspaceInclusion (TopCat.of M) ({x}ᶜ : Set M)) n :=
  (localHomologyTopIso C R n).inv ≫ (B.localHomologyIso C R n).inv

end BallInChartTarget

end

section

variable {n}
variable {M : Type} [TopologicalSpace M] [T1Space M]

namespace BallInChartTarget

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M} (B : BallInChartTarget e x)

def ballParametrization : C(↥(ball (e x) B.radius), M) := ⟨fun v => e.symm v.1, e.continuousOn_symm.comp_continuous continuous_subtype_val fun v => B.ball_subset_target v.2⟩

omit [T1Space M] in
lemma ballParametrization_mapsTo : MapsTo B.ballParametrization {v | v.1 ≠ e x} ({x}ᶜ : Set M) := fun v hv h => by
  apply hv
  have h' : e.symm v.1 = x := h
  have := congrArg e h'
  rwa [e.right_inv (B.ball_subset_target v.2)] at this

lemma chartPairIso_hom_comp_ballParametrization (k : ℕ) :
    (B.chartPairIso C R k).hom ≫ relativeSingularHomologyMapOfMapsTo C R B.ballParametrization B.ballParametrization_mapsTo k = (B.excisionIso C R k).hom := by
  rw [chartPairIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, excisionIso, localHomologyExcisionIso, excisionIso_hom, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ (by apply TopCat.ext; intro y; apply Subtype.ext; exact e.left_inv y.2.2.1)
      (by apply TopCat.ext; intro y; exact e.left_inv y.2.1) _ _ k
  · rfl

theorem localHomologyIso_inv (k : ℕ) :
    (B.localHomologyIso C R k).inv = (B.translationIso C R k).inv ≫ relativeSingularHomologyMapOfMapsTo C R B.ballParametrization B.ballParametrization_mapsTo k := by
  rw [localHomologyIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc, ← B.chartPairIso_hom_comp_ballParametrization C R k,
    Iso.inv_hom_id_assoc]

theorem chartClass_eq_comp_ballParametrization :
    B.chartClass C R = (localHomologyTopIso C R n).inv ≫ (B.translationIso C R n).inv ≫ relativeSingularHomologyMapOfMapsTo C R B.ballParametrization B.ballParametrization_mapsTo n := by
  rw [chartClass, localHomologyIso_inv]

end BallInChartTarget

def localHomologyMapOfHomeomorph (h : M ≃ₜ M) (x : M) (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (TopCat.of M) ({x}ᶜ : Set M)) k ⟶ relativeSingularHomology C R (subspaceInclusion (TopCat.of M) ({h x}ᶜ : Set M)) k :=
  relativeSingularHomologyMapOfMapsTo C R (h : C(M, M))
    (fun _ hy => mem_compl_singleton_iff.2 fun hhy => (mem_compl_singleton_iff.1 hy) (h.injective hhy)) k

theorem chartClass_comp_localHomologyMapOfHomeomorph {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M} (B : BallInChartTarget e x) (h : M ≃ₜ M)
    (B' : BallInChartTarget e (h x)) (hr : B'.radius = B.radius) (w : EuclideanSpace ℝ (Fin n))
    (htrans : ∀ y ∈ B.ballPreimage, h y ∈ e.source ∧ e (h y) = e y + w) :
    B.chartClass C R ≫ localHomologyMapOfHomeomorph C R h x n = B'.chartClass C R := by
  have hx' : e (h x) = e x + w := (htrans x B.mem_ballPreimage).2
  have hT : ∀ v : ↥(ball (e x) B.radius), v.1 + w ∈ ball (e (h x)) B'.radius := fun v => by
    rw [hx', hr, mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]; exact v.2
  let Tw : C(↥(ball (e x) B.radius), ↥(ball (e (h x)) B'.radius)) := ⟨fun v => ⟨v.1 + w, hT v⟩, (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  have hTw : MapsTo Tw {v | v.1 ≠ e x} {v | v.1 ≠ e (h x)} := fun v hv h0 => hv (by
    have : v.1 + w = e (h x) := h0
    rw [hx'] at this; exact add_right_cancel this)
  have h1 : relativeSingularHomologyMapOfMapsTo C R B.ballParametrization B.ballParametrization_mapsTo n ≫ localHomologyMapOfHomeomorph C R h x n =
      relativeSingularHomologyMapOfMapsTo C R Tw hTw n ≫ relativeSingularHomologyMapOfMapsTo C R B'.ballParametrization B'.ballParametrization_mapsTo n := by
    rw [localHomologyMapOfHomeomorph, ← relativeSingularHomologyMapOfMapsTo_comp, ← relativeSingularHomologyMapOfMapsTo_comp]
    refine relativeSingularHomologyMapOfMapsTo_congr C R ?_ _ _ n
    ext v : 1
    show h (e.symm v.1) = e.symm (v.1 + w)
    have hv : e.symm v.1 ∈ B.ballPreimage := B.symm_mem_ballPreimage v
    obtain ⟨hs, he⟩ := htrans _ hv
    rw [e.right_inv (B.ball_subset_target v.2)] at he
    rw [← he, e.left_inv hs]
  have h2 : relativeSingularHomologyMapOfMapsTo C R Tw hTw n ≫ (B'.translationIso C R n).hom = (B.translationIso C R n).hom := by
    show relativeSingularHomologyMapOfMapsTo C R Tw hTw n ≫
        relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin (e (h x)) B'.radius) (ballTranslateToOrigin_mapsTo_puncturedSpace (e (h x)) B'.radius) n =
      relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin (e x) B.radius) (ballTranslateToOrigin_mapsTo_puncturedSpace (e x) B.radius) n
    rw [← relativeSingularHomologyMapOfMapsTo_comp]
    refine relativeSingularHomologyMapOfMapsTo_congr C R ?_ _ _ n
    ext v : 1
    show v.1 + w - e (h x) = v.1 - e x
    rw [hx']; abel
  rw [B.chartClass_eq_comp_ballParametrization C R, B'.chartClass_eq_comp_ballParametrization C R, Category.assoc, Category.assoc, h1]
  congr 1
  rw [← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, (Iso.eq_comp_inv _).2 h2]

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology
