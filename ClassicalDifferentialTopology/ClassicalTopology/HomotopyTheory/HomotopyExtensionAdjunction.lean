import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.AdjunctionSpace
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CylinderRetractionOfCells
import Mathlib.Topology.Homotopy.Equiv

open Set Metric Topology Function unitInterval

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open AdjunctionSpace

section

variable {K D D' : Type*} [TopologicalSpace K] [TopologicalSpace D] [TopologicalSpace D']
  {S : Set D} {S' : Set D'} (f : C(S, K)) (f' : C(S', K))

def AdjunctionSpace.congrHomeomorph (e : D ≃ₜ D') (hS : ∀ d, d ∈ S ↔ e d ∈ S')
    (hf : ∀ (d : D) (h : d ∈ S), f' ⟨e d, (hS d).mp h⟩ = f ⟨d, h⟩) :
    AdjunctionSpace S f ≃ₜ AdjunctionSpace S' f' where
  toFun := lift S f (inl S' f') ((inr S' f').comp e) (fun s =>
    (inr_eq_inl_iff S' f').mpr ⟨(hS s).mp s.2, hf s s.2⟩)
  invFun := lift S' f' (inl S f) ((inr S f).comp (e.symm : C(D', D))) (fun s' => by
    have h : e.symm s' ∈ S := by rw [hS, e.apply_symm_apply]; exact s'.2
    refine (inr_eq_inl_iff S f).mpr ⟨h, ?_⟩
    refine (hf _ h).symm.trans ?_
    congr 1; ext; simp)
  left_inv x := by
    induction x using AdjunctionSpace.ind with
    | hl k => simp
    | hr d => simp
  right_inv x := by
    induction x using AdjunctionSpace.ind with
    | hl k => simp
    | hr d => simp
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

@[simp] lemma AdjunctionSpace.congrHomeomorph_inl (e : D ≃ₜ D') (hS hf) (k : K) :
    AdjunctionSpace.congrHomeomorph f f' e hS hf (inl S f k) = inl S' f' k := rfl

@[simp] lemma AdjunctionSpace.congrHomeomorph_inr (e : D ≃ₜ D') (hS hf) (d : D) :
    AdjunctionSpace.congrHomeomorph f f' e hS hf (inr S f d) = inr S' f' (e d) := rfl

end

def baseUnionCylinder (D : Type*) (S : Set D) : Set (D × I) := {p | p.2 = 0 ∨ p.1 ∈ S}

structure HomotopyExtensionDeformationRetraction (D : Type*) [TopologicalSpace D] (S : Set D) where
  deformationRetraction : C(D × I, D × I)
  deformationRetraction_mem : ∀ p, deformationRetraction p ∈ baseUnionCylinder D S
  retraction_of_mem : ∀ p ∈ baseUnionCylinder D S, deformationRetraction p = p
  homotopy : (ContinuousMap.id (D × I)).HomotopyRel deformationRetraction (baseUnionCylinder D S)

section

variable {K D : Type*} [TopologicalSpace K] [TopologicalSpace D] {S : Set D} (hS : IsClosed S)
  (hd : HomotopyExtensionDeformationRetraction D S) (F : C(S × I, K))

def cylinderSet (S : Set D) : Set (D × I) := {p | p.1 ∈ S}

def cylinderMap : C(cylinderSet S, K) :=
  ⟨fun p => F (⟨p.1.1, p.2⟩, p.1.2), by fun_prop⟩

@[simp] lemma cylinderMap_apply (p : cylinderSet S) : cylinderMap F p = F (⟨p.1.1, p.2⟩, p.1.2) := rfl

abbrev HomotopyAdjunctionSpace : Type _ := AdjunctionSpace (cylinderSet S) (cylinderMap F)

def attachingMapAtZero : C(S, K) := ⟨fun s => F (s, 0), by fun_prop⟩

@[simp] lemma attachingMapAtZero_apply (s : S) : attachingMapAtZero F s = F (s, 0) := rfl

def adjunctionToHomotopyAdjunction : C(AdjunctionSpace S (attachingMapAtZero F), HomotopyAdjunctionSpace F) :=
  lift S (attachingMapAtZero F) (inl (cylinderSet S) (cylinderMap F))
    ((inr (cylinderSet S) (cylinderMap F)).comp ⟨fun d => (d, 0), by fun_prop⟩) (fun s => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [inr_of_mem (cylinderSet S) (cylinderMap F) (show (↑s, (0 : I)) ∈ cylinderSet S from s.2)]
      rfl)

@[simp] lemma adjunctionToHomotopyAdjunction_inl (k : K) : adjunctionToHomotopyAdjunction F (inl S _ k) = inl _ _ k := rfl
@[simp] lemma adjunctionToHomotopyAdjunction_inr (d : D) : adjunctionToHomotopyAdjunction F (inr S _ d) = inr _ _ (d, 0) := rfl

def baseUnionCylinderToAdjunction (p : D × I) : AdjunctionSpace S (attachingMapAtZero F) := by
  classical
  exact if h : p.1 ∈ S then inl S (attachingMapAtZero F) (F (⟨p.1, h⟩, p.2)) else inr S (attachingMapAtZero F) p.1

lemma baseUnionCylinderToAdjunction_of_mem {p : D × I} (h : p.1 ∈ S) :
    baseUnionCylinderToAdjunction F p = inl S (attachingMapAtZero F) (F (⟨p.1, h⟩, p.2)) := by
  simp [baseUnionCylinderToAdjunction, h]

lemma baseUnionCylinderToAdjunction_of_snd_eq_zero {p : D × I} (h : p.2 = 0) :
    baseUnionCylinderToAdjunction F p = inr S (attachingMapAtZero F) p.1 := by
  by_cases hp : p.1 ∈ S
  · rw [baseUnionCylinderToAdjunction_of_mem F hp]
    obtain ⟨d, t⟩ := p
    simp only at h hp ⊢; subst h
    exact (inr_of_mem S (attachingMapAtZero F) hp).symm
  · simp [baseUnionCylinderToAdjunction, hp]

include hS in
lemma continuousOn_baseUnionCylinderToAdjunction : ContinuousOn (baseUnionCylinderToAdjunction F) (baseUnionCylinder D S) := by
  have h1 : baseUnionCylinder D S = {p : D × I | p.2 = 0} ∪ cylinderSet S := by
    ext p; simp [baseUnionCylinder, cylinderSet]
  rw [h1]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.preimage continuous_snd)
    (hS.preimage continuous_fst)
  · refine ((inr S (attachingMapAtZero F)).continuous.comp continuous_fst).continuousOn.congr ?_
    intro p hp
    exact baseUnionCylinderToAdjunction_of_snd_eq_zero F hp
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (cylinderSet S).domRestrict (baseUnionCylinderToAdjunction F) = fun p => inl S (attachingMapAtZero F) (cylinderMap F p) := by
      funext p; exact baseUnionCylinderToAdjunction_of_mem F p.2
    rw [this]; fun_prop

def homotopyAdjunctionToAdjunction : C(HomotopyAdjunctionSpace F, AdjunctionSpace S (attachingMapAtZero F)) :=
  lift (cylinderSet S) (cylinderMap F) (inl S (attachingMapAtZero F))
    ⟨baseUnionCylinderToAdjunction F ∘ hd.deformationRetraction, (continuousOn_baseUnionCylinderToAdjunction hS F).comp_continuous hd.deformationRetraction.continuous hd.deformationRetraction_mem⟩
    (fun p => by
      simp only [ContinuousMap.coe_mk, comp_apply, cylinderMap_apply]
      rw [hd.retraction_of_mem p.1 (Or.inr p.2), baseUnionCylinderToAdjunction_of_mem F p.2])

@[simp] lemma homotopyAdjunctionToAdjunction_inl (k : K) : homotopyAdjunctionToAdjunction hS hd F (inl _ _ k) = inl S _ k := rfl

lemma homotopyAdjunctionToAdjunction_inr (p : D × I) : homotopyAdjunctionToAdjunction hS hd F (inr _ _ p) = baseUnionCylinderToAdjunction F (hd.deformationRetraction p) := rfl

lemma homotopyAdjunctionToAdjunction_comp_adjunctionToHomotopyAdjunction : (homotopyAdjunctionToAdjunction hS hd F).comp (adjunctionToHomotopyAdjunction F) = ContinuousMap.id _ := by
  apply hom_ext
  · rfl
  · ext d
    simp only [ContinuousMap.comp_apply, adjunctionToHomotopyAdjunction_inr, homotopyAdjunctionToAdjunction_inr, ContinuousMap.id_apply]
    rw [hd.retraction_of_mem _ (Or.inl rfl), baseUnionCylinderToAdjunction_of_snd_eq_zero F rfl]

lemma adjunctionToHomotopyAdjunction_baseUnionCylinderToAdjunction {p : D × I} (hp : p ∈ baseUnionCylinder D S) :
    adjunctionToHomotopyAdjunction F (baseUnionCylinderToAdjunction F p) = inr (cylinderSet S) (cylinderMap F) p := by
  by_cases h : p.1 ∈ S
  · rw [baseUnionCylinderToAdjunction_of_mem F h, adjunctionToHomotopyAdjunction_inl]
    exact (inr_of_mem (cylinderSet S) (cylinderMap F) (show p ∈ cylinderSet S from h)).symm
  · have h0 : p.2 = 0 := hp.resolve_right h
    rw [baseUnionCylinderToAdjunction_of_snd_eq_zero F h0, adjunctionToHomotopyAdjunction_inr]
    obtain ⟨d, t⟩ := p; simp only at h0; subst h0; rfl

def homotopyAdjunctionDeformation : (ContinuousMap.id (HomotopyAdjunctionSpace F)).Homotopy ((adjunctionToHomotopyAdjunction F).comp (homotopyAdjunctionToAdjunction hS hd F)) where
  toFun q := lift (cylinderSet S) (cylinderMap F) (inl _ _)
      ((inr (cylinderSet S) (cylinderMap F)).comp ⟨fun p => hd.homotopy (q.1, p), by fun_prop⟩)
      (fun p => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [hd.homotopy.eq_fst q.1 (show (p : D × I) ∈ baseUnionCylinder D S from Or.inr p.2)]
        exact inr_of_mem _ _ p.2) q.2
  continuous_toFun := by
    apply (isQuotientMap_mk (cylinderSet S) (cylinderMap F)).continuous_lift_prod_right
    have : (fun p : I × (K ⊕ (D × I)) => lift (cylinderSet S) (cylinderMap F) (inl _ _)
        ((inr (cylinderSet S) (cylinderMap F)).comp ⟨fun p' => hd.homotopy (p.1, p'), by fun_prop⟩) (by
          intro p'
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          rw [hd.homotopy.eq_fst p.1 (show (p' : D × I) ∈ baseUnionCylinder D S from Or.inr p'.2)]
          exact inr_of_mem _ _ p'.2) (mk _ _ p.2)) =
        fun p => Sum.elim (fun k => inl (cylinderSet S) (cylinderMap F) k) (fun d => inr _ _ (hd.homotopy (p.1, d))) p.2 := by
      funext p; rcases p with ⟨t, k | d⟩ <;> rfl
    rw [this]
    have hcont : Continuous ((Sum.elim (fun q : I × K => inl (cylinderSet S) (cylinderMap F) q.2)
        (fun q : I × (D × I) => inr (cylinderSet S) (cylinderMap F) (hd.homotopy (q.1, q.2)))) ∘
        (Homeomorph.prodSumDistrib (X := I) (Y := K) (Z := D × I))) :=
      (Continuous.sumElim ((inl _ _).continuous.comp continuous_snd)
        ((inr (cylinderSet S) (cylinderMap F)).continuous.comp (by
          simpa only [Prod.mk.eta] using hd.homotopy.continuous))).comp (Homeomorph.continuous _)
    convert hcont using 1
    funext p; rcases p with ⟨t, k | d⟩ <;> rfl
  map_zero_left w := by
    induction w using AdjunctionSpace.ind with
    | hl k => rfl
    | hr p => simp
  map_one_left w := by
    induction w using AdjunctionSpace.ind with
    | hl k => rfl
    | hr p =>
      simp only [lift_inr, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.HomotopyWith.apply_one,
        homotopyAdjunctionToAdjunction_inr]
      rw [adjunctionToHomotopyAdjunction_baseUnionCylinderToAdjunction F (hd.deformationRetraction_mem p)]

def homotopyEquivDoubleMapping : ContinuousMap.HomotopyEquiv (AdjunctionSpace S (attachingMapAtZero F)) (HomotopyAdjunctionSpace F) where
  toFun := adjunctionToHomotopyAdjunction F
  invFun := homotopyAdjunctionToAdjunction hS hd F
  left_inv := by rw [homotopyAdjunctionToAdjunction_comp_adjunctionToHomotopyAdjunction]
  right_inv := ⟨(homotopyAdjunctionDeformation hS hd F).symm⟩

def timeReverse (D : Type*) [TopologicalSpace D] : D × I ≃ₜ D × I where
  toFun p := (p.1, σ p.2)
  invFun p := (p.1, σ p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def reverseCylinderMap : C(S × I, K) := ⟨fun p => F (p.1, σ p.2), by fun_prop⟩

@[simp] lemma reverseCylinderMap_apply (p : S × I) : reverseCylinderMap F p = F (p.1, σ p.2) := rfl

def doubleMappingReverseHomeomorph : HomotopyAdjunctionSpace F ≃ₜ HomotopyAdjunctionSpace (reverseCylinderMap F) :=
  AdjunctionSpace.congrHomeomorph (cylinderMap F) (cylinderMap (reverseCylinderMap F)) (timeReverse D)
    (fun p => Iff.rfl) (fun p h => by simp [timeReverse, cylinderMap])

end

section

variable {K D : Type*} [TopologicalSpace K] [TopologicalSpace D] {S : Set D}

def AdjunctionSpace.congrOfEq {f g : C(S, K)} (h : ∀ s, f s = g s) : AdjunctionSpace S f ≃ₜ AdjunctionSpace S g :=
  AdjunctionSpace.congrHomeomorph f g (Homeomorph.refl D) (fun _ => Iff.rfl) (fun d hd => (h ⟨d, hd⟩).symm)

def AdjunctionSpace.homotopyEquivOfHomotopy (hS : IsClosed S) (hd : HomotopyExtensionDeformationRetraction D S) {f₀ f₁ : C(S, K)}
    (G : f₀.Homotopy f₁) : ContinuousMap.HomotopyEquiv (AdjunctionSpace S f₀) (AdjunctionSpace S f₁) :=
  let F : C(S × I, K) := ⟨fun p => G (p.2, p.1), by fun_prop⟩
  have h0 : ∀ s, f₀ s = attachingMapAtZero F s := fun s => (G.apply_zero s).symm
  have h1 : ∀ s, f₁ s = attachingMapAtZero (reverseCylinderMap F) s := fun s => by
    simp [F, unitInterval.symm_zero]
  ((((AdjunctionSpace.congrOfEq h0).toHomotopyEquiv.trans (homotopyEquivDoubleMapping hS hd F)).trans
    (doubleMappingReverseHomeomorph F).toHomotopyEquiv).trans (homotopyEquivDoubleMapping hS hd (reverseCylinderMap F)).symm).trans
    (AdjunctionSpace.congrOfEq h1).symm.toHomotopyEquiv

@[simp] lemma AdjunctionSpace.homotopyEquivOfHomotopy_toFun_inl (hS : IsClosed S) (hd : HomotopyExtensionDeformationRetraction D S)
    {f₀ f₁ : C(S, K)} (G : f₀.Homotopy f₁) (k : K) :
    (AdjunctionSpace.homotopyEquivOfHomotopy hS hd G).toFun (inl S f₀ k) = inl S f₁ k := rfl

@[simp] lemma AdjunctionSpace.homotopyEquivOfHomotopy_invFun_inl (hS : IsClosed S) (hd : HomotopyExtensionDeformationRetraction D S)
    {f₀ f₁ : C(S, K)} (G : f₀.Homotopy f₁) (k : K) :
    (AdjunctionSpace.homotopyEquivOfHomotopy hS hd G).invFun (inl S f₁ k) = inl S f₀ k := rfl

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev UnitClosedBall (E : Type*) [NormedAddCommGroup E] : Type _ := (closedBall (0 : E) 1 : Set E)

def unitBallBoundary (E : Type*) [NormedAddCommGroup E] : Set (UnitClosedBall E) := Subtype.val ⁻¹' sphere (0 : E) 1

omit [NormedSpace ℝ E] in
lemma mem_unitBallBoundary_iff (x : UnitClosedBall E) : x ∈ unitBallBoundary E ↔ ‖(x : E)‖ = 1 := by simp [unitBallBoundary]

def unitBallProdIntervalRetraction : C(UnitClosedBall E × I, UnitClosedBall E × I) where
  toFun p := (⟨(diskProdIntervalRetraction ((p.1 : E), (p.2 : ℝ))).1, diskProdIntervalRetraction_fst_mem p.1.2 p.2.2⟩,
    ⟨(diskProdIntervalRetraction ((p.1 : E), (p.2 : ℝ))).2, diskProdIntervalRetraction_snd_mem p.1.2 p.2.2⟩)
  continuous_toFun := by
    have h : Continuous (fun p : UnitClosedBall E × I => diskProdIntervalRetraction ((p.1 : E), (p.2 : ℝ))) :=
      continuousOn_diskProdIntervalRetraction.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
    exact ((continuous_fst.comp h).subtype_mk _).prodMk ((continuous_snd.comp h).subtype_mk _)

lemma unitBallProdIntervalRetraction_mem (p : UnitClosedBall E × I) : unitBallProdIntervalRetraction p ∈ baseUnionCylinder (UnitClosedBall E) (unitBallBoundary E) := by
  rcases diskProdIntervalRetraction_mem p.1.2 p.2.2 with ⟨-, h⟩ | ⟨h, -⟩
  · left; exact Subtype.ext h
  · right; exact h

lemma unitBallProdIntervalRetraction_of_mem (p : UnitClosedBall E × I) (hp : p ∈ baseUnionCylinder (UnitClosedBall E) (unitBallBoundary E)) : unitBallProdIntervalRetraction p = p := by
  have : diskProdIntervalRetraction ((p.1 : E), (p.2 : ℝ)) = ((p.1 : E), (p.2 : ℝ)) := by
    apply diskProdIntervalRetraction_of_mem
    rcases hp with h | h
    · left; exact ⟨p.1.2, by rw [h]; rfl⟩
    · right; exact ⟨h, p.2.2⟩
  ext <;> simp [unitBallProdIntervalRetraction, this]

def unitBallRetractionHomotopy : (ContinuousMap.id (UnitClosedBall E × I)).HomotopyRel unitBallProdIntervalRetraction (baseUnionCylinder (UnitClosedBall E) (unitBallBoundary E)) where
  toFun q := (⟨(1 - (q.1 : ℝ)) • (q.2.1 : E) + (q.1 : ℝ) • ((unitBallProdIntervalRetraction q.2).1 : E), by
      have h1 := q.2.1.2; have h2 := (unitBallProdIntervalRetraction q.2).1.2
      rw [mem_closedBall_zero_iff] at h1 h2 ⊢
      calc ‖(1 - (q.1 : ℝ)) • (q.2.1 : E) + (q.1 : ℝ) • ((unitBallProdIntervalRetraction q.2).1 : E)‖
          ≤ ‖(1 - (q.1 : ℝ)) • (q.2.1 : E)‖ + ‖(q.1 : ℝ) • ((unitBallProdIntervalRetraction q.2).1 : E)‖ := norm_add_le _ _
        _ = (1 - (q.1 : ℝ)) * ‖(q.2.1 : E)‖ + (q.1 : ℝ) * ‖((unitBallProdIntervalRetraction q.2).1 : E)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [q.1.2.2]), Real.norm_of_nonneg q.1.2.1]
        _ ≤ (1 - (q.1 : ℝ)) * 1 + (q.1 : ℝ) * 1 := by
          gcongr
          · linarith [q.1.2.2]
          · exact q.1.2.1
        _ = 1 := by ring⟩,
    ⟨(1 - (q.1 : ℝ)) * (q.2.2 : ℝ) + (q.1 : ℝ) * ((unitBallProdIntervalRetraction q.2).2 : ℝ), by
      have h1 := q.2.2.2; have h2 := (unitBallProdIntervalRetraction q.2).2.2; have h3 := q.1.2
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]⟩)
  continuous_toFun := by
    have hR : Continuous (fun q : I × (UnitClosedBall E × I) => unitBallProdIntervalRetraction q.2) :=
      unitBallProdIntervalRetraction.continuous.comp continuous_snd
    have h1 : Continuous (fun q : I × (UnitClosedBall E × I) => ((unitBallProdIntervalRetraction q.2).1 : E)) :=
      continuous_subtype_val.comp (continuous_fst.comp hR)
    have h2 : Continuous (fun q : I × (UnitClosedBall E × I) => ((unitBallProdIntervalRetraction q.2).2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp hR)
    have ht : Continuous (fun q : I × (UnitClosedBall E × I) => (q.1 : ℝ)) := by fun_prop
    apply Continuous.prodMk
    · exact (((continuous_const.sub ht).smul (by fun_prop)).add (ht.smul h1)).subtype_mk _
    · exact (((continuous_const.sub ht).mul (by fun_prop)).add (ht.mul h2)).subtype_mk _
  map_zero_left p := by ext <;> simp
  map_one_left p := by ext <;> simp
  prop' t p hp := by
    have h := unitBallProdIntervalRetraction_of_mem p hp
    ext
    · simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, h, ← add_smul, sub_add_cancel, one_smul]
    · simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, h]; ring

def unitBallHomotopyExtensionData : HomotopyExtensionDeformationRetraction (UnitClosedBall E) (unitBallBoundary E) where
  deformationRetraction := unitBallProdIntervalRetraction
  deformationRetraction_mem := unitBallProdIntervalRetraction_mem
  retraction_of_mem := unitBallProdIntervalRetraction_of_mem
  homotopy := unitBallRetractionHomotopy

end

section

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
  {S : Set D} (hS : IsClosed S) (hd : HomotopyExtensionDeformationRetraction D S)

def AdjunctionSpace.push (φ : C(S, X)) (f : C(X, Y)) : C(AdjunctionSpace S φ, AdjunctionSpace S (f.comp φ)) :=
  lift S φ ((inl S (f.comp φ)).comp f) (inr S (f.comp φ)) (fun s => inr_coe S (f.comp φ) s)

@[simp] lemma AdjunctionSpace.push_inl (φ : C(S, X)) (f : C(X, Y)) (x : X) :
    AdjunctionSpace.push φ f (inl S φ x) = inl S _ (f x) := rfl
@[simp] lemma AdjunctionSpace.push_inr (φ : C(S, X)) (f : C(X, Y)) (d : D) :
    AdjunctionSpace.push φ f (inr S φ d) = inr S _ d := rfl

variable (φ : C(S, X)) (f : C(X, Y)) (g : C(Y, X)) (h : (g.comp f).Homotopy (ContinuousMap.id X))

def pushCylinder : C(S × I, X) := ⟨fun p => h (σ p.2, φ p.1), by fun_prop⟩

@[simp] lemma pushCylinder_apply (p : S × I) : pushCylinder φ f g h p = h (σ p.2, φ p.1) := rfl

lemma attachingMapAtZero_pushCylinder (s : S) : attachingMapAtZero (pushCylinder φ f g h) s = φ s := by
  simp [unitInterval.symm_zero]

def pushCylinderTimeZeroHomeomorph : AdjunctionSpace S φ ≃ₜ AdjunctionSpace S (attachingMapAtZero (pushCylinder φ f g h)) :=
  AdjunctionSpace.congrOfEq (fun s => (attachingMapAtZero_pushCylinder φ f g h s).symm)

@[simp] lemma pushCylinderTimeZeroHomeomorph_inl (x : X) : pushCylinderTimeZeroHomeomorph φ f g h (inl S φ x) = inl S _ x := rfl
@[simp] lemma pushCylinderTimeZeroHomeomorph_inr (d : D) : pushCylinderTimeZeroHomeomorph φ f g h (inr S φ d) = inr S _ d := rfl

def pushTimeOneInclusion : C(AdjunctionSpace S (f.comp φ), HomotopyAdjunctionSpace (pushCylinder φ f g h)) :=
  lift S (f.comp φ) ((inl _ _).comp g) ((inr _ _).comp ⟨fun d => (d, (1 : I)), by fun_prop⟩) (fun s => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [inr_of_mem (cylinderSet S) (cylinderMap (pushCylinder φ f g h)) (show ((s : D), (1 : I)) ∈ cylinderSet S from s.2)]
    congr 1
    simp [unitInterval.symm_one])

@[simp] lemma pushTimeOneInclusion_inl (y : Y) : pushTimeOneInclusion φ f g h (inl S _ y) = inl _ _ (g y) := rfl
@[simp] lemma pushTimeOneInclusion_inr (d : D) : pushTimeOneInclusion φ f g h (inr S _ d) = inr _ _ (d, 1) := rfl

def pushInclusionHomotopy : ((adjunctionToHomotopyAdjunction (pushCylinder φ f g h)).comp (pushCylinderTimeZeroHomeomorph φ f g h : C(_, _))).Homotopy
    ((pushTimeOneInclusion φ f g h).comp (AdjunctionSpace.push φ f)) where
  toFun q := lift S φ (⟨fun x => inl (cylinderSet S) (cylinderMap (pushCylinder φ f g h)) (h (σ q.1, x)), by fun_prop⟩)
      ((inr _ _).comp ⟨fun d => (d, q.1), by fun_prop⟩)
      (fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        exact inr_of_mem (cylinderSet S) (cylinderMap (pushCylinder φ f g h)) (show ((s : D), q.1) ∈ cylinderSet S from s.2))
      q.2
  continuous_toFun := by
    apply (isQuotientMap_mk S φ).continuous_lift_prod_right
    have hcont : Continuous ((Sum.elim
        (fun q : I × X => inl (cylinderSet S) (cylinderMap (pushCylinder φ f g h)) (h (σ q.1, q.2)))
        (fun q : I × D => inr (cylinderSet S) (cylinderMap (pushCylinder φ f g h)) (q.2, q.1))) ∘
        (Homeomorph.prodSumDistrib (X := I) (Y := X) (Z := D))) :=
      (Continuous.sumElim (by fun_prop) (by fun_prop)).comp (Homeomorph.continuous _)
    convert hcont using 1
    funext p; rcases p with ⟨t, x | d⟩ <;> rfl
  map_zero_left w := by
    induction w using AdjunctionSpace.ind with
    | hl x => simp [unitInterval.symm_zero]
    | hr d => rfl
  map_one_left w := by
    induction w using AdjunctionSpace.ind with
    | hl x =>
      simp only [lift_inl, ContinuousMap.coe_mk, unitInterval.symm_one, ContinuousMap.Homotopy.apply_zero,
        ContinuousMap.comp_apply, AdjunctionSpace.push_inl, pushTimeOneInclusion_inl]
    | hr d => rfl

def pushLeftHomotopyInverse : C(AdjunctionSpace S (f.comp φ), AdjunctionSpace S φ) :=
  ((pushCylinderTimeZeroHomeomorph φ f g h).symm : C(_, _)).comp ((homotopyAdjunctionToAdjunction hS hd (pushCylinder φ f g h)).comp (pushTimeOneInclusion φ f g h))

lemma pushLeftHomotopyInverse_comp_push_homotopic_id :
    ((pushLeftHomotopyInverse hS hd φ f g h).comp (AdjunctionSpace.push φ f)).Homotopic (ContinuousMap.id _) := by
  let R := pushCylinder φ f g h
  let e := pushCylinderTimeZeroHomeomorph φ f g h
  let es : C(AdjunctionSpace S (attachingMapAtZero (pushCylinder φ f g h)), AdjunctionSpace S φ) := (pushCylinderTimeZeroHomeomorph φ f g h).symm
  have H1 : ((pushTimeOneInclusion φ f g h).comp (AdjunctionSpace.push φ f)).Homotopic ((adjunctionToHomotopyAdjunction R).comp (e : C(_, _))) :=
    ⟨(pushInclusionHomotopy φ f g h).symm⟩
  have H2 := (ContinuousMap.Homotopic.refl (es.comp (homotopyAdjunctionToAdjunction hS hd R))).comp H1
  have h3 : (es.comp (homotopyAdjunctionToAdjunction hS hd R)).comp ((adjunctionToHomotopyAdjunction R).comp (e : C(_, _))) = ContinuousMap.id _ := by
    ext w
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, ContinuousMap.coe_coe, es]
    have := DFunLike.congr_fun (homotopyAdjunctionToAdjunction_comp_adjunctionToHomotopyAdjunction hS hd R) (e w)
    rw [ContinuousMap.comp_apply, ContinuousMap.id_apply] at this
    rw [this]
    exact (pushCylinderTimeZeroHomeomorph φ f g h).symm_apply_apply w
  rw [h3] at H2
  exact H2

end

section

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

def homotopyEquivOfHomotopic (E : ContinuousMap.HomotopyEquiv A B) (F : C(A, B))
    (hF : F.Homotopic E.toFun) : ContinuousMap.HomotopyEquiv A B where
  toFun := F
  invFun := E.invFun
  left_inv := ((ContinuousMap.Homotopic.refl E.invFun).comp hF).trans E.left_inv
  right_inv := (hF.comp (ContinuousMap.Homotopic.refl E.invFun)).trans E.right_inv

def homotopyEquivOfLeftRightInv (F : C(A, B)) (L R : C(B, A)) (hL : (L.comp F).Homotopic (ContinuousMap.id A))
    (hR : (F.comp R).Homotopic (ContinuousMap.id B)) : ContinuousMap.HomotopyEquiv A B where
  toFun := F
  invFun := R
  left_inv := by
    have h1 : (R.comp F).Homotopic ((L.comp F).comp (R.comp F)) := by
      have := hL.symm.comp (ContinuousMap.Homotopic.refl (R.comp F))
      simpa using this
    have h2 : ((L.comp F).comp (R.comp F)).Homotopic (L.comp F) := by
      have := (ContinuousMap.Homotopic.refl L).comp (hR.comp (ContinuousMap.Homotopic.refl F))
      simpa [ContinuousMap.comp_assoc] using this
    exact (h1.trans h2).trans hL
  right_inv := hR

end

section

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
  {S : Set D} (hS : IsClosed S) (hd : HomotopyExtensionDeformationRetraction D S)

def AdjunctionSpace.pushHomotopyEquivOfHomotopic (φ : C(S, X)) (u : C(X, X))
    (hu : ((ContinuousMap.id X).comp u).Homotopy (ContinuousMap.id X)) :
    ContinuousMap.HomotopyEquiv (AdjunctionSpace S φ) (AdjunctionSpace S (u.comp φ)) := by
  let R := pushCylinder φ u (ContinuousMap.id X) hu
  have hJ0 : ∀ s, (u.comp φ) s = attachingMapAtZero (reverseCylinderMap R) s := fun s => by
    simp [R, reverseCylinderMap]
  let e'' := AdjunctionSpace.congrOfEq hJ0
  let Jh : ContinuousMap.HomotopyEquiv (AdjunctionSpace S (u.comp φ)) (HomotopyAdjunctionSpace R) :=
    (e''.toHomotopyEquiv.trans (homotopyEquivDoubleMapping hS hd (reverseCylinderMap R))).trans
      (doubleMappingReverseHomeomorph R).symm.toHomotopyEquiv
  have hJ : pushTimeOneInclusion φ u (ContinuousMap.id X) hu = Jh.toFun := by
    apply hom_ext
    · rfl
    · ext d
      show inr (cylinderSet S) (cylinderMap R) (d, 1) = (doubleMappingReverseHomeomorph R).symm (inr (cylinderSet S) (cylinderMap (reverseCylinderMap R)) (d, 0))
      show _ = inr (cylinderSet S) (cylinderMap R) ((timeReverse D).symm (d, 0))
      congr 1
      ext <;> simp [timeReverse, unitInterval.symm_zero]
  let Th : ContinuousMap.HomotopyEquiv (AdjunctionSpace S φ) (HomotopyAdjunctionSpace R) :=
    (pushCylinderTimeZeroHomeomorph φ u (ContinuousMap.id X) hu).toHomotopyEquiv.trans (homotopyEquivDoubleMapping hS hd R)
  have H1 : ((pushTimeOneInclusion φ u (ContinuousMap.id X) hu).comp (AdjunctionSpace.push φ u)).Homotopic Th.toFun :=
    ⟨(pushInclusionHomotopy φ u (ContinuousMap.id X) hu).symm⟩
  refine homotopyEquivOfHomotopic (Th.trans Jh.symm) (AdjunctionSpace.push φ u) ?_
  have h1 : (AdjunctionSpace.push φ u).Homotopic ((Jh.invFun.comp Jh.toFun).comp (AdjunctionSpace.push φ u)) := by
    have := Jh.left_inv.symm.comp (ContinuousMap.Homotopic.refl (AdjunctionSpace.push φ u))
    simpa using this
  have h2 : ((Jh.invFun.comp Jh.toFun).comp (AdjunctionSpace.push φ u)).Homotopic (Jh.invFun.comp Th.toFun) := by
    rw [ContinuousMap.comp_assoc, ← hJ]
    exact (ContinuousMap.Homotopic.refl _).comp H1
  exact h1.trans h2

def AdjunctionSpace.homotopyEquivPush (φ : C(S, X)) (f : C(X, Y)) (g : C(Y, X))
    (h : (g.comp f).Homotopy (ContinuousMap.id X)) (k : (f.comp g).Homotopy (ContinuousMap.id Y)) :
    ContinuousMap.HomotopyEquiv (AdjunctionSpace S φ) (AdjunctionSpace S (f.comp φ)) := by
  let F := AdjunctionSpace.push φ f
  let L := pushLeftHomotopyInverse hS hd φ f g h
  have hL : (L.comp F).Homotopic (ContinuousMap.id _) := pushLeftHomotopyInverse_comp_push_homotopic_id hS hd φ f g h
  let G := AdjunctionSpace.push (f.comp φ) g
  let M' := pushLeftHomotopyInverse hS hd (f.comp φ) g f k
  have hM : (M'.comp G).Homotopic (ContinuousMap.id _) := pushLeftHomotopyInverse_comp_push_homotopic_id hS hd (f.comp φ) g f k
  let P : ContinuousMap.HomotopyEquiv (AdjunctionSpace S φ) (AdjunctionSpace S ((g.comp f).comp φ)) :=
    AdjunctionSpace.pushHomotopyEquivOfHomotopic hS hd φ (g.comp f) h
  have hGF : G.comp F = P.toFun := by
    apply hom_ext <;> rfl
  let N := P.invFun
  refine homotopyEquivOfLeftRightInv F L (N.comp G) hL ?_
  have h1 : (F.comp (N.comp G)).Homotopic ((M'.comp G).comp (F.comp (N.comp G))) := by
    have := hM.symm.comp (ContinuousMap.Homotopic.refl (F.comp (N.comp G)))
    simpa using this
  have h2 : ((M'.comp G).comp (F.comp (N.comp G))) = (M'.comp (P.toFun.comp N)).comp G := by
    rw [← hGF]; rfl
  have h3 : ((M'.comp (P.toFun.comp N)).comp G).Homotopic ((M'.comp (ContinuousMap.id _)).comp G) :=
    ((ContinuousMap.Homotopic.refl M').comp P.right_inv).comp (ContinuousMap.Homotopic.refl G)
  have h4 : ((M'.comp (ContinuousMap.id _)).comp G) = M'.comp G := rfl
  rw [h2] at h1
  rw [h4] at h3
  exact (h1.trans h3).trans hM

@[simp] lemma AdjunctionSpace.homotopyEquivPush_toFun (φ : C(S, X)) (f : C(X, Y)) (g : C(Y, X)) (h k) :
    (AdjunctionSpace.homotopyEquivPush hS hd φ f g h k).toFun = AdjunctionSpace.push φ f := rfl

def AdjunctionSpace.homotopyEquivOfHomotopyEquiv (φ : C(S, X)) (E : ContinuousMap.HomotopyEquiv X Y) :
    ContinuousMap.HomotopyEquiv (AdjunctionSpace S φ) (AdjunctionSpace S (E.toFun.comp φ)) :=
  AdjunctionSpace.homotopyEquivPush hS hd φ E.toFun E.invFun E.left_inv.some E.right_inv.some

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
