import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.AdmissibleSubdivision
import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.InclusionHomomorphisms
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
set_option backward.isDefEq.respectTransparency false

noncomputable section

open unitInterval Set CategoryTheory
open scoped Classical

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

universe u v w
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

structure OpenCoverWithCommonSet (X : Type u) [TopologicalSpace X] (ι : Type v) where
  openSet : ι → Set X
  commonSet : Set X
  basepoint : X
  isOpen_openSet : ∀ i, IsOpen (openSet i)
  iUnion_openSet_eq_univ : ⋃ i, openSet i = univ
  commonSet_subset_openSet : ∀ i, commonSet ⊆ openSet i
  inter_subset_commonSet : ∀ i j, i ≠ j → openSet i ∩ openSet j ⊆ commonSet
  isPathConnected_commonSet : IsPathConnected commonSet
  isPathConnected_openSet : ∀ i, IsPathConnected (openSet i)
  basepoint_mem_commonSet : basepoint ∈ commonSet

namespace OpenCoverWithCommonSet

variable (D : OpenCoverWithCommonSet X ι)

lemma exists_mem_openSet (x : X) : ∃ i, x ∈ D.openSet i := mem_iUnion.mp (D.iUnion_openSet_eq_univ ▸ mem_univ x)

lemma basepoint_mem_openSet (i : ι) : D.basepoint ∈ D.openSet i := D.commonSet_subset_openSet i D.basepoint_mem_commonSet

lemma nonempty_index (D : OpenCoverWithCommonSet X ι) : Nonempty ι := ⟨(D.exists_mem_openSet D.basepoint).choose⟩

lemma eq_of_mem_openSet_of_not_mem_commonSet {x : X} {i j : ι} (hi : x ∈ D.openSet i) (hj : x ∈ D.openSet j)
    (hx : x ∉ D.commonSet) : i = j := by
  by_contra h
  exact hx (D.inter_subset_commonSet i j h ⟨hi, hj⟩)

def basePath (x : X) : Path D.basepoint x :=
  if hx : x = D.basepoint then (Path.refl D.basepoint).cast rfl hx
  else if hC : x ∈ D.commonSet then (D.isPathConnected_commonSet.joinedIn _ D.basepoint_mem_commonSet _ hC).somePath
  else ((D.isPathConnected_openSet _).joinedIn _ (D.basepoint_mem_openSet _) _ (D.exists_mem_openSet x).choose_spec).somePath

lemma basePath_basepoint : D.basePath D.basepoint = Path.refl D.basepoint := by
  rw [basePath, dif_pos rfl]; rfl

lemma basePath_mem_commonSet {x : X} (hx : x ∈ D.commonSet) (t : I) : D.basePath x t ∈ D.commonSet := by
  unfold basePath
  split
  · next h => subst h; exact D.basepoint_mem_commonSet
  · try simp only [dif_pos hx]
    exact JoinedIn.somePath_mem _ t

lemma basePath_mem_openSet {x : X} {i : ι} (hx : x ∈ D.openSet i) (t : I) : D.basePath x t ∈ D.openSet i := by
  unfold basePath
  split
  · next h => subst h; exact D.basepoint_mem_openSet i
  · split
    · exact D.commonSet_subset_openSet i (JoinedIn.somePath_mem _ t)
    · next h hC =>
      have := D.eq_of_mem_openSet_of_not_mem_commonSet (D.exists_mem_openSet x).choose_spec hx hC
      rw [← this]
      exact JoinedIn.somePath_mem _ t

def basedLoop {a b : X} (γ : Path a b) : Path D.basepoint D.basepoint :=
  (D.basePath a).trans (γ.trans (D.basePath b).symm)

lemma source_mem_and_target_mem_of_forall_mem {a b : X} {γ : Path a b} {S : Set X} (h : ∀ t, γ t ∈ S) :
    a ∈ S ∧ b ∈ S := ⟨γ.source ▸ h 0, γ.target ▸ h 1⟩

lemma basedLoop_mem_openSet {a b : X} {γ : Path a b} {i : ι} (h : ∀ t, γ t ∈ D.openSet i) (t : I) :
    D.basedLoop γ t ∈ D.openSet i := by
  obtain ⟨ha, hb⟩ := source_mem_and_target_mem_of_forall_mem h
  have : D.basedLoop γ t ∈ range (D.basedLoop γ) := mem_range_self t
  unfold basedLoop at this ⊢
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
  exacts [D.basePath_mem_openSet ha s, h s, D.basePath_mem_openSet hb s]

lemma basedLoop_mem_commonSet {a b : X} {γ : Path a b} (h : ∀ t, γ t ∈ D.commonSet) (t : I) :
    D.basedLoop γ t ∈ D.commonSet := by
  obtain ⟨ha, hb⟩ := source_mem_and_target_mem_of_forall_mem h
  have : D.basedLoop γ t ∈ range (D.basedLoop γ) := mem_range_self t
  unfold basedLoop at this ⊢
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
  exacts [D.basePath_mem_commonSet ha s, h s, D.basePath_mem_commonSet hb s]

lemma codRestrict_basedLoop {a b : X} (γ : Path a b) {i : ι} (h : ∀ t, γ t ∈ D.openSet i) :
    (D.basedLoop γ).codRestrict (D.basepoint_mem_openSet i) (D.basepoint_mem_openSet i) (D.basedLoop_mem_openSet h) =
      ((D.basePath a).codRestrict (D.basepoint_mem_openSet i) (source_mem_and_target_mem_of_forall_mem h).1 (D.basePath_mem_openSet (source_mem_and_target_mem_of_forall_mem h).1)).trans
        ((γ.codRestrict (source_mem_and_target_mem_of_forall_mem h).1 (source_mem_and_target_mem_of_forall_mem h).2 h).trans
          ((D.basePath b).codRestrict (D.basepoint_mem_openSet i) (source_mem_and_target_mem_of_forall_mem h).2
            (D.basePath_mem_openSet (source_mem_and_target_mem_of_forall_mem h).2)).symm) :=
  Path.eq_of_map_val_eq (by
    simp only [Path.map_codRestrict, Path.map_trans]; rfl)

end OpenCoverWithCommonSet

namespace OpenCoverWithCommonSet

variable (D : OpenCoverWithCommonSet X ι) {K : Type w} [Group K]
variable (f : ∀ i, FundamentalGroup (D.openSet i) ⟨D.basepoint, D.basepoint_mem_openSet i⟩ →* K)

def basedLoopClass (i : ι) {a b : X} (γ : Path a b) (h : ∀ t, γ t ∈ D.openSet i) :
    FundamentalGroup (D.openSet i) ⟨D.basepoint, D.basepoint_mem_openSet i⟩ :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((D.basedLoop γ).codRestrict (D.basepoint_mem_openSet i) (D.basepoint_mem_openSet i) (D.basedLoop_mem_openSet h)))

def localValue (i : ι) {a b : X} (γ : Path a b) : Kᵐᵒᵖ :=
  if h : ∀ t, γ t ∈ D.openSet i then MulOpposite.op (f i (D.basedLoopClass i γ h)) else 1

lemma localValue_eq (i : ι) {a b : X} (γ : Path a b) (h : ∀ t, γ t ∈ D.openSet i) :
    D.localValue f i γ = MulOpposite.op (f i (D.basedLoopClass i γ h)) := by
  rw [localValue, dif_pos h]

lemma localValue_cast (i : ι) {a₁ b₁ a₂ b₂ : X} (γ : Path a₁ b₁) (ha : a₂ = a₁) (hb : b₂ = b₁) :
    D.localValue f i (γ.cast ha hb) = D.localValue f i γ := by
  subst ha hb; rfl

def pathOfContinuousMap (γ : C(I, X)) : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩

lemma pathOfContinuousMap_coe {a b : X} (γ : Path a b) :
    pathOfContinuousMap (γ : C(I, X)) = γ.cast γ.source γ.target := by
  ext; rfl

def localValueOfContinuousMap (i : ι) (γ : C(I, X)) : Kᵐᵒᵖ := D.localValue f i (pathOfContinuousMap γ)

lemma localValueOfContinuousMap_coe (i : ι) {a b : X} (γ : Path a b) : D.localValueOfContinuousMap f i γ = D.localValue f i γ := by
  rw [localValueOfContinuousMap, pathOfContinuousMap_coe]
  exact D.localValue_cast f i γ _ _

lemma basedLoopClass_eq_of_homotopy (i : ι) {a b : X} {γ₀ γ₁ : Path a b} (F : γ₀.Homotopy γ₁)
    (hF : ∀ p, F p ∈ D.openSet i) (h₀ : ∀ t, γ₀ t ∈ D.openSet i) (h₁ : ∀ t, γ₁ t ∈ D.openSet i) :
    D.basedLoopClass i γ₀ h₀ = D.basedLoopClass i γ₁ h₁ := by
  unfold basedLoopClass
  rw [D.codRestrict_basedLoop γ₀ h₀, D.codRestrict_basedLoop γ₁ h₁]
  exact congrArg _ (Quotient.sound
    ((Path.Homotopic.refl _).hcomp (Path.Homotopic.hcomp ⟨F.codRestrict _ _ h₀ h₁ hF⟩ (Path.Homotopic.refl _))))

lemma basedLoopClass_trans (i : ι) {a b c : X} (γ : Path a b) (γ' : Path b c) (h : ∀ t, γ t ∈ D.openSet i)
    (h' : ∀ t, γ' t ∈ D.openSet i) (hh : ∀ t, (γ.trans γ') t ∈ D.openSet i) :
    D.basedLoopClass i (γ.trans γ') hh = D.basedLoopClass i γ' h' * D.basedLoopClass i γ h := by
  unfold basedLoopClass
  show (Path.Homotopic.Quotient.mk _ :
      Path.Homotopic.Quotient (⟨D.basepoint, D.basepoint_mem_openSet i⟩ : D.openSet i) ⟨D.basepoint, D.basepoint_mem_openSet i⟩) =
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _)
  rw [D.codRestrict_basedLoop _ hh, D.codRestrict_basedLoop γ h, D.codRestrict_basedLoop γ' h',
    Path.codRestrict_trans γ γ' _ (source_mem_and_target_mem_of_forall_mem h).2 _ hh h h']
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  grind

variable (k : FundamentalGroup D.commonSet ⟨D.basepoint, D.basepoint_mem_commonSet⟩ →* K)
  (hf : ∀ i, (f i).comp (intersectionToMemberHom D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet i) = k)

include hf in
lemma apply_basedLoopClass_of_mem_commonSet (i : ι) {a b : X} (γ : Path a b) (h : ∀ t, γ t ∈ D.openSet i)
    (hC : ∀ t, γ t ∈ D.commonSet) :
    f i (D.basedLoopClass i γ h) = k (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((D.basedLoop γ).codRestrict D.basepoint_mem_commonSet D.basepoint_mem_commonSet (D.basedLoop_mem_commonSet hC)))) := by
  rw [← hf i, MonoidHom.comp_apply]
  congr 1

include hf in
lemma apply_basedLoopClass_congr_index {i j : ι} {a b : X} (γ : Path a b) (hi : ∀ t, γ t ∈ D.openSet i)
    (hj : ∀ t, γ t ∈ D.openSet j) : f i (D.basedLoopClass i γ hi) = f j (D.basedLoopClass j γ hj) := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hC : ∀ t, γ t ∈ D.commonSet := fun t => D.inter_subset_commonSet i j hij ⟨hi t, hj t⟩
    rw [D.apply_basedLoopClass_of_mem_commonSet f k hf i γ hi hC, D.apply_basedLoopClass_of_mem_commonSet f k hf j γ hj hC]

def localSystemOfHoms : CompatiblePathFunctions D.openSet Kᵐᵒᵖ where
  valueOnCover := D.localValueOfContinuousMap f
  pathValue_eq_of_homotopy i a b γ₀ γ₁ F hF := by
    rw [localValueOfContinuousMap_coe, localValueOfContinuousMap_coe, D.localValue_eq f i γ₀ (F.mem_left hF), D.localValue_eq f i γ₁ (F.mem_right hF),
      D.basedLoopClass_eq_of_homotopy i F hF]
  pathValue_trans i a b c γ γ' h h' := by
    have hh : ∀ t, (γ.trans γ') t ∈ D.openSet i := by
      intro t
      have : (γ.trans γ') t ∈ range (γ.trans γ') := mem_range_self t
      rw [Path.trans_range] at this
      rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> exact hs ▸ (by simp [h, h'])
    rw [localValueOfContinuousMap_coe, localValueOfContinuousMap_coe, localValueOfContinuousMap_coe, D.localValue_eq f i _ hh, D.localValue_eq f i γ h, D.localValue_eq f i γ' h',
      ← MulOpposite.op_mul, ← map_mul, D.basedLoopClass_trans i γ γ' h h' hh]
  pathValue_eq_of_mem_inter i j a b γ hi hj := by
    rw [localValueOfContinuousMap_coe, localValueOfContinuousMap_coe, D.localValue_eq f i γ hi, D.localValue_eq f j γ hj, D.apply_basedLoopClass_congr_index f k hf γ hi hj]

end OpenCoverWithCommonSet

namespace OpenCoverWithCommonSet

variable (D : OpenCoverWithCommonSet X ι) {K : Type w} [Group K]
variable (f : ∀ i, FundamentalGroup (D.openSet i) ⟨D.basepoint, D.basepoint_mem_openSet i⟩ →* K)
  (k : FundamentalGroup D.commonSet ⟨D.basepoint, D.basepoint_mem_commonSet⟩ →* K)
  (hf : ∀ i, (f i).comp (intersectionToMemberHom D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet i) = k)

lemma extend_localSystemOfHoms_refl : (D.localSystemOfHoms f k hf).extend (Path.refl D.basepoint) = 1 := by
  obtain ⟨i⟩ := D.nonempty_index
  rw [(D.localSystemOfHoms f k hf).extend_eq_pathValue_of_forall_mem D.iUnion_openSet_eq_univ (Path.refl D.basepoint) (i := i) (fun _ => D.basepoint_mem_openSet i)]
  exact (D.localSystemOfHoms f k hf).pathValue_refl i (D.basepoint_mem_openSet i)

def lift : FundamentalGroup X D.basepoint →* K where
  toFun g := Quotient.lift (fun γ : Path D.basepoint D.basepoint => MulOpposite.unop ((D.localSystemOfHoms f k hf).extend γ))
    (fun γ₀ γ₁ (h : γ₀.Homotopic γ₁) => by
      beta_reduce
      rw [((D.localSystemOfHoms f k hf).extend_spec D.iUnion_openSet_eq_univ D.isOpen_openSet).1 h]) (FundamentalGroup.toPath g)
  map_one' := by
    show MulOpposite.unop ((D.localSystemOfHoms f k hf).extend (Path.refl D.basepoint)) = 1
    rw [extend_localSystemOfHoms_refl]; rfl
  map_mul' g₁ g₂ := by
    induction g₁ using Quotient.inductionOn with | h γ₁ =>
    induction g₂ using Quotient.inductionOn with | h γ₂ =>
    show MulOpposite.unop ((D.localSystemOfHoms f k hf).extend (γ₂.trans γ₁)) =
      MulOpposite.unop ((D.localSystemOfHoms f k hf).extend γ₁) * MulOpposite.unop ((D.localSystemOfHoms f k hf).extend γ₂)
    rw [((D.localSystemOfHoms f k hf).extend_spec D.iUnion_openSet_eq_univ D.isOpen_openSet).2.1 γ₂ γ₁, MulOpposite.unop_mul]

lemma lift_fromPath (γ : Path D.basepoint D.basepoint) :
    D.lift f k hf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      MulOpposite.unop ((D.localSystemOfHoms f k hf).extend γ) := rfl

lemma localSystemOfHoms_pathValue_eq (i : ι) {a b : X} (γ : Path a b) (h : ∀ t, γ t ∈ D.openSet i) :
    (D.localSystemOfHoms f k hf).valueOnCover i γ = MulOpposite.op (f i (D.basedLoopClass i γ h)) := by
  change D.localValueOfContinuousMap f i γ = _
  rw [localValueOfContinuousMap_coe, localValue_eq]

lemma extend_localSystemOfHoms_of_mem (i : ι) {a b : X} (γ : Path a b) (h : ∀ t, γ t ∈ D.openSet i) :
    (D.localSystemOfHoms f k hf).extend γ = MulOpposite.op (f i (D.basedLoopClass i γ h)) := by
  rw [(D.localSystemOfHoms f k hf).extend_eq_pathValue_of_forall_mem D.iUnion_openSet_eq_univ γ h, localSystemOfHoms_pathValue_eq]

lemma basedLoopClass_map_subtypeVal (i : ι) (α : Path (⟨D.basepoint, D.basepoint_mem_openSet i⟩ : D.openSet i) ⟨D.basepoint, D.basepoint_mem_openSet i⟩) :
    D.basedLoopClass i (α.map continuous_subtype_val) (fun t => (α t).2) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) := by
  unfold basedLoopClass
  rw [D.codRestrict_basedLoop _ (fun t => (α t).2), Path.codRestrict_map_val,
    Path.codRestrict_congr D.basePath_basepoint _ _ _ (fun _ => D.basepoint_mem_openSet i), Path.codRestrict_refl, Path.refl_symm]
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl]
  simp

lemma lift_comp_fundamentalGroupSubtypeVal (i : ι) :
    (D.lift f k hf).comp (fundamentalGroupSubtypeVal (D.openSet i) D.basepoint (D.basepoint_mem_openSet i)) = f i := by
  ext g
  induction g using Quotient.inductionOn with | h α =>
  change D.lift f k hf (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (α.map continuous_subtype_val))) = _
  rw [lift_fromPath, D.extend_localSystemOfHoms_of_mem f k hf i _ (fun t => (α t).2), MulOpposite.unop_op,
    basedLoopClass_map_subtypeVal]
  rfl

lemma lift_comp_fundamentalGroupSubtypeVal_commonSet :
    (D.lift f k hf).comp (fundamentalGroupSubtypeVal D.commonSet D.basepoint D.basepoint_mem_commonSet) = k := by
  obtain ⟨i⟩ := D.nonempty_index
  rw [← fundamentalGroupSubtypeVal_comp_fundamentalGroupInclusion (D.commonSet_subset_openSet i) D.basepoint D.basepoint_mem_commonSet, ← MonoidHom.comp_assoc,
    lift_comp_fundamentalGroupSubtypeVal]
  exact hf i

lemma comp_lift {K' : Type*} [Group K'] (φ : K →* K') :
    φ.comp (D.lift f k hf) = D.lift (fun i => φ.comp (f i)) (φ.comp k)
      (fun i => by rw [MonoidHom.comp_assoc, hf i]) := by
  ext g
  induction g using Quotient.inductionOn with | h γ =>
  change φ (D.lift f k hf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
    D.lift _ _ _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [lift_fromPath, lift_fromPath]
  have := (D.localSystemOfHoms (fun i => φ.comp (f i)) (φ.comp k)
    (fun i => by rw [MonoidHom.comp_assoc, hf i])).extend_unique D.iUnion_openSet_eq_univ D.isOpen_openSet
    (fun {a b} (δ : Path a b) => MulOpposite.op (φ (MulOpposite.unop ((D.localSystemOfHoms f k hf).extend δ))))
    (fun h => by beta_reduce; rw [((D.localSystemOfHoms f k hf).extend_spec D.iUnion_openSet_eq_univ D.isOpen_openSet).1 h])
    (fun δ δ' => by
      beta_reduce
      rw [((D.localSystemOfHoms f k hf).extend_spec D.iUnion_openSet_eq_univ D.isOpen_openSet).2.1 δ δ', MulOpposite.unop_mul, map_mul,
        MulOpposite.op_mul])
    (fun i a b δ h => by
      beta_reduce
      rw [D.extend_localSystemOfHoms_of_mem f k hf i δ h, localSystemOfHoms_pathValue_eq _ _ _ _ i δ h, MulOpposite.unop_op,
        MonoidHom.comp_apply])
    γ
  rw [← this, MulOpposite.unop_op]

lemma lift_fundamentalGroupSubtypeVal :
    D.lift (fun i => fundamentalGroupSubtypeVal (D.openSet i) D.basepoint (D.basepoint_mem_openSet i)) (fundamentalGroupSubtypeVal D.commonSet D.basepoint D.basepoint_mem_commonSet)
      (fun i => fundamentalGroupSubtypeVal_comp_fundamentalGroupInclusion (D.commonSet_subset_openSet i) D.basepoint D.basepoint_mem_commonSet) = MonoidHom.id _ := by
  ext g
  induction g using Quotient.inductionOn with | h γ =>
  change D.lift _ _ _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  erw [lift_fromPath]
  have := (D.localSystemOfHoms (fun i => fundamentalGroupSubtypeVal (D.openSet i) D.basepoint (D.basepoint_mem_openSet i)) (fundamentalGroupSubtypeVal D.commonSet D.basepoint D.basepoint_mem_commonSet)
      (fun i => fundamentalGroupSubtypeVal_comp_fundamentalGroupInclusion (D.commonSet_subset_openSet i) D.basepoint D.basepoint_mem_commonSet)).extend_unique D.iUnion_openSet_eq_univ D.isOpen_openSet
    (fun {a b} (δ : Path a b) => MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (D.basedLoop δ))))
    (fun {a b δ₀ δ₁} ⟨F⟩ => by
      simp only [basedLoop]
      exact congrArg _ (congrArg _ (Quotient.sound
        ((Path.Homotopic.refl _).hcomp (Path.Homotopic.hcomp ⟨F⟩ (Path.Homotopic.refl _))))))
    (fun {a b c} δ δ' => by
      rw [← MulOpposite.op_mul]
      refine congrArg _ ?_
      change (Path.Homotopic.Quotient.mk _ : Path.Homotopic.Quotient D.basepoint D.basepoint) =
        Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _)
      simp only [basedLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      grind)
    (fun i a b δ h => by
      beta_reduce
      erw [localSystemOfHoms_pathValue_eq _ _ _ _ i δ h]
      erw [basedLoopClass, fundamentalGroupSubtypeVal, FundamentalGroup.map_subtypeVal_fromPath_codRestrict])
    γ
  rw [← this, MulOpposite.unop_op, basedLoop, D.basePath_basepoint, Path.refl_symm]
  change (Path.Homotopic.Quotient.mk _ : Path.Homotopic.Quotient D.basepoint D.basepoint) = _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl]
  simp

def fundamentalGroupToPushout : FundamentalGroup X D.basepoint →* Monoid.PushoutI (intersectionToMemberHom D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet) :=
  D.lift (fun i => Monoid.PushoutI.of (φ := intersectionToMemberHom D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet) i)
    (Monoid.PushoutI.base _)
    (fun i => Monoid.PushoutI.of_comp_eq_base (φ := intersectionToMemberHom D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet) i)

lemma pushoutToFundamentalGroup_comp_fundamentalGroupToPushout :
    (pushoutToFundamentalGroup D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet).comp D.fundamentalGroupToPushout = MonoidHom.id _ := by
  rw [fundamentalGroupToPushout, comp_lift]
  convert D.lift_fundamentalGroupSubtypeVal using 2
  · funext i; ext g
    erw [MonoidHom.comp_apply, pushoutToFundamentalGroup, Monoid.PushoutI.lift_of]
  · ext g
    erw [MonoidHom.comp_apply, pushoutToFundamentalGroup, Monoid.PushoutI.lift_base]

lemma fundamentalGroupToPushout_comp_pushoutToFundamentalGroup :
    D.fundamentalGroupToPushout.comp (pushoutToFundamentalGroup D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet) = MonoidHom.id _ := by
  refine Monoid.PushoutI.hom_ext (fun i => ?_) ?_
  · ext g
    change D.fundamentalGroupToPushout (pushoutToFundamentalGroup _ _ _ _ _ (Monoid.PushoutI.of i g)) =
      Monoid.PushoutI.of i g
    erw [pushoutToFundamentalGroup, Monoid.PushoutI.lift_of]
    exact DFunLike.congr_fun (D.lift_comp_fundamentalGroupSubtypeVal _ _ _ i) g
  · ext g
    change D.fundamentalGroupToPushout (pushoutToFundamentalGroup _ _ _ _ _ (Monoid.PushoutI.base _ g)) =
      Monoid.PushoutI.base _ g
    erw [pushoutToFundamentalGroup, Monoid.PushoutI.lift_base]
    exact DFunLike.congr_fun (D.lift_comp_fundamentalGroupSubtypeVal_commonSet _ _ _) g

def pushoutMulEquiv : Monoid.PushoutI (intersectionToMemberHom D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet) ≃* FundamentalGroup X D.basepoint :=
  MonoidHom.toMulEquiv (pushoutToFundamentalGroup D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet) D.fundamentalGroupToPushout
    D.fundamentalGroupToPushout_comp_pushoutToFundamentalGroup D.pushoutToFundamentalGroup_comp_fundamentalGroupToPushout

lemma bijective_pushoutToFundamentalGroup :
    Function.Bijective (pushoutToFundamentalGroup D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet) :=
  D.pushoutMulEquiv.bijective

end OpenCoverWithCommonSet

def fundamentalGroupMulEquivPushout {ι : Type v} (W : ι → Set X) (C : Set X)
    (hWo : ∀ i, IsOpen (W i)) (hcov : ⋃ i, W i = Set.univ)
    (hCW : ∀ i, C ⊆ W i) (hWC : ∀ i j, i ≠ j → W i ∩ W j ⊆ C)
    (hC : IsPathConnected C) (hW : ∀ i, IsPathConnected (W i)) (x₀ : X) (hx₀ : x₀ ∈ C) :
    FundamentalGroup X x₀ ≃* Monoid.PushoutI (intersectionToMemberHom W C hCW x₀ hx₀) :=
  (OpenCoverWithCommonSet.mk W C x₀ hWo hcov hCW hWC hC hW hx₀).pushoutMulEquiv.symm

lemma fundamentalGroupMulEquivPushout_symm_apply {ι : Type v} (W : ι → Set X) (C : Set X)
    (hWo : ∀ i, IsOpen (W i)) (hcov : ⋃ i, W i = Set.univ)
    (hCW : ∀ i, C ⊆ W i) (hWC : ∀ i j, i ≠ j → W i ∩ W j ⊆ C)
    (hC : IsPathConnected C) (hW : ∀ i, IsPathConnected (W i)) (x₀ : X) (hx₀ : x₀ ∈ C)
    (g : Monoid.PushoutI (intersectionToMemberHom W C hCW x₀ hx₀)) :
    (fundamentalGroupMulEquivPushout W C hWo hcov hCW hWC hC hW x₀ hx₀).symm g =
      pushoutToFundamentalGroup W C hCW x₀ hx₀ g := rfl

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
