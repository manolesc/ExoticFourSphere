import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ClosedCellAttachment
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyExtensionAdjunction
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SphereCWComplex
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToCellularMap
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology Function unitInterval

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex AdjunctionSpace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

universe u w

section

variable {n : ℕ}

abbrev L2UnitClosedBall (n : ℕ) : Type := UnitClosedBall (EuclideanSpace ℝ (Fin n))

def supNormBallHomeomorphL2Ball (n : ℕ) : SupNormUnitClosedBall n ≃ₜ L2UnitClosedBall n where
  toFun y := ⟨radialSupNormToL2 (y : Fin n → ℝ), by rw [mem_closedBall_zero_iff, norm_radialSupNormToL2]; exact mem_closedBall_zero_iff.mp y.2⟩
  invFun z := ⟨radialL2ToSupNorm (z : EuclideanSpace ℝ (Fin n)), by
    rw [mem_closedBall_zero_iff, norm_radialL2ToSupNorm]; exact mem_closedBall_zero_iff.mp z.2⟩
  left_inv y := Subtype.ext (radialL2ToSupNorm_radialSupNormToL2 _)
  right_inv z := Subtype.ext (radialSupNormToL2_radialL2ToSupNorm _)
  continuous_toFun := (continuous_radialSupNormToL2.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_radialL2ToSupNorm.comp continuous_subtype_val).subtype_mk _

lemma mem_boundarySphere_iff_supNormBallHomeomorphL2Ball_mem (y : SupNormUnitClosedBall n) : y ∈ boundarySphere n ↔ supNormBallHomeomorphL2Ball n y ∈ unitBallBoundary (EuclideanSpace ℝ (Fin n)) := by
  rw [mem_boundarySphere_iff, mem_unitBallBoundary_iff]
  show _ ↔ ‖radialSupNormToL2 (y : Fin n → ℝ)‖ = 1
  rw [norm_radialSupNormToL2]

def unitSphereHomeomorphBoundarySphere (k : ℕ) : unitSphere k ≃ₜ boundarySphere (k + 1) where
  toFun p := ⟨⟨radialL2ToSupNorm (p : EuclideanSpace ℝ (Fin (k + 1))), by
      rw [mem_closedBall_zero_iff, norm_radialL2ToSupNorm]; exact le_of_eq (by simpa using p.2)⟩, by
      rw [mem_boundarySphere_iff]; show ‖radialL2ToSupNorm _‖ = 1; rw [norm_radialL2ToSupNorm]; simpa using p.2⟩
  invFun y := ⟨radialSupNormToL2 (y.1 : Fin (k + 1) → ℝ), by
      rw [mem_sphere_zero_iff_norm, norm_radialSupNormToL2]; exact (mem_boundarySphere_iff y.1).mp y.2⟩
  left_inv p := Subtype.ext (radialSupNormToL2_radialL2ToSupNorm _)
  right_inv y := Subtype.ext (Subtype.ext (radialL2ToSupNorm_radialSupNormToL2 _))
  continuous_toFun := ((continuous_radialL2ToSupNorm.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_radialSupNormToL2.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

lemma skeletonLT_unitSphere_eq_univ (k : ℕ) :
    (skeletonLT (univ : Set (unitSphere k)) (k + 1 : ℕ) : Set (unitSphere k)) = univ := by
  apply eq_univ_of_forall
  intro p
  have hp : p ∈ (⋃ (m : ℕ) (j : cell (univ : Set (unitSphere k)) m), openCell m j) := by
    rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ _
  simp only [mem_iUnion] at hp
  obtain ⟨m, j, hj⟩ := hp
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  simp only [mem_iUnion, exists_prop]
  refine ⟨m, ?_, j, hj⟩
  rcases j with c | h
  · rcases m with _ | m
    · exact_mod_cast Nat.succ_pos k
    · exact c.elim
  · have : k = m := h.down.down
    subst this; exact_mod_cast Nat.lt_succ_self k

end

namespace ClosedCellAttachment

variable {Z : Type u} [TopologicalSpace Z] {A e : Set Z} {n : ℕ} (h : ClosedCellAttachment Z A e n)

def supNormAttachingMap : C(boundarySphere n, A) where
  toFun y := ⟨(h.cellHomeomorph.symm (supNormBallHomeomorphL2Ball n y.1) : Z),
    (h.mem_left_iff _).mpr (by
      rw [Homeomorph.apply_symm_apply, mem_sphere_zero_iff_norm]
      exact (mem_unitBallBoundary_iff _).mp ((mem_boundarySphere_iff_supNormBallHomeomorphL2Ball_mem y.1).mp y.2))⟩
  continuous_toFun := by fun_prop

@[simp] lemma attachingMap_coe_boundarySphere (y : boundarySphere n) :
    (h.supNormAttachingMap y : Z) = (h.cellHomeomorph.symm (supNormBallHomeomorphL2Ball n y.1) : Z) := rfl

def fromAdjunctionSpace : C(AdjunctionSpace (boundarySphere n) h.supNormAttachingMap, Z) :=
  AdjunctionSpace.lift (boundarySphere n) h.supNormAttachingMap ⟨Subtype.val, continuous_subtype_val⟩
    ⟨fun y => (h.cellHomeomorph.symm (supNormBallHomeomorphL2Ball n y) : Z), by fun_prop⟩ (fun y => rfl)

def toAdjunctionSpaceFun (z : Z) : AdjunctionSpace (boundarySphere n) h.supNormAttachingMap := by
  classical
  exact if hz : z ∈ A then inl _ _ ⟨z, hz⟩
    else inr _ _ ((supNormBallHomeomorphL2Ball n).symm (h.cellHomeomorph ⟨z, (h.union_eq.symm ▸ mem_univ z : z ∈ A ∪ e).resolve_left hz⟩))

lemma toAdjunctionSpaceFun_of_mem_left {z : Z} (hz : z ∈ A) : h.toAdjunctionSpaceFun z = inl _ _ ⟨z, hz⟩ := by
  simp [toAdjunctionSpaceFun, hz]

lemma toAdjunctionSpaceFun_of_mem_cell {z : Z} (hz : z ∈ e) :
    h.toAdjunctionSpaceFun z = inr _ _ ((supNormBallHomeomorphL2Ball n).symm (h.cellHomeomorph ⟨z, hz⟩)) := by
  by_cases hzA : z ∈ A
  · rw [toAdjunctionSpaceFun_of_mem_left h hzA]
    have hb : (supNormBallHomeomorphL2Ball n).symm (h.cellHomeomorph ⟨z, hz⟩) ∈ boundarySphere n := by
      rw [mem_boundarySphere_iff_supNormBallHomeomorphL2Ball_mem, Homeomorph.apply_symm_apply, mem_unitBallBoundary_iff]
      exact (mem_sphere_zero_iff_norm.mp ((h.mem_left_iff ⟨z, hz⟩).mp hzA))
    rw [inr_of_mem _ _ hb]
    congr 1
    ext
    simp
  · simp only [toAdjunctionSpaceFun, dif_neg hzA]

lemma continuous_toAdjunctionSpaceFun : Continuous h.toAdjunctionSpaceFun := by
  have hcov : A ∪ e = univ := h.union_eq
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ h.isClosed_left h.isClosed_cell
  · rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict h.toAdjunctionSpaceFun = fun a => inl _ _ a := by
      funext a; exact toAdjunctionSpaceFun_of_mem_left h a.2
    rw [this]; fun_prop
  · rw [continuousOn_iff_continuous_domRestrict]
    have : e.domRestrict h.toAdjunctionSpaceFun = fun x => inr _ _ ((supNormBallHomeomorphL2Ball n).symm (h.cellHomeomorph x)) := by
      funext x; exact toAdjunctionSpaceFun_of_mem_cell h x.2
    rw [this]; fun_prop

def homeomorphAdjunctionSpace : Z ≃ₜ AdjunctionSpace (boundarySphere n) h.supNormAttachingMap where
  toFun := h.toAdjunctionSpaceFun
  invFun := h.fromAdjunctionSpace
  left_inv z := by
    by_cases hz : z ∈ A
    · rw [toAdjunctionSpaceFun_of_mem_left h hz]; rfl
    · have hze : z ∈ e := (mem_or_mem_cell h z).resolve_left hz
      rw [toAdjunctionSpaceFun_of_mem_cell h hze]
      simp [fromAdjunctionSpace]
  right_inv x := by
    induction x using AdjunctionSpace.ind with
    | hl a => exact toAdjunctionSpaceFun_of_mem_left h a.2
    | hr y =>
      simp only [fromAdjunctionSpace, lift_inr, ContinuousMap.coe_mk]
      rw [toAdjunctionSpaceFun_of_mem_cell h (h.cellHomeomorph.symm (supNormBallHomeomorphL2Ball n y)).2]
      simp
  continuous_toFun := h.continuous_toAdjunctionSpaceFun
  continuous_invFun := h.fromAdjunctionSpace.continuous
where
  mem_or_mem_cell (h : ClosedCellAttachment Z A e n) (z : Z) : z ∈ A ∨ z ∈ e := by
    have := h.union_eq.symm ▸ mem_univ z; exact this

end ClosedCellAttachment

def supNormBallHomotopyExtensionData (n : ℕ) : HomotopyExtensionDeformationRetraction (SupNormUnitClosedBall n) (boundarySphere n) := unitBallHomotopyExtensionData (E := Fin n → ℝ)

section

variable {Z : Type u} [TopologicalSpace Z] {A e : Set Z} {n : ℕ} (h : ClosedCellAttachment Z A e n)
  {K : Type w} [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
  [RelCWComplex.Finite (univ : Set K)] (f : ContinuousMap.HomotopyEquiv A K)

lemma ClosedCellAttachment.exists_cellular_homotopic_attachingMap :
    ∃ ψ : C(boundarySphere n, K), range ψ ⊆ (skeletonLT (univ : Set K) n : Set K) ∧
      (f.toFun.comp h.supNormAttachingMap).Homotopic ψ := by
  cases n with
  | zero =>
    refine ⟨f.toFun.comp h.supNormAttachingMap, ?_, ContinuousMap.Homotopic.refl _⟩
    rintro _ ⟨y, rfl⟩
    exfalso
    have h1 := (mem_boundarySphere_iff y.1).mp y.2
    rw [Subsingleton.elim (y.1 : Fin 0 → ℝ) 0, norm_zero] at h1
    exact zero_ne_one h1
  | succ k =>
    let θ := unitSphereHomeomorphBoundarySphere k
    let g₀ : C(unitSphere k, K) := (f.toFun.comp h.supNormAttachingMap).comp (θ : C(_, _))
    obtain ⟨g, hg, Hg⟩ := exists_isCellular_homotopic g₀
    refine ⟨g.comp (θ.symm : C(_, _)), ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      have : θ.symm y ∈ (skeletonLT (univ : Set (unitSphere k)) (k + 1 : ℕ) : Set (unitSphere k)) := by
        rw [skeletonLT_unitSphere_eq_univ]; exact mem_univ _
      have := hg (k + 1) ⟨_, this, rfl⟩
      exact_mod_cast this
    · have heq : f.toFun.comp h.supNormAttachingMap = g₀.comp (θ.symm : C(_, _)) := by
        ext y; simp [g₀]
      rw [heq]
      exact Hg.comp (ContinuousMap.Homotopic.refl _)

include h f in
theorem exists_homotopyEquiv_finite_cwComplex_card_cell_succ :
    ∃ (K' : Type w) (_ : TopologicalSpace K') (_ : T2Space K') (_ : CWComplex (univ : Set K'))
      (_ : RelCWComplex.Finite (univ : Set K')),
      Nonempty (ContinuousMap.HomotopyEquiv Z K') ∧
        ∀ m, Nat.card (RelCWComplex.cell (univ : Set K') m) =
          Nat.card (RelCWComplex.cell (univ : Set K) m) + (if m = n then 1 else 0) := by
  obtain ⟨ψ, hψ, Hψ⟩ := h.exists_cellular_homotopic_attachingMap f
  haveI : CompactSpace K := compactSpace_of_finite
  letI : CWComplex (univ : Set (DiskAdjunctionSpace ψ)) := DiskAdjunctionSpace.cwComplex ψ hψ
  haveI : RelCWComplex.Finite (univ : Set (DiskAdjunctionSpace ψ)) := DiskAdjunctionSpace.finite ψ hψ
  refine ⟨DiskAdjunctionSpace ψ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩, fun m => ?_⟩
  · exact (h.homeomorphAdjunctionSpace.toHomotopyEquiv.trans
      (AdjunctionSpace.homotopyEquivOfHomotopyEquiv (isClosed_boundarySphere n) (supNormBallHomotopyExtensionData n) h.supNormAttachingMap f)).trans
      (AdjunctionSpace.homotopyEquivOfHomotopy (isClosed_boundarySphere n) (supNormBallHomotopyExtensionData n) Hψ.some)
  · show Nat.card (CellAttachmentCell ψ m) = _
    rw [CellAttachmentCell, Nat.card_sum]
    by_cases hm : m = n
    · subst hm
      haveI : Unique (ULift.{w} (PLift (m = m))) := ⟨⟨⟨⟨rfl⟩⟩⟩, fun _ => rfl⟩
      simp
    · haveI : IsEmpty (ULift.{w} (PLift (n = m))) := ⟨fun x => hm x.down.down.symm⟩
      simp [hm]

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
