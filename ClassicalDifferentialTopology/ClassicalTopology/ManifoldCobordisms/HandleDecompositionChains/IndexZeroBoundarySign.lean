import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellularBoundaryDegreeOne
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.LocalHomologyDegree
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationFrameSign
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DescendingDiscData

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology
open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

namespace IndexZeroBoundaryCoefficient

open NondegenerateHeightFunction NondegenerateHeightFunction.DescendingDiscData

def intervalBoundaryPoint (b : Bool) : ↥(diskBoundary 1) :=
  ⟨⟨EuclideanSpace.single 0 (if b then (1 : ℝ) else -1), by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_single]; split_ifs <;> simp⟩, by
    change ‖EuclideanSpace.single (0 : Fin 1) _‖ = 1; rw [EuclideanSpace.norm_single]; split_ifs <;> simp⟩

lemma coord_mul_self_eq_one (x : ↥(diskBoundary 1)) : (x.1.1 0) * (x.1.1 0) = 1 := by
  have h : ‖x.1.1‖ = 1 := x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, sq] at h
  exact h

lemma coord_eq_one_or_neg_one (x : ↥(diskBoundary 1)) : x.1.1 0 = 1 ∨ x.1.1 0 = -1 := by
  have := coord_mul_self_eq_one x
  have : (x.1.1 0 - 1) * (x.1.1 0 + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

lemma eq_intervalBoundaryPoint_decide_pos (x : ↥(diskBoundary 1)) : x = intervalBoundaryPoint (decide (0 < x.1.1 0)) := by
  apply Subtype.ext; apply Subtype.ext
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change x.1.1 0 = EuclideanSpace.single (0 : Fin 1) _ 0
  rw [EuclideanSpace.single_apply, if_pos rfl]
  rcases coord_eq_one_or_neg_one x with h | h <;> rw [h] <;> norm_num

lemma coord_eq_of_joined {x y : ↥(diskBoundary 1)} (h : Joined x y) : x.1.1 0 = y.1.1 0 := by
  obtain ⟨γ⟩ := h
  let g : unitInterval → ℝ := fun t => (γ t).1.1 0
  have hg : Continuous g := ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)))
  by_contra hne
  have hval : ∀ t, g t = 1 ∨ g t = -1 := fun t => coord_eq_one_or_neg_one (γ t)
  have h0 : g 0 = x.1.1 0 := by simp [g]
  have h1 : g 1 = y.1.1 0 := by simp [g]
  have hIVT : (0 : ℝ) ∈ range g := by
    rcases coord_eq_one_or_neg_one x with hx | hx <;> rcases coord_eq_one_or_neg_one y with hy | hy
    · exact absurd (hx.trans hy.symm) hne
    · have := intermediate_value_univ 1 0 hg; rw [h1, h0, hx, hy] at this; exact this ⟨by norm_num, by norm_num⟩
    · have := intermediate_value_univ 0 1 hg; rw [h0, h1, hx, hy] at this; exact this ⟨by norm_num, by norm_num⟩
    · exact absurd (hx.trans hy.symm) hne
  obtain ⟨t, ht⟩ := hIVT
  rcases hval t with h | h <;> rw [ht] at h <;> norm_num at h

def zerothHomotopyDiskBoundaryEquiv : ZerothHomotopy ↥(diskBoundary 1) ≃ Bool where
  toFun := Quotient.lift (fun x : ↥(diskBoundary 1) => decide (0 < x.1.1 0)) fun x y h => by
    rw [coord_eq_of_joined h]
  invFun b := Quotient.mk _ (intervalBoundaryPoint b)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (eq_intervalBoundaryPoint_decide_pos x).symm
  right_inv b := by
    change decide (0 < (intervalBoundaryPoint b).1.1 0) = b
    cases b <;> simp [intervalBoundaryPoint]

lemma pathComponentsEquiv_mk_intervalBoundaryPoint (b : Bool) : zerothHomotopyDiskBoundaryEquiv (Quotient.mk (pathSetoid _) (intervalBoundaryPoint b)) = b := zerothHomotopyDiskBoundaryEquiv.right_inv b

lemma isUnit_hom_one_of_iso (e : integerCoefficients ≅ integerCoefficients) : IsUnit (e.hom (1 : ℤ)) := by
  have h1 : e.inv (e.hom (1 : ℤ)) = 1 := by rw [← ModuleCat.comp_apply, e.hom_inv_id]; rfl
  have h2 : e.inv (e.hom (1 : ℤ)) = e.hom (1 : ℤ) * e.inv (1 : ℤ) := by
    conv_lhs => rw [show e.hom (1 : ℤ) = e.hom (1 : ℤ) • (1 : ℤ) by rw [smul_eq_mul, mul_one], map_zsmul]
    rw [smul_eq_mul]
  exact isUnit_iff_exists_inv.mpr ⟨_, h2.symm.trans h1⟩

theorem exists_pairConnectingHom_diskRelativeGenerator_eq : ∃ a : ℤˣ,
    (pairConnectingHom (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of (disk 1)) (diskBoundary 1)) (subspaceInclusion_injective _ _) 1 0 rfl)
        (diskRelativeGenerator (lam0 := 1)) =
      (a : ℤ) • ((pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint true)) (1 : ℤ) -
        (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint false)) (1 : ℤ)) := by
  let e₁ := relativeSingularHomologyOneIsoOfTwoComponents (ModuleCat.{0} ℤ) integerCoefficients (disk 1) (diskBoundary 1) zerothHomotopyDiskBoundaryEquiv
  let e₀ := relativeTopHomologyDiskIso (ModuleCat.{0} ℤ) integerCoefficients 1
  obtain ⟨a, ha⟩ := isUnit_hom_one_of_iso (e₀.symm ≪≫ e₁)
  refine ⟨a, ?_⟩
  have hgen : diskRelativeGenerator (lam0 := 1) = e₁.inv ((a : ℤ) • (1 : ℤ)) := by
    rw [smul_eq_mul, mul_one, ha]
    change e₀.inv 1 = e₁.inv ((e₀.symm ≪≫ e₁).hom (1 : ℤ))
    rw [Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply, ← ModuleCat.comp_apply e₁.hom, e₁.hom_inv_id]; rfl
  rw [hgen, map_zsmul, map_zsmul, ← ModuleCat.comp_apply,
    relativeSingularHomologyOneIsoOfTwoComponents_inv_comp_pairConnectingHom (ModuleCat.{0} ℤ) integerCoefficients (disk 1) (diskBoundary 1) zerothHomotopyDiskBoundaryEquiv (intervalBoundaryPoint true) (intervalBoundaryPoint false)
      (pathComponentsEquiv_mk_intervalBoundaryPoint true) (pathComponentsEquiv_mk_intervalBoundaryPoint false)]
  rfl

def connectingHomGeneratorSign : ℤˣ := Classical.choose exists_pairConnectingHom_diskRelativeGenerator_eq

lemma pairConnectingHom_diskRelativeGenerator_eq :
    (pairConnectingHom (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of (disk 1)) (diskBoundary 1)) (subspaceInclusion_injective _ _) 1 0 rfl)
        (diskRelativeGenerator (lam0 := 1)) =
      (connectingHomGeneratorSign : ℤ) • ((pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint true)) (1 : ℤ) -
        (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint false)) (1 : ℤ)) :=
  Classical.choose_spec exists_pairConnectingHom_diskRelativeGenerator_eq

section

open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

lemma unitSphere_zero_coord_eq_one_or_neg_one (u : unitSphere 0) : (u : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (u : EuclideanSpace ℝ (Fin 1)) 0 = -1 :=
  coord_eq_one_or_neg_one ((diskBoundaryHomeomorphUnitSphere 0).symm u)

lemma unitSphere_zero_ext {u v : unitSphere 0} (h : (u : EuclideanSpace ℝ (Fin 1)) 0 = (v : EuclideanSpace ℝ (Fin 1)) 0) : u = v := by
  apply Subtype.ext; ext i; fin_cases i; exact h

instance instFiniteUnitSphereZero : Finite (unitSphere 0) :=
  Finite.of_injective (fun u : unitSphere 0 => decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0)) fun u v h => by
    have h' : decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0) = decide (0 < (v : EuclideanSpace ℝ (Fin 1)) 0) := h
    apply unitSphere_zero_ext
    rcases unitSphere_zero_coord_eq_one_or_neg_one u with hu | hu <;> rcases unitSphere_zero_coord_eq_one_or_neg_one v with hv | hv
    · rw [hu, hv]
    · rw [hu, hv] at h'; norm_num at h'
    · rw [hu, hv] at h'; norm_num at h'
    · rw [hu, hv]

variable {m n : ℕ} {P V : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] [IsManifold (𝓡 m) ∞ P]
  [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] [IsManifold (𝓡 n) ∞ V]
  (oP : ContinuousTangentOrientation m P) (oV : ContinuousTangentOrientation n V) (φ : P → V) (ψ : unitSphere 0 → V) (hn : m + 0 = n)

def mapOrientationSign (c : P) : ℤ :=
  basisSign (tangentBasis c) (oP.toFun c) * basisSign (tangentBasis (φ c)) (oV.toFun (φ c)) *
    realSign ((tangentBasis (φ c)).det fun i => mfderiv (𝓡 m) (𝓡 n) φ c (tangentBasis c (Fin.cast (by omega) i)))

theorem intersectionSign_unitSphere_zero (c : P) (x : unitSphere 0) :
    intersectionSign oP (standardSphereOrientation 0) oV φ ψ hn c x = mapOrientationSign oP oV φ hn c * realSign ((x : EuclideanSpace ℝ (Fin 1)) 0) := by
  unfold intersectionSign mapOrientationSign
  rw [basisSign_standardSphereOrientation_zero]
  have happ : (fun i => Fin.append (fun i => mfderiv (𝓡 m) (𝓡 n) φ c (tangentBasis c i))
      (fun j => mfderiv (𝓡 0) (𝓡 n) ψ x (tangentBasis x j)) (Fin.cast hn.symm i)) =
      fun i => mfderiv (𝓡 m) (𝓡 n) φ c (tangentBasis c (Fin.cast (by omega) i)) := by
    funext i
    have hi : Fin.cast hn.symm i = Fin.castAdd 0 (Fin.cast (by omega) i) := Fin.ext rfl
    rw [hi]
    exact Fin.append_left (α := TangentSpace (𝓡 n) (φ c)) _ _ _
  rw [happ]; ring

def coincidenceEquivSphereZero (hφ : Injective φ) : {c : P × unitSphere 0 // φ c.1 = ψ c.2} ≃ {x : unitSphere 0 // ψ x ∈ range φ} where
  toFun c := ⟨c.1.2, c.1.1, c.2⟩
  invFun x := ⟨(x.2.choose, x.1), x.2.choose_spec⟩
  left_inv c := by
    obtain ⟨⟨c, x⟩, hc⟩ := c
    apply Subtype.ext; apply Prod.ext
    · exact hφ ((⟨c, hc⟩ : ψ x ∈ range φ).choose_spec.trans hc.symm)
    · rfl
  right_inv x := rfl

lemma finite_coincidence_unitSphere_zero (hφ : Injective φ) : Finite {c : P × unitSphere 0 // φ c.1 = ψ c.2} :=
  Finite.of_equiv _ (coincidenceEquivSphereZero φ ψ hφ).symm

def hitPreimage (x : {x : unitSphere 0 // ψ x ∈ range φ}) : P := x.2.choose

theorem intersectionNumber_unitSphere_zero (hφ : Injective φ) :
    intersectionNumber oP (standardSphereOrientation 0) oV φ ψ hn =
      ∑ᶠ x : {x : unitSphere 0 // ψ x ∈ range φ}, mapOrientationSign oP oV φ hn (hitPreimage φ ψ x) * realSign ((x.1 : EuclideanSpace ℝ (Fin 1)) 0) := by
  have := finite_coincidence_unitSphere_zero φ ψ hφ
  letI : Fintype {c : P × unitSphere 0 // φ c.1 = ψ c.2} := Fintype.ofFinite _
  letI : Fintype {x : unitSphere 0 // ψ x ∈ range φ} := Fintype.ofFinite _
  rw [intersectionNumber, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← (coincidenceEquivSphereZero φ ψ hφ).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact intersectionSign_unitSphere_zero oP oV φ ψ hn _ _

end

section

open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

instance instIsEmptyPuncturedSpaceZero : IsEmpty ↥(puncturedSpace 0) :=
  ⟨fun v => v.2 (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)⟩

lemma comp_eq_smul_apply_one {M : ModuleCat.{0} ℤ} (c : integerCoefficients ⟶ integerCoefficients) (g : integerCoefficients ⟶ M) : CategoryStruct.comp c g = (c (1 : ℤ)) • g := by
  ext
  change g (c (1 : ℤ)) = ((c (1 : ℤ)) • g) (1 : ℤ)
  rw [show c (1 : ℤ) = c (1 : ℤ) • (1 : ℤ) by rw [smul_eq_mul, mul_one], map_zsmul, smul_eq_mul, mul_one]
  rfl

theorem exists_pointClass_comp_toRelativeSingularHomology_eq : ∃ u : ℤˣ, ∀ v : EuclideanSpace ℝ (Fin 0),
    CategoryStruct.comp (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of (EuclideanSpace ℝ (Fin 0))) v) (toRelativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (puncturedInclusion 0) 0) =
      (u : ℤ) • (localHomologyTopIso (ModuleCat.{0} ℤ) integerCoefficients 0).inv := by
  haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
  haveI : PathConnectedSpace (EuclideanSpace ℝ (Fin 0)) := inferInstance
  haveI h1 : IsIso (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of (EuclideanSpace ℝ (Fin 0))) 0) := by
    rw [← singularHomologyZeroIsoOfPathConnected_inv]; infer_instance
  haveI h2 : IsIso (toRelativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (puncturedInclusion 0) 0) :=
    isIso_toRelativeSingularHomology_of_isEmpty (ModuleCat.{0} ℤ) integerCoefficients (puncturedInclusion 0) (subspaceInclusion_injective _ _) 0
  let c : integerCoefficients ⟶ integerCoefficients := CategoryStruct.comp (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of (EuclideanSpace ℝ (Fin 0))) 0)
    (CategoryStruct.comp (toRelativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (puncturedInclusion 0) 0) (localHomologyTopIso (ModuleCat.{0} ℤ) integerCoefficients 0).hom)
  haveI : IsIso c := by apply IsIso.comp_isIso
  obtain ⟨u, hu⟩ := isUnit_hom_one_of_iso (asIso c)
  refine ⟨u, fun v => ?_⟩
  rw [Subsingleton.elim v 0, hu, asIso_hom, ← comp_eq_smul_apply_one]
  simp only [c, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end

section
open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

def pointClassLocalHomologySign : ℤˣ := Classical.choose exists_pointClass_comp_toRelativeSingularHomology_eq

lemma pointClass_comp_toRelativeSingularHomology_eq (v : EuclideanSpace ℝ (Fin 0)) :
    CategoryStruct.comp (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of (EuclideanSpace ℝ (Fin 0))) v) (toRelativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (puncturedInclusion 0) 0) =
      (pointClassLocalHomologySign : ℤ) • (localHomologyTopIso (ModuleCat.{0} ℤ) integerCoefficients 0).inv :=
  Classical.choose_spec exists_pointClass_comp_toRelativeSingularHomology_eq v

end

end IndexZeroBoundaryCoefficient

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
