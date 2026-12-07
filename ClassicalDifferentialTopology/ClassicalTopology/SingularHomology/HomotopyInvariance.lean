import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvarianceTopCat
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] (R : C)

section

abbrev singularHomologyMap {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) : singularHomology C R X n ⟶ singularHomology C R Y n :=
  ((singularHomologyFunctor C n).obj R).map f

lemma singularHomologyMap_eq_homologyMap {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    singularHomologyMap C R f n =
      HomologicalComplex.homologyMap (((singularChainComplexFunctor C).obj R).map f) n :=
  rfl

@[simp] lemma singularHomologyMap_id (X : TopCat.{w}) (n : ℕ) : singularHomologyMap C R (𝟙 X) n = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

@[reassoc] lemma singularHomologyMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    singularHomologyMap C R (f ≫ g) n = singularHomologyMap C R f n ≫ singularHomologyMap C R g n :=
  CategoryTheory.Functor.map_comp _ _ _

def singularHomologyIsoOfIso {X Y : TopCat.{w}} (e : X ≅ Y) (n : ℕ) : singularHomology C R X n ≅ singularHomology C R Y n :=
  ((singularHomologyFunctor C n).obj R).mapIso e

@[simp] lemma singularHomologyIsoOfIso_hom {X Y : TopCat.{w}} (e : X ≅ Y) (n : ℕ) :
    (singularHomologyIsoOfIso C R e n).hom = singularHomologyMap C R e.hom n := rfl

@[simp] lemma singularHomologyIsoOfIso_inv {X Y : TopCat.{w}} (e : X ≅ Y) (n : ℕ) :
    (singularHomologyIsoOfIso C R e n).inv = singularHomologyMap C R e.inv n := rfl

def singularHomologyIsoOfHomeomorph {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : ℕ) : singularHomology C R (TopCat.of X) n ≅ singularHomology C R (TopCat.of Y) n :=
  singularHomologyIsoOfIso C R (TopCat.isoOfHomeo e) n

@[simp] lemma singularHomologyIsoOfHomeomorph_hom {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) :
    (singularHomologyIsoOfHomeomorph C R e n).hom = singularHomologyMap C R (TopCat.ofHom (e : C(X, Y))) n := rfl

def singularHomologyUnivIso (Y : Type w) [TopologicalSpace Y] (n : ℕ) :
    singularHomology C R (TopCat.of (Set.univ : Set Y)) n ≅ singularHomology C R (TopCat.of Y) n :=
  singularHomologyIsoOfHomeomorph C R (Homeomorph.Set.univ Y) n

def singularHomologyIsoOfSetEq {Y : Type w} [TopologicalSpace Y] {s t : Set Y} (h : s = t) (n : ℕ) :
    singularHomology C R (TopCat.of s) n ≅ singularHomology C R (TopCat.of t) n :=
  singularHomologyIsoOfHomeomorph C R (Homeomorph.setCongr h) n

end

section

lemma singularHomologyMap_eq_of_homotopy {X Y : TopCat.{w}} {f g : X ⟶ Y} (F : TopCat.Homotopy f g) (n : ℕ) :
    singularHomologyMap C R f n = singularHomologyMap C R g n :=
  F.congr_homologyMap_singularChainComplexFunctor R n

lemma singularHomologyMap_eq_of_homotopic {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    singularHomologyMap C R (TopCat.ofHom f) n = singularHomologyMap C R (TopCat.ofHom g) n :=
  singularHomologyMap_eq_of_homotopy C R (f := TopCat.ofHom f) (g := TopCat.ofHom g) h.some n

def singularHomologyIsoOfHomotopyEquiv {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y)
    (n : ℕ) : singularHomology C R (TopCat.of X) n ≅ singularHomology C R (TopCat.of Y) n where
  hom := singularHomologyMap C R (TopCat.ofHom e.toFun) n
  inv := singularHomologyMap C R (TopCat.ofHom e.invFun) n
  hom_inv_id := by
    rw [← singularHomologyMap_comp, ← TopCat.ofHom_comp, singularHomologyMap_eq_of_homotopic C R e.left_inv, TopCat.ofHom_id,
      singularHomologyMap_id]
  inv_hom_id := by
    rw [← singularHomologyMap_comp, ← TopCat.ofHom_comp, singularHomologyMap_eq_of_homotopic C R e.right_inv, TopCat.ofHom_id,
      singularHomologyMap_id]

@[simp] lemma singularHomologyIsoOfHomotopyEquiv_hom {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (singularHomologyIsoOfHomotopyEquiv C R e n).hom = singularHomologyMap C R (TopCat.ofHom e.toFun) n := rfl

@[simp] lemma singularHomologyIsoOfHomotopyEquiv_inv {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (singularHomologyIsoOfHomotopyEquiv C R e n).inv = singularHomologyMap C R (TopCat.ofHom e.symm.toFun) n := rfl

lemma singularHomologyIsoOfHomotopyEquiv_hom_eq_homologyMap {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ) :
    (singularHomologyIsoOfHomotopyEquiv C R e n).hom = HomologicalComplex.homologyMap
      (((singularChainComplexFunctor C).obj R).map (TopCat.ofHom e.toFun)) n := rfl

end

section

lemma isZero_singularHomology_of_totallyDisconnectedSpace (X : TopCat.{w}) [TotallyDisconnectedSpace X]
    {n : ℕ} (hn : n ≠ 0) : IsZero (singularHomology C R X n) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R X hn

def coproductUniqueIso {ι : Type w} [Unique ι] (A : C) : (∐ fun _ : ι => A) ≅ A where
  hom := Sigma.desc fun _ => 𝟙 A
  inv := Sigma.ι (fun _ : ι => A) default
  hom_inv_id := by
    ext j
    obtain rfl : j = default := Subsingleton.elim _ _
    rw [Sigma.ι_desc_assoc, Category.id_comp, Category.comp_id]
  inv_hom_id := by rw [Sigma.ι_desc]

abbrev point : TopCat.{w} := TopCat.of PUnit.{w + 1}

lemma isZero_singularHomology_point {n : ℕ} (hn : n ≠ 0) : IsZero (singularHomology C R point.{w} n) :=
  isZero_singularHomology_of_totallyDisconnectedSpace C R _ hn

def ContractibleSpace.homotopyEquivPUnit (X : Type w) [TopologicalSpace X] [ContractibleSpace X] :
    X ≃ₕ PUnit.{w + 1} :=
  (ContractibleSpace.hequiv_unit X).some.trans
    (Homeomorph.homeomorphOfUnique Unit PUnit.{w + 1}).toHomotopyEquiv

def singularHomologyIsoPointOfContractible (X : Type w) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    singularHomology C R (TopCat.of X) n ≅ singularHomology C R point.{w} n :=
  singularHomologyIsoOfHomotopyEquiv C R (ContractibleSpace.homotopyEquivPUnit X) n

lemma isZero_singularHomology_of_contractibleSpace (X : Type w) [TopologicalSpace X] [ContractibleSpace X]
    {n : ℕ} (hn : n ≠ 0) : IsZero (singularHomology C R (TopCat.of X) n) :=
  (isZero_singularHomology_point C R hn).of_iso (singularHomologyIsoPointOfContractible C R X n)

def singularHomologyZeroIsoOfContractibleSpace (X : Type w) [TopologicalSpace X] [ContractibleSpace X] :
    singularHomology C R (TopCat.of X) 0 ≅ R :=
  singularHomologyZeroIsoOfPathConnected C R (TopCat.of X)

end

section

variable (F : Type*) [NormedAddCommGroup F]

def sphereToPunctured : C(Metric.sphere (0 : F) 1, ↥({0}ᶜ : Set F)) where
  toFun y := ⟨y, Set.mem_compl_singleton_iff.mpr (ne_zero_of_mem_unit_sphere y)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] lemma sphereToPunctured_apply_coe (y : Metric.sphere (0 : F) 1) :
    (sphereToPunctured F y : F) = y := rfl

variable [NormedSpace ℝ F]

def radialRetraction : C(↥({0}ᶜ : Set F), Metric.sphere (0 : F) 1) where
  toFun x := ⟨‖(x : F)‖⁻¹ • (x : F), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp x.2))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
    exact (continuous_norm.comp continuous_subtype_val).inv₀
      fun x => norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp x.2)

@[simp] lemma radialRetraction_apply_coe (x : ↥({0}ᶜ : Set F)) :
    (radialRetraction F x : F) = ‖(x : F)‖⁻¹ • (x : F) := rfl

lemma radialRetraction_comp_sphereToPunctured :
    (radialRetraction F).comp (sphereToPunctured F) = ContinuousMap.id _ := by
  ext y : 1
  apply Subtype.ext
  simp [norm_eq_of_mem_sphere y]

def radialHomotopy :
    ((sphereToPunctured F).comp (radialRetraction F)).Homotopy (ContinuousMap.id _) where
  toFun p := ⟨((1 - (p.1 : ℝ)) * ‖(p.2 : F)‖⁻¹ + p.1) • (p.2 : F), by
    have hx : (p.2 : F) ≠ 0 := Set.mem_compl_singleton_iff.mp p.2.2
    have ha : 0 < ‖(p.2 : F)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    refine Set.mem_compl_singleton_iff.mpr (smul_ne_zero (ne_of_gt ?_) hx)
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) ha.le) h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul ?_ (continuous_subtype_val.comp continuous_snd)) _
    refine Continuous.add (Continuous.mul ?_ ?_) (continuous_subtype_val.comp continuous_fst)
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · exact ((continuous_norm.comp continuous_subtype_val).inv₀
        fun x => norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp x.2)).comp continuous_snd
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp

def puncturedHomotopyEquivSphere : ↥({0}ᶜ : Set F) ≃ₕ Metric.sphere (0 : F) 1 where
  toFun := radialRetraction F
  invFun := sphereToPunctured F
  left_inv := ⟨radialHomotopy F⟩
  right_inv := by
    rw [radialRetraction_comp_sphereToPunctured]

end

section

open Metric

abbrev unitSphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

theorem fact_finrank_coordinateSpace_succ (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_coordinateSpace_succ

namespace unitSphere

variable {n : ℕ}

def northPole (n : ℕ) : unitSphere n :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

@[simp] lemma northPole_coe (n : ℕ) :
    (northPole n : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single (Fin.last n) 1 := rfl

lemma ne_neg (v : unitSphere n) : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v

lemma neg_ne (v : unitSphere n) : -v ≠ v := (ne_neg v).symm

def awayFrom (v : unitSphere n) : Set (unitSphere n) := {v}ᶜ

@[simp] lemma mem_awayFrom {v x : unitSphere n} : x ∈ awayFrom v ↔ x ≠ v := Iff.rfl

lemma isOpen_awayFrom (v : unitSphere n) : IsOpen (awayFrom v) := isOpen_compl_singleton

lemma awayFrom_union_awayFrom_neg (v : unitSphere n) : awayFrom v ∪ awayFrom (-v) = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_awayFrom, Set.mem_univ, iff_true]
  by_contra h
  simp only [not_or, not_not] at h
  exact ne_neg v (h.1.symm.trans h.2)

lemma awayFrom_eq_stereographic_source (v : unitSphere n) : awayFrom v = (stereographic' n v).source :=
  (stereographic'_source v).symm

def stereographicHomeomorph (v : unitSphere n) : awayFrom v ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.setCongr (awayFrom_eq_stereographic_source v)).trans
    ((stereographic' n v).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))

@[simp] lemma stereographicHomeomorph_apply (v : unitSphere n) (x : awayFrom v) :
    stereographicHomeomorph v x = stereographic' n v x := rfl

instance instContractibleSpaceAwayFrom (v : unitSphere n) : ContractibleSpace (awayFrom v) :=
  (stereographicHomeomorph v).contractibleSpace

@[simp] lemma stereographic_antipode_eq_zero (v : unitSphere n) : stereographic' n v (-v) = 0 := by
  first
  | (change (OrthonormalBasis.fromOrthogonalSpanSingleton n
        (ne_zero_of_mem_unit_sphere v)).repr (stereographic (norm_eq_of_mem_sphere v) (-v)) = 0
     simp only [EmbeddingLike.map_eq_zero_iff]
     exact stereographic_apply_neg v)
  | (dsimp [stereographic']
     simp only [EmbeddingLike.map_eq_zero_iff]
     exact stereographic_apply_neg v)

lemma stereographic_ne_zero {v : unitSphere n} {x : unitSphere n} (hx : x ≠ v) (hx' : x ≠ -v) :
    stereographic' n v x ≠ 0 := by
  intro h
  rw [← stereographic_antipode_eq_zero v] at h
  refine hx' ((stereographic' n v).injOn ?_ ?_ h) <;> simp [hx, neg_ne]

lemma stereographic_symm_ne (v : unitSphere n) (y : EuclideanSpace ℝ (Fin n)) :
    (stereographic' n v).symm y ≠ v := by
  have : (stereographic' n v).symm y ∈ (stereographic' n v).source :=
    (stereographic' n v).map_target (by simp)
  simpa using this

lemma stereographic_symm_ne_neg (v : unitSphere n) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    (stereographic' n v).symm y ≠ -v := by
  intro h
  apply hy
  rw [← (stereographic' n v).right_inv (by simp : y ∈ (stereographic' n v).target), h,
    stereographic_antipode_eq_zero]

def awayFromAntipodalHomeomorph (v : unitSphere n) :
    ↥(awayFrom v ∩ awayFrom (-v)) ≃ₜ ↥(({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) where
  toFun x := ⟨stereographic' n v x, Set.mem_compl_singleton_iff.mpr
    (stereographic_ne_zero (mem_awayFrom.mp x.2.1) (mem_awayFrom.mp x.2.2))⟩
  invFun y := ⟨(stereographic' n v).symm y,
    Set.mem_inter (mem_awayFrom.mpr (stereographic_symm_ne v y))
      (mem_awayFrom.mpr (stereographic_symm_ne_neg v (Set.mem_compl_singleton_iff.mp y.2)))⟩
  left_inv x := Subtype.ext ((stereographic' n v).left_inv (by simpa using x.2.1))
  right_inv y := Subtype.ext ((stereographic' n v).right_inv (by simp))
  continuous_toFun := Continuous.subtype_mk ((stereographic' n v).continuousOn.comp_continuous
    continuous_subtype_val fun x => by simpa using x.2.1) _
  continuous_invFun := Continuous.subtype_mk ((stereographic' n v).continuousOn_symm.comp_continuous
    continuous_subtype_val fun y => by simp) _

@[simp] lemma awayFromAntipodalHomeomorph_apply_coe (v : unitSphere n) (x : ↥(awayFrom v ∩ awayFrom (-v))) :
    (awayFromAntipodalHomeomorph v x : EuclideanSpace ℝ (Fin n)) = stereographic' n v x := rfl

def awayFromAntipodalHomotopyEquiv (v : unitSphere n) :
    ↥(awayFrom v ∩ awayFrom (-v)) ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (awayFromAntipodalHomeomorph v).toHomotopyEquiv.trans (puncturedHomotopyEquivSphere _)

lemma norm_fin_one_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

lemma fin_one_eq_single (x : EuclideanSpace ℝ (Fin 1)) : x = EuclideanSpace.single 0 (x 0) := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp

lemma eq_northPole_or_eq_neg (x : unitSphere 0) : x = northPole 0 ∨ x = -northPole 0 := by
  have hx : |(x : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
    rw [← norm_fin_one_eq_abs]; exact norm_eq_of_mem_sphere x
  rcases abs_eq (zero_le_one' ℝ) |>.mp hx with h | h
  · left
    apply Subtype.ext
    rw [fin_one_eq_single (x : EuclideanSpace ℝ (Fin 1)), h]
    rfl
  · right
    apply Subtype.ext
    rw [fin_one_eq_single (x : EuclideanSpace ℝ (Fin 1)), h]
    change _ = -(EuclideanSpace.single (Fin.last 0) (1 : ℝ))
    rw [← PiLp.single_neg]
    rfl

def zeroEquivBool : unitSphere 0 ≃ Bool where
  toFun x := decide (x = northPole 0)
  invFun b := bif b then northPole 0 else -northPole 0
  left_inv x := by
    rcases eq_northPole_or_eq_neg x with rfl | rfl
    · simp
    · simp [neg_ne]
  right_inv b := by
    cases b
    · simp [neg_ne]
    · simp

instance instFiniteUnitSphereZero : Finite (unitSphere 0) := Finite.of_equiv _ zeroEquivBool.symm

instance instDiscreteTopologyUnitSphereZero : DiscreteTopology (unitSphere 0) := inferInstance

instance instTotallyDisconnectedSpaceUnitSphereZero : TotallyDisconnectedSpace (unitSphere 0) :=
  inferInstance

end unitSphere

end

section

open unitSphere

variable (C₀ : Type u) [Category.{v} C₀] [Preadditive C₀] [HasCoproducts.{0} C₀]
  [CategoryWithHomology C₀] (R₀ : C₀) {n : ℕ}

lemma isZero_singularHomology_awayFrom (v : unitSphere n) {k : ℕ} (hk : k ≠ 0) :
    IsZero (singularHomology C₀ R₀ (TopCat.of (awayFrom v)) k) :=
  isZero_singularHomology_of_contractibleSpace C₀ R₀ _ hk

def singularHomologyAwayFromAntipodalIso (v : unitSphere n) (k : ℕ) :
    singularHomology C₀ R₀ (TopCat.of ↥(awayFrom v ∩ awayFrom (-v))) k ≅
      singularHomology C₀ R₀ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) k :=
  singularHomologyIsoOfHomotopyEquiv C₀ R₀ (awayFromAntipodalHomotopyEquiv v) k

def singularHomologyAwayFromAntipodalIsoUnitSphere {m : ℕ} (v : unitSphere (m + 1)) (k : ℕ) :
    singularHomology C₀ R₀ (TopCat.of ↥(awayFrom v ∩ awayFrom (-v))) k ≅ singularHomology C₀ R₀ (TopCat.of (unitSphere m)) k :=
  singularHomologyAwayFromAntipodalIso C₀ R₀ v k

lemma isZero_singularHomology_unitSphere_zero {k : ℕ} (hk : k ≠ 0) :
    IsZero (singularHomology C₀ R₀ (TopCat.of (unitSphere 0)) k) :=
  isZero_singularHomology_of_totallyDisconnectedSpace C₀ R₀ _ hk

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
