import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonOpenCells
import Mathlib.Topology.MetricSpace.Isometry

open Set Metric Topology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

section

variable {m n k : ℕ} (h : m + n = k)

abbrev piSplitIsometryEquiv : (Fin k → ℝ) ≃ᵢ (Fin m → ℝ) × (Fin n → ℝ) := (Fin.appendIsometryOfEq h).symm

lemma piSplitIsometryEquiv_symm_zero : (piSplitIsometryEquiv h).symm ((0 : Fin m → ℝ), (0 : Fin n → ℝ)) = 0 := by
  subst h
  ext l
  simp only [piSplitIsometryEquiv, IsometryEquiv.symm_symm, Fin.appendIsometryOfEq_apply, Pi.zero_apply]
  simp [Fin.append, Fin.addCases]

lemma piSplitIsometryEquiv_zero : piSplitIsometryEquiv h (0 : Fin k → ℝ) = ((0 : Fin m → ℝ), (0 : Fin n → ℝ)) := by
  rw [← piSplitIsometryEquiv_symm_zero h, IsometryEquiv.apply_symm_apply]

lemma piSplitIsometryEquiv_image_ball :
    piSplitIsometryEquiv h '' ball (0 : Fin k → ℝ) 1 = ball (0 : Fin m → ℝ) 1 ×ˢ ball (0 : Fin n → ℝ) 1 := by
  rw [IsometryEquiv.image_ball, piSplitIsometryEquiv_zero, ball_prod_same]

lemma piSplitIsometryEquiv_image_closedBall :
    piSplitIsometryEquiv h '' closedBall (0 : Fin k → ℝ) 1 =
      closedBall (0 : Fin m → ℝ) 1 ×ˢ closedBall (0 : Fin n → ℝ) 1 := by
  rw [IsometryEquiv.image_closedBall, piSplitIsometryEquiv_zero, closedBall_prod_same]

lemma piSplitIsometryEquiv_image_sphere :
    piSplitIsometryEquiv h '' sphere (0 : Fin k → ℝ) 1 =
      sphere (0 : Fin m → ℝ) 1 ×ˢ closedBall (0 : Fin n → ℝ) 1 ∪
        closedBall (0 : Fin m → ℝ) 1 ×ˢ sphere (0 : Fin n → ℝ) 1 := by
  rw [IsometryEquiv.image_sphere, piSplitIsometryEquiv_zero, sphere_prod]

lemma piSplitIsometryEquiv_preimage_ball_prod :
    piSplitIsometryEquiv h ⁻¹' (ball (0 : Fin m → ℝ) 1 ×ˢ ball (0 : Fin n → ℝ) 1) = ball (0 : Fin k → ℝ) 1 := by
  rw [← piSplitIsometryEquiv_image_ball h, (piSplitIsometryEquiv h).injective.preimage_image]

lemma piSplitIsometryEquiv_mem_closedBall_prod {y : Fin k → ℝ} (hy : y ∈ closedBall (0 : Fin k → ℝ) 1) :
    piSplitIsometryEquiv h y ∈ closedBall (0 : Fin m → ℝ) 1 ×ˢ closedBall (0 : Fin n → ℝ) 1 := by
  rw [← piSplitIsometryEquiv_image_closedBall h]; exact mem_image_of_mem _ hy

end

section

variable (C : Set X) (E : Set Y) [CWComplex C] [CWComplex E]

def ProductCell (k : ℕ) : Type (max u v) :=
  {c : (Σ m, cell C m) × (Σ n, cell E n) // c.1.1 + c.2.1 = k}

variable {C E}

def productCellMap {k : ℕ} (c : ProductCell C E k) : PartialEquiv (Fin k → ℝ) (X × Y) :=
  (piSplitIsometryEquiv c.2).toEquiv.toPartialEquiv.trans ((map c.1.1.1 c.1.1.2).prod (map c.1.2.1 c.1.2.2))

omit [T2Space X] [T2Space Y] in
lemma productCellMap_apply {k : ℕ} (c : ProductCell C E k) (y : Fin k → ℝ) :
    productCellMap c y = (map c.1.1.1 c.1.1.2 (piSplitIsometryEquiv c.2 y).1, map c.1.2.1 c.1.2.2 (piSplitIsometryEquiv c.2 y).2) := rfl

omit [T2Space X] [T2Space Y] in
lemma productCellMap_source {k : ℕ} (c : ProductCell C E k) : (productCellMap c).source = ball 0 1 := by
  rw [productCellMap, PartialEquiv.trans_source, PartialEquiv.prod_source, source_eq, source_eq,
    Equiv.toPartialEquiv_source, univ_inter]
  exact piSplitIsometryEquiv_preimage_ball_prod c.2

omit [T2Space X] [T2Space Y] in
lemma productCellMap_target {k : ℕ} (c : ProductCell C E k) :
    (productCellMap c).target = (map c.1.1.1 c.1.1.2).target ×ˢ (map c.1.2.1 c.1.2.2).target := by
  rw [productCellMap, PartialEquiv.trans_target, PartialEquiv.prod_target, Equiv.toPartialEquiv_target]
  simp

omit [T2Space X] [T2Space Y] in
lemma productCellMap_image_of_image_eq_prod {k : ℕ} (c : ProductCell C E k) (s : Set (Fin k → ℝ)) (s₁ : Set (Fin c.1.1.1 → ℝ))
    (s₂ : Set (Fin c.1.2.1 → ℝ)) (hs : piSplitIsometryEquiv c.2 '' s = s₁ ×ˢ s₂) :
    productCellMap c '' s = (map c.1.1.1 c.1.1.2 '' s₁) ×ˢ (map c.1.2.1 c.1.2.2 '' s₂) := by
  have : (productCellMap c : (Fin k → ℝ) → X × Y) =
      (Prod.map (map c.1.1.1 c.1.1.2) (map c.1.2.1 c.1.2.2)) ∘ piSplitIsometryEquiv c.2 := rfl
  rw [this, image_comp, hs, prodMap_image_prod]

omit [T2Space X] [T2Space Y] in
lemma productCellMap_image_ball {k : ℕ} (c : ProductCell C E k) :
    productCellMap c '' ball 0 1 = openCell c.1.1.1 c.1.1.2 ×ˢ openCell c.1.2.1 c.1.2.2 :=
  productCellMap_image_of_image_eq_prod c _ _ _ (piSplitIsometryEquiv_image_ball c.2)

omit [T2Space X] [T2Space Y] in
lemma productCellMap_image_closedBall {k : ℕ} (c : ProductCell C E k) :
    productCellMap c '' closedBall 0 1 = closedCell c.1.1.1 c.1.1.2 ×ˢ closedCell c.1.2.1 c.1.2.2 :=
  productCellMap_image_of_image_eq_prod c _ _ _ (piSplitIsometryEquiv_image_closedBall c.2)

omit [T2Space X] [T2Space Y] in
lemma productCellMap_image_sphere {k : ℕ} (c : ProductCell C E k) :
    productCellMap c '' sphere 0 1 =
      cellFrontier c.1.1.1 c.1.1.2 ×ˢ closedCell c.1.2.1 c.1.2.2 ∪
        closedCell c.1.1.1 c.1.1.2 ×ˢ cellFrontier c.1.2.1 c.1.2.2 := by
  have : (productCellMap c : (Fin k → ℝ) → X × Y) =
      (Prod.map (map c.1.1.1 c.1.1.2) (map c.1.2.1 c.1.2.2)) ∘ piSplitIsometryEquiv c.2 := rfl
  rw [this, image_comp, piSplitIsometryEquiv_image_sphere, image_union, prodMap_image_prod, prodMap_image_prod]
  rfl

omit [T2Space X] [T2Space Y] in
lemma continuousOn_productCellMap {k : ℕ} (c : ProductCell C E k) :
    ContinuousOn (productCellMap c) (closedBall 0 1) := by
  have : (productCellMap c : (Fin k → ℝ) → X × Y) =
      (Prod.map (map c.1.1.1 c.1.1.2) (map c.1.2.1 c.1.2.2)) ∘ piSplitIsometryEquiv c.2 := rfl
  rw [this]
  exact ((continuousOn c.1.1.1 c.1.1.2).prodMap (continuousOn c.1.2.1 c.1.2.2)).comp
    (piSplitIsometryEquiv c.2).continuous.continuousOn (fun y hy => piSplitIsometryEquiv_mem_closedBall_prod c.2 hy)

omit [T2Space X] [T2Space Y] in
lemma continuousOn_productCellMap_symm {k : ℕ} (c : ProductCell C E k) :
    ContinuousOn (productCellMap c).symm (productCellMap c).target := by
  rw [productCellMap_target]
  have : ((productCellMap c).symm : X × Y → (Fin k → ℝ)) =
      (piSplitIsometryEquiv c.2).symm ∘ (Prod.map (map c.1.1.1 c.1.1.2).symm (map c.1.2.1 c.1.2.2).symm) := rfl
  rw [this]
  exact (piSplitIsometryEquiv c.2).symm.continuous.comp_continuousOn
    ((continuousOn_symm c.1.1.1 c.1.1.2).prodMap (continuousOn_symm c.1.2.1 c.1.2.2))

variable (C E)

omit [T2Space X] [T2Space Y] in
lemma pairwiseDisjoint_productCellMap_image_ball :
    (univ : Set (Σ k, ProductCell C E k)).PairwiseDisjoint (fun c ↦ productCellMap c.2 '' ball 0 1) := by
  rintro ⟨k, ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩⟩ - ⟨k', ⟨⟨⟨m', i'⟩, ⟨n', j'⟩⟩, hk'⟩⟩ - hne
  simp only [Function.onFun]
  erw [productCellMap_image_ball, productCellMap_image_ball]
  by_cases h₁ : (⟨m, i⟩ : Σ m, cell C m) = ⟨m', i'⟩
  · by_cases h₂ : (⟨n, j⟩ : Σ n, cell E n) = ⟨n', j'⟩
    · exfalso; apply hne
      simp only at hk hk'
      cases h₁; cases h₂; subst hk; subst hk'; rfl
    · exact Disjoint.set_prod_right (disjoint_openCell_of_ne h₂) _ _
  · exact Disjoint.set_prod_left (disjoint_openCell_of_ne h₁) _ _

lemma mapsTo_productCellMap_sphere {k : ℕ} (c : ProductCell C E k) :
    MapsTo (productCellMap c) (sphere 0 1) (⋃ (l < k) (d : ProductCell C E l), productCellMap d '' closedBall 0 1) := by
  obtain ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩ := c
  intro y hy
  have hk' : m + n = k := hk
  have hmem : productCellMap ⟨(⟨m, i⟩, ⟨n, j⟩), hk⟩ y ∈ _ := mem_image_of_mem _ hy
  erw [productCellMap_image_sphere] at hmem
  simp only at hmem
  simp only [mem_iUnion, productCellMap_image_closedBall, exists_prop]
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' := cellFrontier_subset_skeletonLT m i h1
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at h1'
    simp only [mem_iUnion, exists_prop] at h1'
    obtain ⟨m', hm', i', hi'⟩ := h1'
    refine ⟨m' + n, by norm_cast at hm'; omega, ⟨(⟨m', i'⟩, ⟨n, j⟩), rfl⟩, ?_⟩
    exact ⟨openCell_subset_closedCell _ _ hi', h2⟩
  · have h2' := cellFrontier_subset_skeletonLT n j h2
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at h2'
    simp only [mem_iUnion, exists_prop] at h2'
    obtain ⟨n', hn', j', hj'⟩ := h2'
    refine ⟨m + n', by norm_cast at hn'; omega, ⟨(⟨m, i⟩, ⟨n', j'⟩), rfl⟩, ?_⟩
    exact ⟨h1, openCell_subset_closedCell _ _ hj'⟩

omit [T2Space X] [T2Space Y] in
lemma iUnion_productCellMap_image_closedBall :
    ⋃ (k : ℕ) (c : ProductCell C E k), productCellMap c '' closedBall 0 1 = C ×ˢ E := by
  ext ⟨x, y⟩
  simp only [mem_iUnion, productCellMap_image_closedBall, mem_prod]
  constructor
  · rintro ⟨k, c, hx, hy⟩
    exact ⟨closedCell_subset_complex _ _ hx, closedCell_subset_complex _ _ hy⟩
  · rintro ⟨hx, hy⟩
    rw [← CWComplex.union (C := C)] at hx
    rw [← CWComplex.union (C := E)] at hy
    simp only [mem_iUnion] at hx hy
    obtain ⟨m, i, hi⟩ := hx
    obtain ⟨n, j, hj⟩ := hy
    exact ⟨m + n, ⟨(⟨m, i⟩, ⟨n, j⟩), rfl⟩, hi, hj⟩

variable [RelCWComplex.Finite C] [RelCWComplex.Finite E]

instance instFiniteProductCell (k : ℕ) : Finite (ProductCell C E k) := by
  haveI : Finite (Σ m, cell C m) := finite_cells_of_finite (C := C)
  haveI : Finite (Σ n, cell E n) := finite_cells_of_finite (C := E)
  exact Subtype.finite

omit [T2Space X] [T2Space Y] in
lemma eventually_isEmpty_productCell : ∀ᶠ k in Filter.atTop, IsEmpty (ProductCell C E k) := by
  have hC := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅)
  have hE := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := E) (D := ∅)
  rw [Filter.eventually_atTop] at hC hE ⊢
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hE
  refine ⟨a + b, fun k hk => ⟨fun c => ?_⟩⟩
  obtain ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hmn⟩ := c
  simp only at hmn
  by_cases hm : a ≤ m
  · exact (ha m hm).false i
  · exact (hb n (by omega)).false j

instance instCWComplexSetProd : CWComplex (C ×ˢ E) :=
  CWComplex.mkFinite (C ×ˢ E) (ProductCell C E) (fun _ c => productCellMap c)
    (eventually_isEmpty_productCell C E) (instFiniteProductCell C E)
    (fun _ c => productCellMap_source c) (fun _ c => continuousOn_productCellMap c)
    (fun _ c => continuousOn_productCellMap_symm c) (pairwiseDisjoint_productCellMap_image_ball C E)
    (fun _ c => mapsTo_productCellMap_sphere C E c) (iUnion_productCellMap_image_closedBall C E)

instance instRelCWComplexFiniteSetProd : RelCWComplex.Finite (C ×ˢ E) :=
  CWComplex.finite_mkFinite (C ×ˢ E) (ProductCell C E) (fun _ c => productCellMap c)
    (eventually_isEmpty_productCell C E) (instFiniteProductCell C E)
    (fun _ c => productCellMap_source c) (fun _ c => continuousOn_productCellMap c)
    (fun _ c => continuousOn_productCellMap_symm c) (pairwiseDisjoint_productCellMap_image_ball C E)
    (fun _ c => mapsTo_productCellMap_sphere C E c) (iUnion_productCellMap_image_closedBall C E)

lemma cell_prod_eq_productCell (k : ℕ) : cell (C ×ˢ E) k = ProductCell C E k := rfl

lemma map_prod_eq_productCellMap {k : ℕ} (c : ProductCell C E k) : map (C := C ×ˢ E) k c = productCellMap c := rfl

end

section

variable {Z : Type*} [TopologicalSpace Z]

@[reducible] def cwComplexOfEq (C E : Set Z) [CWComplex C] (h : C = E) : CWComplex E where
  cell := cell C
  map := map
  source_eq := source_eq
  continuousOn := continuousOn
  continuousOn_symm := continuousOn_symm
  pairwiseDisjoint' := RelCWComplex.pairwiseDisjoint'
  mapsTo' := CWComplex.mapsTo
  closed' A hA := CWComplex.closed' A (h ▸ hA)
  union' := h ▸ CWComplex.union

lemma finite_cwComplexOfEq (C E : Set Z) [CWComplex C] [RelCWComplex.Finite C] (h : C = E) :
    letI := cwComplexOfEq C E h
    RelCWComplex.Finite E :=
  letI := cwComplexOfEq C E h
  { eventually_isEmpty_cell := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C)
    finite_cell := fun n => RelCWComplex.FiniteType.finite_cell (C := C) n }

end

section

variable (X Y) [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]
  [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)]

instance instCWComplexUnivProd : CWComplex (univ : Set (X × Y)) :=
  cwComplexOfEq ((univ : Set X) ×ˢ (univ : Set Y)) univ univ_prod_univ

instance instRelCWComplexFiniteUnivProd : RelCWComplex.Finite (univ : Set (X × Y)) :=
  finite_cwComplexOfEq ((univ : Set X) ×ˢ (univ : Set Y)) univ univ_prod_univ

lemma cell_univ_prod (k : ℕ) : cell (univ : Set (X × Y)) k = ProductCell (univ : Set X) (univ : Set Y) k := rfl

lemma openCell_univ_prod {k : ℕ} (c : ProductCell (univ : Set X) (univ : Set Y) k) :
    openCell (C := (univ : Set (X × Y))) k c = openCell c.1.1.1 c.1.1.2 ×ˢ openCell c.1.2.1 c.1.2.2 :=
  productCellMap_image_ball c

lemma mk_mem_skeletonLT_add_sub_one {a b : ℕ} {x : X} {y : Y} (hx : x ∈ (skeletonLT (univ : Set X) a : Set X))
    (hy : y ∈ (skeletonLT (univ : Set Y) b : Set Y)) :
    (x, y) ∈ (skeletonLT (univ : Set (X × Y)) (a + b - 1 : ℕ) : Set (X × Y)) := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx hy ⊢
  simp only [mem_iUnion, exists_prop] at hx hy ⊢
  obtain ⟨m, hm, i, hi⟩ := hx
  obtain ⟨k, hk, j, hj⟩ := hy
  have hm' : m < a := by exact_mod_cast hm
  have hk' : k < b := by exact_mod_cast hk
  refine ⟨m + k, by exact_mod_cast (by omega : m + k < a + b - 1), ⟨(⟨m, i⟩, ⟨k, j⟩), rfl⟩, ?_⟩
  erw [openCell_univ_prod]; exact ⟨hi, hj⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
