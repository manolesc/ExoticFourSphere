import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CylinderRetractionOfCells
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ChartwiseCellHomotopy

open Set Metric Topology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

def IsCellularOn (f : C(X, Y)) (B : Set X) : Prop :=
  ∀ n : ℕ, f '' (B ∩ (skeletonLT (univ : Set X) n : Set X)) ⊆ (skeletonLT (univ : Set Y) n : Set Y)

def IsCellular (f : C(X, Y)) : Prop :=
  ∀ n : ℕ, f '' (skeletonLT (univ : Set X) n : Set X) ⊆ (skeletonLT (univ : Set Y) n : Set Y)

lemma isCellularOn_empty (f : C(X, Y)) : IsCellularOn f ∅ := fun n => by simp

def IsCellularUpTo (f : C(X, Y)) (n : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ n → f '' (skeletonLT (univ : Set X) m : Set X) ⊆ (skeletonLT (univ : Set Y) m : Set Y)

lemma isCellularUpTo_zero (f : C(X, Y)) : IsCellularUpTo f 0 := by
  intro m hm
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  have h0 : (skeletonLT (univ : Set X) ((0 : ℕ) : ℕ∞) : Set X) = ∅ := CWComplex.skeletonLT_zero_eq_empty
  rw [h0, image_empty]; exact empty_subset _

lemma IsCellularUpTo.isCellular_of_skeletonLT_eq_univ {f : C(X, Y)} {d : ℕ}
    (hd : (skeletonLT (univ : Set X) d : Set X) = univ) (h : IsCellularUpTo f d) : IsCellular f := by
  intro m
  by_cases hm : m ≤ d
  · exact h m hm
  · push Not at hm
    calc f '' (skeletonLT (univ : Set X) m : Set X) ⊆ f '' univ := image_mono (subset_univ _)
      _ = f '' (skeletonLT (univ : Set X) d : Set X) := by rw [hd]
      _ ⊆ (skeletonLT (univ : Set Y) d : Set Y) := h d le_rfl
      _ ⊆ (skeletonLT (univ : Set Y) m : Set Y) := skeletonLT_mono (by exact_mod_cast hm.le)

omit [T2Space X] in
def subcomplexUnion (A B : RelCWComplex.Subcomplex (univ : Set X)) : RelCWComplex.Subcomplex (univ : Set X) where
  carrier := (A : Set X) ∪ (B : Set X)
  I n := A.I n ∪ B.I n
  closed' := A.closed.union B.closed
  union' := by
    rw [← A.union, ← B.union]
    simp only [empty_union]
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, ⟨j, hj | hj⟩, hx⟩
      · exact Or.inl ⟨n, ⟨j, hj⟩, hx⟩
      · exact Or.inr ⟨n, ⟨j, hj⟩, hx⟩
    · rintro (⟨n, ⟨j, hj⟩, hx⟩ | ⟨n, ⟨j, hj⟩, hx⟩)
      · exact ⟨n, ⟨j, Or.inl hj⟩, hx⟩
      · exact ⟨n, ⟨j, Or.inr hj⟩, hx⟩

omit [T2Space X] in
@[simp] lemma coe_subcomplexUnion (A B : RelCWComplex.Subcomplex (univ : Set X)) :
    (subcomplexUnion A B : Set X) = (A : Set X) ∪ B := rfl

omit [T2Space X] in
@[simp] lemma subcomplexUnion_I (A B : RelCWComplex.Subcomplex (univ : Set X)) (n : ℕ) :
    (subcomplexUnion A B).I n = A.I n ∪ B.I n := rfl

section

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

def _root_.ContinuousMap.HomotopyRel.mono {f g : C(α, β)} {S T : Set α} (F : f.HomotopyRel g S)
    (h : T ⊆ S) : f.HomotopyRel g T where
  toHomotopy := F.toHomotopy
  prop' t x hx := F.prop' t x (h hx)

def homotopyRelOfProdMap (f : C(α, β)) (E : C(α × unitInterval, β)) (h0 : ∀ x, E (x, 0) = f x)
    (S : Set α) (hS : ∀ x ∈ S, ∀ t, E (x, t) = f x) :
    f.HomotopyRel ⟨fun x => E (x, 1), E.continuous.comp (continuous_id.prodMk continuous_const)⟩ S where
  toFun p := E (p.2, p.1)
  continuous_toFun := E.continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left := h0
  map_one_left _ := rfl
  prop' t x hx := hS x hx t

end

section

variable [RelCWComplex.Finite (univ : Set X)]

abbrev SupNormClosedUnitBall (n : ℕ) : Type := (closedBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ))

def compCharacteristicMap (g : C(X, Y)) (n : ℕ) (i : cell (univ : Set X) n) : C(SupNormClosedUnitBall n, Y) :=
  ⟨fun y => g (map n i y), g.continuous.comp (continuousOn n i).restrict⟩

omit [T2Space X] [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set X)] in
@[simp] lemma compCharacteristicMap_apply (g : C(X, Y)) (n : ℕ) (i : cell (univ : Set X) n) (y : SupNormClosedUnitBall n) :
    compCharacteristicMap g n i y = g (map n i y) := rfl

theorem exists_homotopyRel_union_skeletonLT_mapsTo_succ (A : RelCWComplex.Subcomplex (univ : Set X)) (f g : C(X, Y)) (n : ℕ)
    (hgf : ∀ x ∈ (A : Set X), g x = f x) (hA : IsCellularOn f A)
    (hg : g '' (skeletonLT (univ : Set X) n : Set X) ⊆ (skeletonLT (univ : Set Y) n : Set Y))
    (cellData : ∀ i : cell (univ : Set X) n, i ∉ A.I n →
      ∃ (φ' : C(SupNormClosedUnitBall n, Y)) (_ : (compCharacteristicMap g n i).HomotopyRel φ' (Subtype.val ⁻¹' sphere 0 1)),
        ∀ y, φ' y ∈ (skeletonLT (univ : Set Y) (n + 1) : Set Y)) :
    ∃ (g' : C(X, Y)) (_ : g.HomotopyRel g' ((A : Set X) ∪ (skeletonLT (univ : Set X) n : Set X))),
      g' '' (skeletonLT (univ : Set X) (n + 1) : Set X) ⊆ (skeletonLT (univ : Set Y) (n + 1) : Set Y) := by
  classical
  have cellData' : ∀ i : cell (univ : Set X) n, ∃ (φ' : C(SupNormClosedUnitBall n, Y))
      (Φ : (compCharacteristicMap g n i).HomotopyRel φ' (Subtype.val ⁻¹' sphere 0 1)),
      i ∉ A.I n → ∀ y, φ' y ∈ (skeletonLT (univ : Set Y) (n + 1) : Set Y) := by
    intro i
    by_cases hi : i ∈ A.I n
    · exact ⟨compCharacteristicMap g n i, ContinuousMap.HomotopyRel.refl _ _, fun h => absurd hi h⟩
    · obtain ⟨φ', Φ, h⟩ := cellData i hi
      exact ⟨φ', Φ, fun _ => h⟩
  choose φ' Φ hφ' using cellData'
  let G : X → unitInterval → Y := fun x t =>
    if h : ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ), y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = x
    then Φ h.choose (t, ⟨h.choose_spec.choose, ball_subset_closedBall h.choose_spec.choose_spec.1⟩)
    else g x
  have hG_not : ∀ x t, (¬ ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ),
      y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = x) → G x t = g x := by
    intro x t h; simp only [G, dif_neg h]
  have hG_rel : ∀ x ∈ (A : Set X) ∪ (skeletonLT (univ : Set X) n : Set X), ∀ t, G x t = g x := by
    intro x hx t
    apply hG_not
    rintro ⟨i, y, hy, hi, rfl⟩
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp (A.disjoint_openCell_subcomplex_of_not_mem hi) ⟨y, hy, rfl⟩ hx
    · exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) hx ⟨y, hy, rfl⟩
  have hG_cell : ∀ (i : cell (univ : Set X) n), i ∉ A.I n → ∀ (y : SupNormClosedUnitBall n) (t : unitInterval),
      G (map n i y) t = Φ i (t, y) := by
    intro i hi y t
    rcases (mem_closedBall.mp y.2).lt_or_eq with hlt | heq
    · have hyb : (y : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := mem_ball.mpr hlt
      have h : ∃ (j : cell (univ : Set X) n) (y' : Fin n → ℝ),
          y' ∈ ball (0 : Fin n → ℝ) 1 ∧ j ∉ A.I n ∧ map n j y' = map n i y := ⟨i, y, hyb, hi, rfl⟩
      simp only [G, dif_pos h]
      obtain ⟨hij, hyy⟩ := eq_of_map_eq_map h.choose_spec.choose_spec.1 hyb
        h.choose_spec.choose_spec.2.2
      have hyy' : (⟨h.choose_spec.choose, ball_subset_closedBall h.choose_spec.choose_spec.1⟩ : SupNormClosedUnitBall n) = y :=
        Subtype.ext hyy
      rw [hyy', hij]
    · have hS : y ∈ (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (SupNormClosedUnitBall n)) := by simpa using heq
      have hfr : map n i y ∈ (skeletonLT (univ : Set X) n : Set X) :=
        cellFrontier_subset_skeletonLT n i ⟨y, by simpa using heq, rfl⟩
      rw [hG_rel _ (Or.inr hfr)]
      have := (Φ i).eq_fst t hS
      simpa using this.symm
  let B := subcomplexUnion A (skeletonLT (univ : Set X) (n + 1))
  have hBcoe : (B : Set X) = (A : Set X) ∪ (skeletonLT (univ : Set X) (n + 1) : Set X) := rfl
  have hGcont : Continuous (fun p : B × unitInterval => G (p.1 : X) p.2) := by
    let K : Option (cell (univ : Set X) n) → Set (B × unitInterval)
      | none => {p | (p.1 : X) ∈ (A : Set X) ∪ (skeletonLT (univ : Set X) n : Set X)}
      | some i => {p | (p.1 : X) ∈ closedCell n i}
    have hval : Continuous (fun p : B × unitInterval => (p.1 : X)) := by fun_prop
    refine LocallyFinite.continuous (f := K) (locallyFinite_of_finite K) ?_ ?_ ?_
    · refine eq_univ_of_forall fun p => ?_
      have hp : (p.1 : X) ∈ (B : Set X) := p.1.2
      rw [hBcoe] at hp
      rcases hp with hp | hp
      · exact mem_iUnion.mpr ⟨none, Or.inl hp⟩
      · rw [← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hp
        rcases hp with hp | hp
        · exact mem_iUnion.mpr ⟨none, Or.inr hp⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
          exact mem_iUnion.mpr ⟨some i, hi⟩
    · rintro (_ | i)
      · exact (A.closed.union (skeletonLT (univ : Set X) n).closed).preimage hval
      · exact isClosed_closedCell.preimage hval
    · rintro (_ | i)
      · exact (g.continuous.comp hval).continuousOn.congr fun p hp => hG_rel _ hp _
      · by_cases hi : i ∈ A.I n
        · refine (g.continuous.comp hval).continuousOn.congr fun p hp => ?_
          exact hG_rel _ (Or.inl (A.closedCell_subset_of_mem hi hp)) _
        · rw [continuousOn_iff_continuous_restrict]
          let θ : K (some i) → closedCell n i × unitInterval := fun p => (⟨(p.1.1 : X), p.2⟩, p.1.2)
          have hθ : Continuous θ := by fun_prop
          have hq : Continuous (fun p : closedCell n i × unitInterval => G (p.1 : X) p.2) := by
            apply (isQuotientMap_closedBallToClosedCell n i).continuous_lift_prod_left
            have : (fun p : SupNormClosedUnitBall n × unitInterval => G ((closedBallToClosedCell n i p.1 : closedCell n i) : X) p.2) =
                fun p => Φ i (p.2, p.1) := by
              funext p; exact hG_cell i hi p.1 p.2
            rw [this]; fun_prop
          exact hq.comp hθ
  let Gc : C(B × unitInterval, Y) := ⟨fun p => G (p.1 : X) p.2, hGcont⟩
  have hGc0 : ∀ b : B, Gc (b, 0) = g b := by
    intro b
    show G b 0 = g b
    by_cases h : ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ),
        y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = b
    · obtain ⟨i, y, hy, hi, hb⟩ := h
      rw [← hb, hG_cell i hi ⟨y, ball_subset_closedBall hy⟩ 0]
      simp
    · exact hG_not _ _ h
  let E := homotopyExtension B g Gc hGc0
  have hE_rel : ∀ x ∈ (A : Set X) ∪ (skeletonLT (univ : Set X) n : Set X), ∀ t, E (x, t) = g x := by
    intro x hx t
    have hxB : x ∈ (B : Set X) := by
      rw [hBcoe]
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (skeletonLT_mono (by exact_mod_cast Nat.le_succ n) hx)
    have := homotopyExtension_apply_of_mem B g Gc hGc0 ⟨x, hxB⟩ t
    rw [this]
    exact hG_rel x hx t
  refine ⟨_, homotopyRelOfProdMap g E (homotopyExtension_apply_zero B g Gc hGc0) _ hE_rel, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [ContinuousMap.coe_mk]
  have hxB : x ∈ (B : Set X) := by rw [hBcoe]; exact Or.inr hx
  rw [show E (x, 1) = Gc (⟨x, hxB⟩, 1) from homotopyExtension_apply_of_mem B g Gc hGc0 ⟨x, hxB⟩ 1]
  show G x 1 ∈ _
  by_cases h : ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ),
      y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = x
  · obtain ⟨i, y, hy, hi, rfl⟩ := h
    rw [hG_cell i hi ⟨y, ball_subset_closedBall hy⟩ 1]
    have := hφ' i hi ⟨y, ball_subset_closedBall hy⟩
    simpa using this
  · rw [hG_not _ _ h]
    rw [← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
    rcases hx with hx | hx
    · exact skeletonLT_mono (by exact_mod_cast Nat.le_succ n) (hg ⟨x, hx, rfl⟩)
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
      · by_cases hi : i ∈ A.I n
        · have hxA : map n i y ∈ (A : Set X) := A.openCell_subset_of_mem hi ⟨y, mem_ball.mpr hlt, rfl⟩
          rw [hgf _ hxA]
          exact hA (n + 1) ⟨_, ⟨hxA, closedCell_subset_skeletonLT n i ⟨y, hy, rfl⟩⟩, rfl⟩
        · exact absurd ⟨i, y, mem_ball.mpr hlt, hi, rfl⟩ h
      · exact skeletonLT_mono (by exact_mod_cast Nat.le_succ n)
          (hg ⟨_, cellFrontier_subset_skeletonLT n i ⟨y, by simpa using heq, rfl⟩, rfl⟩)

end

section

variable [RelCWComplex.Finite (univ : Set X)]

def CellularBallCompression (Y : Type v) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)] : Prop :=
  ∀ (n : ℕ) (φ : C(SupNormClosedUnitBall n, Y)),
    (∀ y : SupNormClosedUnitBall n, (y : Fin n → ℝ) ∈ sphere (0 : Fin n → ℝ) 1 → φ y ∈ (skeletonLT (univ : Set Y) n : Set Y)) →
    ∃ (φ' : C(SupNormClosedUnitBall n, Y)) (_ : φ.HomotopyRel φ' (Subtype.val ⁻¹' sphere 0 1)),
      ∀ y, φ' y ∈ (skeletonLT (univ : Set Y) (n + 1) : Set Y)

theorem exists_homotopyRel_isCellularUpTo (hY : CellularBallCompression Y) (A : RelCWComplex.Subcomplex (univ : Set X))
    (f : C(X, Y)) (hA : IsCellularOn f A) (n : ℕ) :
    ∃ (g : C(X, Y)) (_ : f.HomotopyRel g (A : Set X)), IsCellularUpTo g n := by
  induction n with
  | zero => exact ⟨f, ContinuousMap.HomotopyRel.refl _ _, isCellularUpTo_zero f⟩
  | succ n ih =>
    obtain ⟨g, H, hg⟩ := ih
    have hgf : ∀ x ∈ (A : Set X), g x = f x := fun x hx => (H.eq_snd 0 hx).symm.trans (H.eq_fst 0 hx)
    have hgn := hg n le_rfl
    obtain ⟨g', K, hg'⟩ := exists_homotopyRel_union_skeletonLT_mapsTo_succ A f g n hgf hA hgn (fun i _ => by
      refine hY n (compCharacteristicMap g n i) fun y hy => ?_
      exact hgn ⟨_, cellFrontier_subset_skeletonLT n i ⟨y, hy, rfl⟩, rfl⟩)
    refine ⟨g', H.trans (K.mono subset_union_left), fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      rintro _ ⟨x, hx, rfl⟩
      have hxn : x ∈ (skeletonLT (univ : Set X) n : Set X) := skeletonLT_mono (by exact_mod_cast hmn) hx
      have : g' x = g x := (K.eq_snd 0 (Or.inr hxn)).symm.trans (K.eq_fst 0 (Or.inr hxn))
      rw [this]
      exact hg m hmn ⟨x, hx, rfl⟩
    · rw [Nat.cast_succ]; exact hg'

theorem exists_homotopyRel_isCellular_of_cellularBallCompression (hY : CellularBallCompression Y)
    (A : RelCWComplex.Subcomplex (univ : Set X)) (f : C(X, Y)) (hA : IsCellularOn f A) :
    ∃ (g : C(X, Y)) (_ : f.HomotopyRel g (A : Set X)), IsCellular g := by
  obtain ⟨d, hd⟩ := exists_skeletonLT_eq_univ X
  obtain ⟨g, H, hg⟩ := exists_homotopyRel_isCellularUpTo hY A f hA d
  exact ⟨g, H, hg.isCellular_of_skeletonLT_eq_univ hd⟩

end

section

variable [RelCWComplex.Finite (univ : Set Y)]

abbrev SkeletonSpace (Y : Type v) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)] (k : ℕ) : Type v :=
  (skeletonLT (univ : Set Y) (k + 1) : Set Y)

def openCellInSkeleton (k : ℕ) (j : cell (univ : Set Y) k) : Set (SkeletonSpace Y k) := Subtype.val ⁻¹' openCell k j

omit [RelCWComplex.Finite (univ : Set Y)] in
lemma isOpen_openCellInSkeleton (k : ℕ) (j : cell (univ : Set Y) k) : IsOpen (openCellInSkeleton (Y := Y) k j) :=
  isOpen_preimage_openCell_skeletonLT_succ univ k j

def openCellInSkeletonHomeomorph (k : ℕ) (j : cell (univ : Set Y) k) : openCellInSkeleton (Y := Y) k j ≃ₜ openCell k j where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, openCell_subset_skeletonLT k j y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def openCellInSkeletonHomeomorphBall (k : ℕ) (j : cell (univ : Set Y) k) :
    openCellInSkeleton (Y := Y) k j ≃ₜ ball (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  (openCellInSkeletonHomeomorph k j).trans (l2NormBallHomeomorphOpenCell univ k j).symm

omit [RelCWComplex.Finite (univ : Set Y)] in
lemma openCellInSkeletonHomeomorphBall_symm_zero_coe (k : ℕ) (j : cell (univ : Set Y) k) :
    (((openCellInSkeletonHomeomorphBall (Y := Y) k j).symm ⟨0, mem_ball_self one_pos⟩ : openCellInSkeleton (Y := Y) k j) : SkeletonSpace Y k).1 =
      map k j 0 := by
  exact l2NormBallHomeomorphOpenCell_zero univ k j

theorem exists_homotopyRel_skeletonSpace_into_skeletonLT {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ}
    (ι : C(D, Fin n → ℝ)) (hι : Function.Injective ι) {k : ℕ} (hnk : n < k) (ψ : C(D, SkeletonSpace Y k)) :
    ∃ (ψ₁ : C(D, SkeletonSpace Y k)) (_ : ψ.HomotopyRel ψ₁ {x | ((ψ x : SkeletonSpace Y k) : Y) ∈ (skeletonLT (univ : Set Y) k : Set Y)}),
      ∀ x, ((ψ₁ x : SkeletonSpace Y k) : Y) ∈ (skeletonLT (univ : Set Y) k : Set Y) := by
  classical
  set R : Set D := {x | ((ψ x : SkeletonSpace Y k) : Y) ∈ (skeletonLT (univ : Set Y) k : Set Y)} with hR
  have key : ∀ s : Finset (cell (univ : Set Y) k), ∃ (ψ' : C(D, SkeletonSpace Y k)) (_ : ψ.HomotopyRel ψ' R),
      ∀ j ∈ s, ∀ x, ((ψ' x : SkeletonSpace Y k) : Y) ≠ map k j 0 := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨ψ, ContinuousMap.HomotopyRel.refl _ _, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨ψ', H', hmiss⟩ := ih
      obtain ⟨ψ'', H'', hkeep, hcentre⟩ := exists_homotopyRel_forall_apply_ne_chartCentre ι hι
        (isOpen_openCellInSkeleton k j) (openCellInSkeletonHomeomorphBall k j) hnk ψ'
      have hRsub : R ⊆ {x | ψ' x ∉ openCellInSkeleton (Y := Y) k j} := by
        intro x hx hxe
        have h1 : ψ' x = ψ x := (H'.fst_eq_snd hx).symm
        rw [h1] at hxe
        exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) hx hxe
      refine ⟨ψ'', H'.trans (H''.mono hRsub), ?_⟩
      intro j' hj' x
      rcases Finset.mem_insert.mp hj' with rfl | hj's
      · intro h
        apply hcentre x
        ext
        rw [h, openCellInSkeletonHomeomorphBall_symm_zero_coe]
      · by_cases hxe : ψ' x ∈ openCellInSkeleton (Y := Y) k j
        · have hmem : ψ'' x ∈ openCellInSkeleton (Y := Y) k j := by
            have := hkeep 1 x hxe
            rwa [ContinuousMap.HomotopyWith.apply_one] at this
          intro h
          have hne : j' ≠ j := by rintro rfl; exact hj hj's
          have hd := disjoint_openCell_of_ne (C := (univ : Set Y)) (i := j) (j := j') (by simp [Ne.symm hne])
          exact Set.disjoint_left.mp hd hmem (h ▸ map_zero_mem_openCell k j')
        · have : ψ'' x = ψ' x := (H''.fst_eq_snd (show x ∈ {x | ψ' x ∉ openCellInSkeleton k j} from hxe)).symm
          rw [this]
          exact hmiss j' hj's x
  haveI : Fintype (cell (univ : Set Y) k) := Fintype.ofFinite _
  obtain ⟨ψ', H', hmiss⟩ := key Finset.univ
  have hmem : ∀ x, ((ψ' x : SkeletonSpace Y k) : Y) ∈ skeletonMinusCellCenters (univ : Set Y) k := fun x =>
    ⟨(ψ' x).2, by
      simp only [mem_iUnion, mem_singleton_iff, not_exists]
      exact fun j => hmiss j (Finset.mem_univ j) x⟩
  let c : C(D, skeletonMinusCellCenters (univ : Set Y) k) := ⟨fun x => ⟨_, hmem x⟩, by fun_prop⟩
  let ψ₁ : C(D, SkeletonSpace Y k) :=
    ⟨fun x => ⟨(skeletonRetraction univ k (c x) : Y), skeletonLT_mono (by exact_mod_cast Nat.le_succ k)
      (skeletonRetraction univ k (c x)).2⟩,
      (continuous_subtype_val.comp ((skeletonRetraction univ k).continuous.comp c.continuous)).subtype_mk _⟩
  let F : ψ'.HomotopyRel ψ₁ R :=
    { toFun := fun p => ⟨(radialDeformation univ k (c p.2, p.1) : Y),
        skeletonMinusCellCenters_subset_skeletonLT_succ k (radialDeformation univ k (c p.2, p.1)).2⟩
      continuous_toFun := (continuous_subtype_val.comp ((radialDeformation univ k).continuous.comp
        ((c.continuous.comp continuous_snd).prodMk continuous_fst))).subtype_mk _
      map_zero_left := fun x => by ext; simp [c]
      map_one_left := fun x => Subtype.ext rfl
      prop' := fun t x hx => by
        ext
        have h1 : ((ψ' x : SkeletonSpace Y k) : Y) ∈ (skeletonLT (univ : Set Y) k : Set Y) := by
          rw [← H'.fst_eq_snd hx]; exact hx
        simp only [ContinuousMap.coe_mk, radialDeformation_apply_coe, c]
        exact radialDeformationFun_of_mem_skeletonLT _ h1 }
  exact ⟨ψ₁, H'.trans F, fun x => (skeletonRetraction univ k (c x)).2⟩

theorem cellularBallCompression_of_finite : CellularBallCompression Y := by
  intro n φ hφ
  obtain ⟨d, hd⟩ := exists_skeletonLT_eq_univ Y
  let S : Set (SupNormClosedUnitBall n) := Subtype.val ⁻¹' sphere 0 1
  let P : ℕ → Prop := fun k => ∃ (φ' : C(SupNormClosedUnitBall n, Y)) (_ : φ.HomotopyRel φ' S),
    ∀ y, φ' y ∈ (skeletonLT (univ : Set Y) k : Set Y)
  have htop : P (max d (n + 1)) := ⟨φ, ContinuousMap.HomotopyRel.refl _ _, fun y => by
    have : φ y ∈ (skeletonLT (univ : Set Y) d : Set Y) := by rw [hd]; exact mem_univ _
    exact skeletonLT_mono (by exact_mod_cast le_max_left d (n + 1)) this⟩
  have hstep : ∀ k < max d (n + 1), n + 1 ≤ k → P (k + 1) → P k := by
    intro k _ hk ⟨φ', H, hφ'⟩
    let ψ : C(SupNormClosedUnitBall n, SkeletonSpace Y k) := ⟨fun y => ⟨φ' y, by exact_mod_cast hφ' y⟩, by fun_prop⟩
    obtain ⟨ψ₁, G, hψ₁⟩ := exists_homotopyRel_skeletonSpace_into_skeletonLT
      ⟨Subtype.val, continuous_subtype_val⟩ Subtype.val_injective (by omega) ψ
    have hSR : S ⊆ {x | ((ψ x : SkeletonSpace Y k) : Y) ∈ (skeletonLT (univ : Set Y) k : Set Y)} := by
      intro y hy
      have : φ' y ∈ (skeletonLT (univ : Set Y) k : Set Y) := by
        rw [← H.fst_eq_snd hy]
        exact skeletonLT_mono (by exact_mod_cast (by omega : n ≤ k)) (hφ y hy)
      exact this
    let val : C(SkeletonSpace Y k, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hφ'eq : φ' = val.comp ψ := by ext; rfl
    refine ⟨val.comp ψ₁, H.trans ?_, fun y => hψ₁ y⟩
    rw [hφ'eq]
    exact (G.compContinuousMap val).mono hSR
  have hP : P (n + 1) := Nat.decreasingInduction' (P := P) hstep (le_max_right d (n + 1)) htop
  obtain ⟨φ', H, hφ'⟩ := hP
  exact ⟨φ', H, fun y => by rw [← Nat.cast_succ]; exact hφ' y⟩

theorem exists_homotopyRel_into_skeletonLT_of_succ_le {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ}
    (ι : C(D, Fin n → ℝ)) (hι : Function.Injective ι) (φ : C(D, Y)) (m : ℕ) (hm : n + 1 ≤ m) :
    ∃ (φ' : C(D, Y)) (_ : φ.HomotopyRel φ' {x | φ x ∈ (skeletonLT (univ : Set Y) m : Set Y)}),
      ∀ y, φ' y ∈ (skeletonLT (univ : Set Y) m : Set Y) := by
  obtain ⟨d, hd⟩ := exists_skeletonLT_eq_univ Y
  let R : Set D := {x | φ x ∈ (skeletonLT (univ : Set Y) m : Set Y)}
  let P : ℕ → Prop := fun k => ∃ (φ' : C(D, Y)) (_ : φ.HomotopyRel φ' R),
    ∀ y, φ' y ∈ (skeletonLT (univ : Set Y) k : Set Y)
  have htop : P (max d m) := ⟨φ, ContinuousMap.HomotopyRel.refl _ _, fun y => by
    have : φ y ∈ (skeletonLT (univ : Set Y) d : Set Y) := by rw [hd]; exact mem_univ _
    exact skeletonLT_mono (by exact_mod_cast le_max_left d m) this⟩
  have hstep : ∀ k < max d m, m ≤ k → P (k + 1) → P k := by
    intro k _ hk ⟨φ', H, hφ'⟩
    let ψ : C(D, SkeletonSpace Y k) := ⟨fun y => ⟨φ' y, by exact_mod_cast hφ' y⟩, by fun_prop⟩
    obtain ⟨ψ₁, G, hψ₁⟩ := exists_homotopyRel_skeletonSpace_into_skeletonLT ι hι (by omega) ψ
    have hSR : R ⊆ {x | ((ψ x : SkeletonSpace Y k) : Y) ∈ (skeletonLT (univ : Set Y) k : Set Y)} := by
      intro y hy
      have : φ' y ∈ (skeletonLT (univ : Set Y) k : Set Y) := by
        rw [← H.fst_eq_snd hy]
        have hy' : φ y ∈ (skeletonLT (univ : Set Y) m : Set Y) := hy
        exact skeletonLT_mono (by exact_mod_cast hk) hy'
      exact this
    let val : C(SkeletonSpace Y k, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hφ'eq : φ' = val.comp ψ := by ext; rfl
    refine ⟨val.comp ψ₁, H.trans ?_, fun y => hψ₁ y⟩
    rw [hφ'eq]
    exact (G.compContinuousMap val).mono hSR
  have hP : P m := Nat.decreasingInduction' (P := P) hstep (le_max_right d m) htop
  obtain ⟨φ', H, hφ'⟩ := hP
  exact ⟨φ', H, hφ'⟩

lemma homotopyRel_trans_apply_mem {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f₀ f₁ f₂ : C(α, β)}
    {S : Set α} {T : Set β} (F : f₀.HomotopyRel f₁ S) (G : f₁.HomotopyRel f₂ S) (hF : ∀ p, F p ∈ T) (hG : ∀ p, G p ∈ T)
    (p : unitInterval × α) : (F.trans G) p ∈ T := by
  rw [ContinuousMap.HomotopyRel.trans_apply]
  split_ifs <;> simp only [hF, hG]

theorem exists_homotopyRel_into_skeletonLT_of_mem_skeletonLT {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ}
    (ι : C(D, Fin n → ℝ)) (hι : Function.Injective ι) (φ : C(D, Y)) (m : ℕ) (hm : n + 1 ≤ m)
    (m' : ℕ) (hmm' : m ≤ m') (hφ : ∀ y, φ y ∈ (skeletonLT (univ : Set Y) m' : Set Y)) :
    ∃ (φ' : C(D, Y)) (H : φ.HomotopyRel φ' {x | φ x ∈ (skeletonLT (univ : Set Y) m : Set Y)}),
      (∀ y, φ' y ∈ (skeletonLT (univ : Set Y) m : Set Y)) ∧
        ∀ p, H p ∈ (skeletonLT (univ : Set Y) m' : Set Y) := by
  let R : Set D := {x | φ x ∈ (skeletonLT (univ : Set Y) m : Set Y)}
  let P : ℕ → Prop := fun k => ∃ (φ' : C(D, Y)) (H : φ.HomotopyRel φ' R),
    (∀ y, φ' y ∈ (skeletonLT (univ : Set Y) k : Set Y)) ∧ ∀ p, H p ∈ (skeletonLT (univ : Set Y) m' : Set Y)
  have htop : P m' := ⟨φ, ContinuousMap.HomotopyRel.refl _ _, hφ, fun p => hφ p.2⟩
  have hstep : ∀ k < m', m ≤ k → P (k + 1) → P k := by
    intro k hk' hk ⟨φ', H, hφ', hH⟩
    let ψ : C(D, SkeletonSpace Y k) := ⟨fun y => ⟨φ' y, by exact_mod_cast hφ' y⟩, by fun_prop⟩
    obtain ⟨ψ₁, G, hψ₁⟩ := exists_homotopyRel_skeletonSpace_into_skeletonLT ι hι (by omega) ψ
    have hSR : R ⊆ {x | ((ψ x : SkeletonSpace Y k) : Y) ∈ (skeletonLT (univ : Set Y) k : Set Y)} := by
      intro y hy
      have : φ' y ∈ (skeletonLT (univ : Set Y) k : Set Y) := by
        rw [← H.fst_eq_snd hy]
        have hy' : φ y ∈ (skeletonLT (univ : Set Y) m : Set Y) := hy
        exact skeletonLT_mono (by exact_mod_cast hk) hy'
      exact this
    let val : C(SkeletonSpace Y k, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hφ'eq : φ' = val.comp ψ := by ext; rfl
    have hGval : ∀ p, ((G.compContinuousMap val).mono hSR) p ∈ (skeletonLT (univ : Set Y) m' : Set Y) := fun p => by
      show (val (G p)) ∈ _
      exact skeletonLT_mono (by exact_mod_cast (by omega : k + 1 ≤ m')) (G p).2
    clear_value ψ
    subst hφ'eq
    exact ⟨val.comp ψ₁, H.trans ((G.compContinuousMap val).mono hSR), fun y => hψ₁ y,
      homotopyRel_trans_apply_mem _ _ hH hGval⟩
  have hP : P m := Nat.decreasingInduction' (P := P) hstep hmm' htop
  obtain ⟨φ', H, hφ', hH⟩ := hP
  exact ⟨φ', H, hφ', hH⟩

end

section

variable [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)]

theorem exists_homotopyRel_isCellular (A : RelCWComplex.Subcomplex (univ : Set X)) (f : C(X, Y))
    (hA : IsCellularOn f A) :
    ∃ (g : C(X, Y)) (_ : f.HomotopyRel g (A : Set X)), IsCellular g :=
  exists_homotopyRel_isCellular_of_cellularBallCompression cellularBallCompression_of_finite A f hA

def emptySubcomplex : RelCWComplex.Subcomplex (univ : Set X) where
  carrier := ∅
  I _ := ∅
  closed' := isClosed_empty
  union' := by simp

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
@[simp] lemma coe_emptySubcomplex : ((emptySubcomplex : RelCWComplex.Subcomplex (univ : Set X)) : Set X) = ∅ := rfl

theorem exists_isCellular_homotopic (f : C(X, Y)) : ∃ g : C(X, Y), IsCellular g ∧ f.Homotopic g := by
  obtain ⟨g, H, hg⟩ := exists_homotopyRel_isCellular emptySubcomplex f (by
    rw [coe_emptySubcomplex]; exact isCellularOn_empty f)
  exact ⟨g, hg, ⟨H.toHomotopy⟩⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
