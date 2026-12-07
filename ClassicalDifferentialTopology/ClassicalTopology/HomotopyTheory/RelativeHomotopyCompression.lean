import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyGroup
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u v

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

namespace HomotopyExtensionRetraction

variable {C : Type u} [TopologicalSpace C] {B : Set C} (ρ : HomotopyExtensionRetraction C B)
  {X : Type*} [TopologicalSpace X]

theorem homotopyExtension_induction {P : X → Prop} (hB : IsClosed B) (f : C(C, X)) (h : I × C → X)
    (hh : ContinuousOn h {z | z.2 ∈ B}) (compat : ∀ b ∈ B, h (0, b) = f b)
    (hf : ∀ c, P (f c)) (hP : ∀ t, ∀ b ∈ B, P (h (t, b))) (z : I × C) :
    P (ρ.homotopyExtension hB f h hh compat z) := by
  change P ((fun z : I × C => if z.1 = 0 then f z.2 else h z) (ρ.retraction z))
  rcases ρ.retraction_mem z with h0 | hb
  · simp only [h0, if_true]; exact hf _
  · dsimp only
    split_ifs with h0
    · exact hf _
    · have := hP (ρ.retraction z).1 (ρ.retraction z).2 hb; exact this

end HomotopyExtensionRetraction

section

variable {Z : Type u} [TopologicalSpace Z] {C : Set Z}

lemma GenLoop.homotopic_iff_joined_of_isEmpty {N : Type*} [IsEmpty N] {X : Type v}
    [TopologicalSpace X] {x : X} (p q : Ω^ N X x) :
    GenLoop.Homotopic p q ↔ Joined (p 0) (q 0) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨(H.toHomotopy.evalAt 0).cast rfl rfl⟩
  · rintro ⟨γ⟩
    refine ⟨{ toFun := fun z => γ z.1, continuous_toFun := by fun_prop,
              map_zero_left := fun y => ?_, map_one_left := fun y => ?_, prop' := ?_ }⟩
    · rw [γ.source]; exact congrArg p (Subsingleton.elim _ _)
    · rw [γ.target]; exact congrArg q (Subsingleton.elim _ _)
    · rintro t y ⟨i, _⟩; exact isEmptyElim i

lemma eq_const_of_inclusionMap_eq_const_of_injective {c : Z} {hc : c ∈ C} (hinj : Function.Injective (zerothHomotopyMap (subsetInclusion C)))
    (a : HomotopyGroup (Fin 0) C ⟨c, hc⟩)
    (ha : RelativeHomotopyGroup.inclusionMap hc a = (⟦GenLoop.const⟧ : HomotopyGroup (Fin 0) Z c)) :
    a = ⟦GenLoop.const⟧ := by
  induction a using Quotient.inductionOn with
  | h p =>
    have ha' : (⟦GenLoop.map (subsetInclusion C) p⟧ : HomotopyGroup (Fin 0) Z c) = ⟦GenLoop.const⟧ := ha
    have hj : Joined ((p 0 : C) : Z) c :=
      (GenLoop.homotopic_iff_joined_of_isEmpty _ _).1 (Quotient.exact ha')
    have : zerothHomotopyMap (subsetInclusion C) (Quotient.mk _ (p 0)) = zerothHomotopyMap (subsetInclusion C) (Quotient.mk _ ⟨c, hc⟩) :=
      Quotient.sound hj
    have hjC : Joined (p 0) ⟨c, hc⟩ := Quotient.exact (hinj this)
    exact Quotient.sound ((GenLoop.homotopic_iff_joined_of_isEmpty _ _).2 hjC)

theorem RelativeHomotopyGroup.eq_const_of_isWeakHomotopyEquiv_subsetInclusion (h : IsWeakHomotopyEquiv (subsetInclusion C)) (n : ℕ) (c : Z)
    (hc : c ∈ C) (b : RelativeHomotopyGroup n Z C c hc) : b = ⟦GenLoop.const⟧ := by
  have hbd : RelativeHomotopyGroup.boundaryMap b = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) C ⟨c, hc⟩) := by
    have hi := RelativeHomotopyGroup.inclusionMap_boundaryMap b
    cases n with
    | zero => exact eq_const_of_inclusionMap_eq_const_of_injective h.1.1 _ hi
    | succ m =>
      have hinj := (h.2 m ⟨c, hc⟩).1
      apply hinj
      change RelativeHomotopyGroup.inclusionMap hc (RelativeHomotopyGroup.boundaryMap b) =
        RelativeHomotopyGroup.inclusionMap hc (⟦GenLoop.const⟧ : HomotopyGroup (Fin (m + 1)) C ⟨c, hc⟩)
      rw [hi]
      simp only [← HomotopyGroup.one_def]
      exact (HomotopyGroup.homotopyGroupMap_one (N := Fin (m + 1)) (x := (⟨c, hc⟩ : C)) (subsetInclusion C)).symm
  obtain ⟨a, rfl⟩ := RelativeHomotopyGroup.exists_absoluteToRelative_eq b hbd
  obtain ⟨a', rfl⟩ := (h.2 n ⟨c, hc⟩).2 a
  exact RelativeHomotopyGroup.absoluteToRelative_inclusionMap a'

theorem exists_joined_of_surjective_zerothHomotopyMap (h : Function.Surjective (zerothHomotopyMap (subsetInclusion C))) (z : Z) :
    ∃ c ∈ C, Joined z c := by
  obtain ⟨a, ha⟩ := h (Quotient.mk _ z)
  induction a using Quotient.inductionOn with
  | h c => exact ⟨c, c.2, (Quotient.exact ha).symm⟩

end

namespace Cube

variable {n : ℕ}

def convexCombination (s : I) (y y' : I^(Fin (n + 1))) : I^(Fin (n + 1)) := fun i =>
  ⟨(1 - s) * y i + s * y' i, by
    constructor
    · nlinarith [unitInterval.nonneg s, unitInterval.le_one s, unitInterval.nonneg (y i),
        unitInterval.nonneg (y' i)]
    · nlinarith [unitInterval.nonneg s, unitInterval.le_one s, unitInterval.le_one (y i),
        unitInterval.le_one (y' i), unitInterval.nonneg (y i), unitInterval.nonneg (y' i)]⟩

@[simp] lemma convexCombination_zero (y y' : I^(Fin (n + 1))) : convexCombination 0 y y' = y := by
  ext i; simp [convexCombination]
@[simp] lemma convexCombination_one (y y' : I^(Fin (n + 1))) : convexCombination 1 y y' = y' := by
  ext i; simp [convexCombination]

lemma continuous_convexCombination : Continuous fun p : I × (I^(Fin (n + 1))) × (I^(Fin (n + 1))) =>
    convexCombination p.1 p.2.1 p.2.2 :=
  continuous_pi fun i => Continuous.subtype_mk (by fun_prop) _

def topSideFaces (n : ℕ) : Set (I^(Fin (n + 1))) := {y | y (Fin.last n) = 1 ∨ init y ∈ Cube.boundary (Fin n)}

lemma topSideFaces_subset_boundary : topSideFaces n ⊆ Cube.boundary (Fin (n + 1)) := fun y hy =>
  (mem_boundary_succ_iff y).2 (hy.imp Or.inr id)

lemma isClosed_topSideFaces : IsClosed (topSideFaces n) :=
  (isClosed_eq (continuous_apply _) continuous_const).union
    (Cube.isClosed_boundary.preimage continuous_init)

def corner (n : ℕ) : I^(Fin (n + 1)) := fun _ => 1

lemma corner_mem_topSideFaces : corner n ∈ topSideFaces n := Or.inl rfl

def retractionTopSideFaces (n : ℕ) : C(I^(Fin (n + 1)), I^(Fin (n + 1))) where
  toFun y :=
    let z := (homotopyExtensionRetraction (Fin n)).retraction (σ (y (Fin.last n)), init y)
    snoc z.2 (σ z.1)
  continuous_toFun := by
    refine Cube.continuous_snoc.comp (Continuous.prodMk ?_ ?_)
    · exact continuous_snd.comp ((homotopyExtensionRetraction (Fin n)).retraction.continuous.comp (by fun_prop))
    · exact unitInterval.continuous_symm.comp (continuous_fst.comp
        ((homotopyExtensionRetraction (Fin n)).retraction.continuous.comp (by fun_prop)))

lemma retractionTopSideFaces_mem (y : I^(Fin (n + 1))) : retractionTopSideFaces n y ∈ topSideFaces n := by
  simp only [retractionTopSideFaces, topSideFaces, ContinuousMap.coe_mk, Set.mem_setOf_eq, snoc_last, init_snoc,
    unitInterval.symm_eq_one]
  exact (homotopyExtensionRetraction (Fin n)).retraction_mem _

lemma retractionTopSideFaces_of_mem {y : I^(Fin (n + 1))} (hy : y ∈ topSideFaces n) : retractionTopSideFaces n y = y := by
  have : (homotopyExtensionRetraction (Fin n)).retraction (σ (y (Fin.last n)), init y) = (σ (y (Fin.last n)), init y) :=
    (homotopyExtensionRetraction (Fin n)).retraction_eq_self _ (by
      rcases hy with hy | hy
      · exact Or.inl (by simp [hy])
      · exact Or.inr hy)
  simp only [retractionTopSideFaces, ContinuousMap.coe_mk, this, unitInterval.symm_symm, snoc_init_self]

def contractionTopSideFaces (n : ℕ) : C(I × (I^(Fin (n + 1))), I^(Fin (n + 1))) where
  toFun z := retractionTopSideFaces n (convexCombination z.1 z.2 (corner n))
  continuous_toFun := (retractionTopSideFaces n).continuous.comp
    (continuous_convexCombination.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))

lemma contractionTopSideFaces_mem (z : I × (I^(Fin (n + 1)))) : contractionTopSideFaces n z ∈ topSideFaces n := retractionTopSideFaces_mem _

@[simp] lemma contractionTopSideFaces_zero {y : I^(Fin (n + 1))} (hy : y ∈ topSideFaces n) : contractionTopSideFaces n (0, y) = y := by
  simp [contractionTopSideFaces, retractionTopSideFaces_of_mem hy]

@[simp] lemma contractionTopSideFaces_one (y : I^(Fin (n + 1))) : contractionTopSideFaces n (1, y) = corner n := by
  simp [contractionTopSideFaces, retractionTopSideFaces_of_mem corner_mem_topSideFaces]

def collapseBottomFace (n : ℕ) : C(I × (I^(Fin n)), I^(Fin (n + 1))) :=
  (homotopyExtensionRetraction (Fin n)).homotopyExtension Cube.isClosed_boundary ⟨fun u => snoc u 0, Cube.continuous_snoc.comp (continuous_id.prodMk continuous_const)⟩
    (fun z => contractionTopSideFaces n (z.1, snoc z.2 0)) ((contractionTopSideFaces n).continuous.comp
      (continuous_fst.prodMk (Cube.continuous_snoc.comp
        (continuous_snd.prodMk continuous_const)))).continuousOn (fun u hu => by
      simp [contractionTopSideFaces_zero (show snoc u 0 ∈ topSideFaces n from Or.inr (by simpa using hu))])

end Cube

namespace Cube

variable {n : ℕ}

lemma collapseBottomFace_zero (u : I^(Fin n)) : collapseBottomFace n (0, u) = snoc u 0 :=
  HomotopyExtensionRetraction.homotopyExtension_apply_zero _ _ _ _ _ _ u

lemma collapseBottomFace_of_mem_boundary (s : I) {u : I^(Fin n)} (hu : u ∈ Cube.boundary (Fin n)) :
    collapseBottomFace n (s, u) = contractionTopSideFaces n (s, snoc u 0) :=
  HomotopyExtensionRetraction.homotopyExtension_apply_of_mem _ _ _ _ _ _ s hu

lemma collapseBottomFace_mem_boundary (z : I × (I^(Fin n))) :
    collapseBottomFace n z ∈ Cube.boundary (Fin (n + 1)) :=
  (homotopyExtensionRetraction (Fin n)).homotopyExtension_induction
    (P := fun y : I^(Fin (n + 1)) => y ∈ Cube.boundary (Fin (n + 1))) Cube.isClosed_boundary _ _ _ _
    (fun u : I^(Fin n) => snoc_zero_mem_boundary u) (fun _ _ _ => topSideFaces_subset_boundary (contractionTopSideFaces_mem _)) z

def collapseBoundaryData (n : ℕ) : I × (I^(Fin (n + 1))) → I^(Fin (n + 1)) := fun z =>
  if z.2 (Fin.last n) = 0 then collapseBottomFace n (z.1, init z.2) else contractionTopSideFaces n z

lemma continuousOn_collapseBoundaryData :
    ContinuousOn (collapseBoundaryData n) {z | z.2 ∈ Cube.boundary (Fin (n + 1))} := by
  have hF : ContinuousOn (collapseBoundaryData n) {z | z.2 (Fin.last n) = 0} :=
    ((collapseBottomFace n).continuous.comp
      (continuous_fst.prodMk (continuous_init.comp continuous_snd))).continuousOn.congr
      fun z hz => by
        simp only [Set.mem_setOf_eq] at hz
        simp [collapseBoundaryData, hz]
  have hJ : ContinuousOn (collapseBoundaryData n) {z | z.2 ∈ topSideFaces n} :=
    (contractionTopSideFaces n).continuous.continuousOn.congr fun z hz => by
      by_cases h0 : z.2 (Fin.last n) = 0
      · simp only [collapseBoundaryData, h0, if_true]
        have hu : init z.2 ∈ Cube.boundary (Fin n) :=
          hz.resolve_left (by rw [h0]; exact zero_ne_one)
        rw [collapseBottomFace_of_mem_boundary _ hu, ← h0, snoc_init_self]
      · simp [collapseBoundaryData, h0]
  refine (hF.union_of_isClosed hJ
    (isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const)
    (isClosed_topSideFaces.preimage continuous_snd)).mono fun z hz => ?_
  rcases (mem_boundary_succ_iff z.2).1 hz with (h | h) | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

lemma collapseBoundaryData_zero {y : I^(Fin (n + 1))} (hy : y ∈ Cube.boundary (Fin (n + 1))) :
    collapseBoundaryData n (0, y) = y := by
  by_cases h0 : y (Fin.last n) = 0
  · simp only [collapseBoundaryData, h0, if_true]
    rw [collapseBottomFace_zero, ← h0, snoc_init_self]
  · simp only [collapseBoundaryData, h0, if_false]
    exact contractionTopSideFaces_zero (((mem_boundary_succ_iff y).1 hy).elim
      (fun h => Or.inl (h.resolve_left h0)) Or.inr)

lemma collapseBoundaryData_mem_boundary (z : I × (I^(Fin (n + 1)))) : collapseBoundaryData n z ∈ Cube.boundary (Fin (n + 1)) := by
  by_cases h0 : z.2 (Fin.last n) = 0
  · simp only [collapseBoundaryData, h0, if_true]; exact collapseBottomFace_mem_boundary _
  · simp only [collapseBoundaryData, h0, if_false]; exact topSideFaces_subset_boundary (contractionTopSideFaces_mem _)

lemma collapseBoundaryData_one_of_mem_topSideFaces {y : I^(Fin (n + 1))} (hy : y ∈ topSideFaces n) : collapseBoundaryData n (1, y) = corner n := by
  by_cases h0 : y (Fin.last n) = 0
  · simp only [collapseBoundaryData, h0, if_true]
    have hu : init y ∈ Cube.boundary (Fin n) := hy.resolve_left (by rw [h0]; exact zero_ne_one)
    rw [collapseBottomFace_of_mem_boundary _ hu, contractionTopSideFaces_one]
  · simp only [collapseBoundaryData, h0, if_false]; exact contractionTopSideFaces_one _

def collapseTopSideFaces (n : ℕ) : C(I × (I^(Fin (n + 1))), I^(Fin (n + 1))) :=
  (homotopyExtensionRetraction (Fin (n + 1))).homotopyExtension Cube.isClosed_boundary (ContinuousMap.id _) (collapseBoundaryData n)
    continuousOn_collapseBoundaryData fun y hy => collapseBoundaryData_zero hy

@[simp] lemma collapseTopSideFaces_zero (y : I^(Fin (n + 1))) : collapseTopSideFaces n (0, y) = y :=
  HomotopyExtensionRetraction.homotopyExtension_apply_zero _ _ _ _ _ _ y

lemma collapseTopSideFaces_of_mem_boundary (s : I) {y : I^(Fin (n + 1))} (hy : y ∈ Cube.boundary (Fin (n + 1))) :
    collapseTopSideFaces n (s, y) = collapseBoundaryData n (s, y) :=
  HomotopyExtensionRetraction.homotopyExtension_apply_of_mem _ _ _ _ _ _ s hy

lemma collapseTopSideFaces_mem_boundary {y : I^(Fin (n + 1))} (hy : y ∈ Cube.boundary (Fin (n + 1))) (s : I) :
    collapseTopSideFaces n (s, y) ∈ Cube.boundary (Fin (n + 1)) := by
  rw [collapseTopSideFaces_of_mem_boundary s hy]; exact collapseBoundaryData_mem_boundary _

lemma collapseTopSideFaces_one_of_mem_topSideFaces {y : I^(Fin (n + 1))} (hy : y ∈ topSideFaces n) : collapseTopSideFaces n (1, y) = corner n := by
  rw [collapseTopSideFaces_of_mem_boundary 1 (topSideFaces_subset_boundary hy)]; exact collapseBoundaryData_one_of_mem_topSideFaces hy

end Cube

section

variable {Z : Type u} [TopologicalSpace Z] {C : Set Z} {n : ℕ}

theorem exists_homotopicRel_mem_of_relativeHomotopyGroup_trivial
    (htriv : ∀ (c : Z) (hc : c ∈ C) (b : RelativeHomotopyGroup n Z C c hc), b = ⟦GenLoop.const⟧)
    (φ : C(I^(Fin (n + 1)), Z)) (hφ : ∀ y ∈ Cube.boundary (Fin (n + 1)), φ y ∈ C) :
    ∃ φ' : C(I^(Fin (n + 1)), Z), (∀ y, φ' y ∈ C) ∧
      φ.HomotopicRel φ' (Cube.boundary (Fin (n + 1))) := by
  classical
  let β : C(I × (I^(Fin (n + 1))), Z) := φ.comp (Cube.collapseTopSideFaces n)
  have hβ : ∀ s y, β (s, y) = φ (Cube.collapseTopSideFaces n (s, y)) := fun _ _ => rfl
  have hβ0 : ∀ y, β (0, y) = φ y := fun y => by rw [hβ, Cube.collapseTopSideFaces_zero]
  have hβC : ∀ s, ∀ y ∈ Cube.boundary (Fin (n + 1)), β (s, y) ∈ C := fun s y hy =>
    hφ _ (Cube.collapseTopSideFaces_mem_boundary hy s)
  have hc₀ : φ (Cube.corner n) ∈ C := hφ _ (Cube.topSideFaces_subset_boundary Cube.corner_mem_topSideFaces)
  let Φ₁ : RelativeGenLoop n Z C (φ (Cube.corner n)) :=
    ⟨⟨fun y => β (1, y), β.continuous.comp (by fun_prop)⟩,
      fun y hy => hβC 1 y ⟨_, Or.inl hy⟩,
      fun y hy => by
        change φ (Cube.collapseTopSideFaces n (1, y)) = _
        rw [Cube.collapseTopSideFaces_one_of_mem_topSideFaces hy]⟩
  obtain ⟨φ₁, hφ₁C, ⟨G⟩⟩ := (RelativeHomotopyGroup.mk_eq_const_iff_exists_homotopicRel Φ₁).1 (htriv _ hc₀ _)
  have hG0 : ∀ y, G (0, y) = β (1, y) := fun y => G.apply_zero y
  have hΦφ₁ : ∀ y ∈ Cube.boundary (Fin (n + 1)), φ₁ y = β (1, y) := fun y hy => by
    rw [← G.eq_snd 0 hy, G.eq_fst 0 hy]; rfl
  have hGb : ∀ s, ∀ y ∈ Cube.boundary (Fin (n + 1)), G (s, y) = β (1, y) := fun s y hy =>
    G.eq_fst s hy
  let ρ := Cube.homotopyExtensionRetraction (Fin (n + 1))
  have hEc : ContinuousOn (fun z : I × (I^(Fin (n + 1))) => β (σ z.1, z.2))
      {z | z.2 ∈ Cube.boundary (Fin (n + 1))} := (β.continuous.comp (by fun_prop)).continuousOn
  have hEcompat : ∀ b ∈ Cube.boundary (Fin (n + 1)),
      (fun z : I × (I^(Fin (n + 1))) => β (σ z.1, z.2)) (0, b) = φ₁ b := fun b hb => by
    simp only [unitInterval.symm_zero]; exact (hΦφ₁ b hb).symm
  let E : C(I × (I^(Fin (n + 1))), Z) := ρ.homotopyExtension Cube.isClosed_boundary φ₁ _ hEc hEcompat
  have hE0 : ∀ y, E (0, y) = φ₁ y := ρ.homotopyExtension_apply_zero _ _ _ _ hEcompat
  have hEb : ∀ l, ∀ y ∈ Cube.boundary (Fin (n + 1)), E (l, y) = β (σ l, y) := fun l y hy =>
    ρ.homotopyExtension_apply_of_mem _ _ _ _ hEcompat l hy
  have hEC : ∀ z, E z ∈ C :=
    ρ.homotopyExtension_induction (P := (· ∈ C)) _ _ _ _ hEcompat hφ₁C (fun t b hb => hβC _ b hb)
  let Tf : I × (I^(Fin (n + 1))) → Z := fun z =>
    if (z.1 : ℝ) ≤ 1 / 2 then β (projUnitInterval (2 * z.1), z.2) else G (projUnitInterval (2 * z.1 - 1), z.2)
  have hTc : Continuous Tf := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact β.continuous.comp ((continuous_projUnitInterval.comp (by fun_prop)).prodMk continuous_snd)
    · exact G.continuous.comp ((continuous_projUnitInterval.comp (by fun_prop)).prodMk continuous_snd)
    · rintro ⟨s, y⟩ (hs : (s : ℝ) = 1 / 2)
      simp only [hs]; norm_num [hG0]
  let ωf : I × (I × (I^(Fin (n + 1)))) → Z := fun w =>
    if w.2.1 = 0 then φ w.2.2
    else if w.2.1 = 1 then E (w.1, w.2.2)
    else if w.2.2 ∈ Cube.boundary (Fin (n + 1)) then β (mulUnitInterval (σ w.1) (projUnitInterval (2 * w.2.1)), w.2.2)
    else Tf w.2
  have hω_s0 : ∀ l y, ωf (l, (0, y)) = φ y := fun l y => by simp [ωf]
  have hω_s1 : ∀ l y, ωf (l, (1, y)) = E (l, y) := fun l y => by simp [ωf]
  have hω_b : ∀ l s, ∀ y ∈ Cube.boundary (Fin (n + 1)),
      ωf (l, (s, y)) = β (mulUnitInterval (σ l) (projUnitInterval (2 * s)), y) := by
    intro l s y hy
    simp only [ωf]
    split_ifs with h0 h1
    · subst h0; simp [hβ0]
    · subst h1
      rw [hEb l y hy, Set.Icc.coe_one, mul_one, projUnitInterval_of_one_le (by norm_num : (1 : ℝ) ≤ 2), mulUnitInterval_one]
    · rfl
  have hω_l0 : ∀ s y, ωf (0, (s, y)) = Tf (s, y) := by
    intro s y
    simp only [ωf]
    split_ifs with h0 h1 hy
    · subst h0; simp [Tf, hβ0]
    · subst h1
      simp only [Tf, hE0, Set.Icc.coe_one]
      norm_num [G.apply_one]
    · simp only [Tf, unitInterval.symm_zero, one_mulUnitInterval]
      split_ifs with hs
      · rfl
      · rw [hGb _ y hy, projUnitInterval_of_one_le (by linarith)]
    · rfl
  have hωc : ContinuousOn ωf (HomotopyExtensionRetraction.cylinderBase (Cube.prodBoundary (Fin (n + 1)))) := by
    have c0 : ContinuousOn ωf {w | w.1 = 0} := (hTc.comp continuous_snd).continuousOn.congr
      fun w hw => by
        obtain ⟨l, s, y⟩ := w
        simp only [Set.mem_setOf_eq] at hw
        subst hw; exact hω_l0 s y
    have c1 : ContinuousOn ωf {w | w.2.1 = 0} :=
      (φ.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn.congr fun w hw => by
        obtain ⟨l, s, y⟩ := w
        simp only [Set.mem_setOf_eq] at hw
        subst hw; exact hω_s0 l y
    have c2 : ContinuousOn ωf {w | w.2.1 = 1} :=
      (E.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn.congr
        fun w hw => by
          obtain ⟨l, s, y⟩ := w
          simp only [Set.mem_setOf_eq] at hw
          subst hw; exact hω_s1 l y
    have c3 : ContinuousOn ωf {w | w.2.2 ∈ Cube.boundary (Fin (n + 1))} :=
      (β.continuous.comp ((continuous_mulUnitInterval.comp ((unitInterval.continuous_symm.comp
        continuous_fst).prodMk (continuous_projUnitInterval.comp (continuous_const.mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))))).prodMk
          (continuous_snd.comp continuous_snd))).continuousOn.congr fun w hw => by
        obtain ⟨l, s, y⟩ := w
        exact hω_b l s y hw
    have hc01 : IsClosed {w : I × (I × (I^(Fin (n + 1)))) | w.2.1 = 0} :=
      isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
    have hc11 : IsClosed {w : I × (I × (I^(Fin (n + 1)))) | w.2.1 = 1} :=
      isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
    have hcb : IsClosed {w : I × (I × (I^(Fin (n + 1)))) | w.2.2 ∈ Cube.boundary (Fin (n + 1))} :=
      Cube.isClosed_boundary.preimage (continuous_snd.comp continuous_snd)
    have := c0.union_of_isClosed ((c1.union_of_isClosed c2 hc01 hc11).union_of_isClosed c3
      (hc01.union hc11) hcb) (isClosed_eq continuous_fst continuous_const) ((hc01.union hc11).union hcb)
    convert this using 1
    ext w
    simp only [HomotopyExtensionRetraction.cylinderBase, Cube.prodBoundary, Set.mem_setOf_eq, Set.mem_union]
  let ρ' := Cube.homotopyExtensionRetractionProd (Fin (n + 1))
  have hΩc : Continuous (ρ'.extend ωf) := ρ'.continuous_extend hωc
  have hΩeq : ∀ l s y, (s = 0 ∨ s = 1) ∨ y ∈ Cube.boundary (Fin (n + 1)) →
      ρ'.extend ωf (l, (s, y)) = ωf (l, (s, y)) := fun l s y h => ρ'.extend_apply_of_mem_cylinderBase ωf (Or.inr h)
  refine ⟨⟨fun y => E (1, y), E.continuous.comp (by fun_prop)⟩, fun y => hEC _, ⟨?_⟩⟩
  refine { toFun := fun z => ρ'.extend ωf (1, z),
           continuous_toFun := hΩc.comp (continuous_const.prodMk continuous_id),
           map_zero_left := fun y => ?_, map_one_left := fun y => ?_, prop' := fun s y hy => ?_ }
  · rw [hΩeq 1 0 y (Or.inl (Or.inl rfl)), hω_s0]
  · rw [hΩeq 1 1 y (Or.inl (Or.inr rfl)), hω_s1]; rfl
  · change ρ'.extend ωf (1, (s, y)) = φ y
    rw [hΩeq 1 s y (Or.inr hy), hω_b 1 s y hy, unitInterval.symm_one, zero_mulUnitInterval, hβ0]

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
