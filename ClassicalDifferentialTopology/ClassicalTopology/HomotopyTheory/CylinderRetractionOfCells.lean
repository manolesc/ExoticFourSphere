import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonDeformationRetract

open Set Metric Topology unitInterval

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def diskProdIntervalRetraction (p : E × ℝ) : E × ℝ :=
  if ‖p.1‖ ≤ 1 - p.2 / 2 then ((2 / (2 - p.2)) • p.1, 0)
  else (‖p.1‖⁻¹ • p.1, 2 + (p.2 - 2) / ‖p.1‖)

lemma diskProdIntervalRetraction_of_norm_le {x : E} {t : ℝ} (h : ‖x‖ ≤ 1 - t / 2) :
    diskProdIntervalRetraction (x, t) = ((2 / (2 - t)) • x, 0) := by
  simp [diskProdIntervalRetraction, h]

lemma diskProdIntervalRetraction_of_not_norm_le {x : E} {t : ℝ} (h : ¬ ‖x‖ ≤ 1 - t / 2) :
    diskProdIntervalRetraction (x, t) = (‖x‖⁻¹ • x, 2 + (t - 2) / ‖x‖) := by
  simp [diskProdIntervalRetraction, h]

lemma diskProdIntervalRetraction_branches_eq {x : E} {t : ℝ} (ht : t ≤ 1) (h : ‖x‖ = 1 - t / 2) :
    ((2 / (2 - t)) • x, (0 : ℝ)) = (‖x‖⁻¹ • x, 2 + (t - 2) / ‖x‖) := by
  have h2 : (2 : ℝ) - t ≠ 0 := by linarith
  have hx : ‖x‖ = (2 - t) / 2 := by rw [h]; ring
  refine Prod.ext ?_ ?_
  · simp only
    rw [hx, inv_div]
  · simp only
    rw [hx, div_div_eq_mul_div]
    field_simp
    ring

@[simp] lemma diskProdIntervalRetraction_mk_zero (x : E) (hx : x ∈ closedBall (0 : E) 1) : diskProdIntervalRetraction (x, 0) = (x, 0) := by
  rw [diskProdIntervalRetraction_of_norm_le (by simpa using hx)]
  simp

lemma diskProdIntervalRetraction_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) {t : ℝ} (ht : t ∈ I) :
    diskProdIntervalRetraction (x, t) = (x, t) := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0]
    exact diskProdIntervalRetraction_mk_zero x (by simp [hx])
  · rw [diskProdIntervalRetraction_of_not_norm_le (by rw [hx]; linarith)]
    simp [hx]

lemma diskProdIntervalRetraction_of_mem_sphere {x : E} (hx : x ∈ sphere (0 : E) 1) {t : ℝ} (ht : t ∈ I) :
    diskProdIntervalRetraction (x, t) = (x, t) :=
  diskProdIntervalRetraction_of_norm_eq_one (by simpa using hx) ht

lemma diskProdIntervalRetraction_mem {x : E} (hx : x ∈ closedBall (0 : E) 1) {t : ℝ} (ht : t ∈ I) :
    diskProdIntervalRetraction (x, t) ∈ (closedBall (0 : E) 1 ×ˢ ({0} : Set ℝ)) ∪ (sphere (0 : E) 1 ×ˢ I) := by
  rw [mem_closedBall_zero_iff] at hx
  by_cases h : ‖x‖ ≤ 1 - t / 2
  · rw [diskProdIntervalRetraction_of_norm_le h]
    refine Or.inl ⟨?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by apply div_nonneg <;> linarith [ht.2])]
    rw [div_mul_eq_mul_div, div_le_one (by linarith [ht.2])]
    linarith
  · rw [diskProdIntervalRetraction_of_not_norm_le h]
    rw [not_le] at h
    have hxpos : 0 < ‖x‖ := by linarith [ht.2]
    refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    · have : 2 + (t - 2) / ‖x‖ = (2 * ‖x‖ - (2 - t)) / ‖x‖ := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hxpos.le
    · have : 2 + (t - 2) / ‖x‖ = 1 - ((2 - t) - ‖x‖) / ‖x‖ := by field_simp; ring
      rw [this, sub_le_self_iff]
      exact div_nonneg (by linarith [ht.2]) hxpos.le

lemma diskProdIntervalRetraction_fst_mem {x : E} (hx : x ∈ closedBall (0 : E) 1) {t : ℝ} (ht : t ∈ I) :
    (diskProdIntervalRetraction (x, t)).1 ∈ closedBall (0 : E) 1 := by
  rcases diskProdIntervalRetraction_mem hx ht with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact sphere_subset_closedBall h

lemma diskProdIntervalRetraction_snd_mem {x : E} (hx : x ∈ closedBall (0 : E) 1) {t : ℝ} (ht : t ∈ I) :
    (diskProdIntervalRetraction (x, t)).2 ∈ I := by
  rcases diskProdIntervalRetraction_mem hx ht with ⟨-, h⟩ | ⟨-, h⟩
  · rw [mem_singleton_iff] at h; rw [h]; exact ⟨le_rfl, zero_le_one⟩
  · exact h

lemma diskProdIntervalRetraction_of_mem {p : E × ℝ}
    (hp : p ∈ (closedBall (0 : E) 1 ×ˢ ({0} : Set ℝ)) ∪ (sphere (0 : E) 1 ×ˢ I)) :
    diskProdIntervalRetraction p = p := by
  obtain ⟨x, t⟩ := p
  rcases hp with ⟨hx, ht⟩ | ⟨hx, ht⟩
  · rw [mem_singleton_iff] at ht; subst ht; exact diskProdIntervalRetraction_mk_zero x hx
  · exact diskProdIntervalRetraction_of_mem_sphere hx ht

lemma continuousOn_diskProdIntervalRetraction :
    ContinuousOn (diskProdIntervalRetraction (E := E)) (closedBall (0 : E) 1 ×ˢ I) := by
  have hs : closedBall (0 : E) 1 ×ˢ I ⊆ {p : E × ℝ | p.2 ≤ 1} := fun p hp => hp.2.2
  apply ContinuousOn.mono ?_ hs
  apply ContinuousOn.if
  · rintro ⟨x, t⟩ ⟨ht, hfr⟩
    have hfr' := frontier_le_subset_eq (continuous_norm.comp continuous_fst)
      ((continuous_const.sub (continuous_snd.div_const _))) hfr
    exact diskProdIntervalRetraction_branches_eq ht hfr'
  · refine ContinuousOn.prodMk ?_ continuousOn_const
    refine ContinuousOn.smul ?_ continuousOn_fst
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_snd) ?_
    rintro ⟨x, t⟩ ⟨ht, -⟩
    exact fun h => by simp only [mem_setOf_eq] at ht; linarith
  · have hpos : ∀ p ∈ {p : E × ℝ | p.2 ≤ 1} ∩ closure {p : E × ℝ | ¬ ‖p.1‖ ≤ 1 - p.2 / 2},
        ‖p.1‖ ≠ 0 := by
      rintro ⟨x, t⟩ ⟨ht, hcl⟩
      simp only [not_le] at hcl
      have := closure_lt_subset_le ((continuous_const.sub (continuous_snd.div_const _)))
        (continuous_norm.comp continuous_fst) hcl
      simp only [mem_setOf_eq, Function.comp_apply, Pi.sub_apply] at this ht
      intro h0
      simp only at h0
      rw [h0] at this; linarith
    refine ContinuousOn.prodMk ?_ ?_
    · exact ((continuousOn_fst.norm).inv₀ hpos).smul continuousOn_fst
    · exact continuousOn_const.add ((continuousOn_snd.sub continuousOn_const).div
        continuousOn_fst.norm hpos)

end

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  (A : RelCWComplex.Subcomplex (univ : Set X))

open RelCWComplex

def relativeSkeleton (n : ℕ) : Set X := (A : Set X) ∪ (skeletonLT (univ : Set X) n : Set X)

lemma subcomplex_subset_relativeSkeleton (n : ℕ) : (A : Set X) ⊆ relativeSkeleton A n := subset_union_left

lemma skeletonLT_subset_relativeSkeleton (n : ℕ) : (skeletonLT (univ : Set X) n : Set X) ⊆ relativeSkeleton A n :=
  subset_union_right

lemma relativeSkeleton_mono {m n : ℕ} (h : m ≤ n) : relativeSkeleton A m ⊆ relativeSkeleton A n :=
  union_subset_union_right _ (skeletonLT_mono (by exact_mod_cast h))

lemma isClosed_relativeSkeleton (n : ℕ) : IsClosed (relativeSkeleton A n) :=
  A.closed.union (skeletonLT (univ : Set X) n).closed

lemma skeletonLT_succ_eq_union_closedCell (n : ℕ) :
    (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X) =
      (skeletonLT (univ : Set X) n : Set X) ∪ ⋃ j, closedCell (C := (univ : Set X)) n j := by
  rw [Nat.cast_succ, skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]

def bottomUnionSubcomplexProd : Set (X × I) := {p | p.2 = 0 ∨ p.1 ∈ (A : Set X)}

def openCellRetraction (n : ℕ) (p : X × I) : X × I := by
  classical
  exact if h : ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ),
      y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = p.1
    then (map n h.choose (diskProdIntervalRetraction (h.choose_spec.choose, (p.2 : ℝ))).1,
      ⟨(diskProdIntervalRetraction (h.choose_spec.choose, (p.2 : ℝ))).2,
        diskProdIntervalRetraction_snd_mem (ball_subset_closedBall h.choose_spec.choose_spec.1) p.2.2⟩)
    else p

omit [T2Space X] in
lemma openCellRetraction_of_not_exists {n : ℕ} {p : X × I}
    (h : ¬ ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ),
      y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = p.1) : openCellRetraction A n p = p := by
  unfold openCellRetraction; rw [dif_neg h]

lemma openCellRetraction_of_mem_relativeSkeleton {n : ℕ} {p : X × I} (hp : p.1 ∈ relativeSkeleton A n) : openCellRetraction A n p = p := by
  apply openCellRetraction_of_not_exists
  rintro ⟨i, y, hy, hi, hx⟩
  rcases hp with hp | hp
  · exact Set.disjoint_left.mp (A.disjoint_openCell_subcomplex_of_not_mem hi) ⟨y, hy, hx⟩ hp
  · exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) hp ⟨y, hy, hx⟩

omit [T2Space X] in
lemma openCellRetraction_of_snd_eq_zero {n : ℕ} {p : X × I} (hp : p.2 = 0) : openCellRetraction A n p = p := by
  by_cases h : ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ),
      y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = p.1
  · unfold openCellRetraction; rw [dif_pos h]
    obtain ⟨x, t⟩ := p
    simp only at hp; subst hp
    have hy := h.choose_spec.choose_spec.1
    have hx := h.choose_spec.choose_spec.2.2
    ext
    · simp only [Icc.coe_zero, diskProdIntervalRetraction_mk_zero _ (ball_subset_closedBall hy)]; exact hx
    · simp only [Icc.coe_zero, diskProdIntervalRetraction_mk_zero _ (ball_subset_closedBall hy)]
  · exact openCellRetraction_of_not_exists A h

lemma openCellRetraction_of_mem_bottomUnionSubcomplexProd {n : ℕ} {p : X × I} (hp : p ∈ bottomUnionSubcomplexProd A) : openCellRetraction A n p = p := by
  rcases hp with hp | hp
  · exact openCellRetraction_of_snd_eq_zero A hp
  · exact openCellRetraction_of_mem_relativeSkeleton A (subcomplex_subset_relativeSkeleton A n hp)

lemma openCellRetraction_map {n : ℕ} {i : cell (univ : Set X) n} (hi : i ∉ A.I n) {y : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) (t : I) :
    openCellRetraction A n (map n i y, t) =
      (map n i (diskProdIntervalRetraction (y, (t : ℝ))).1, ⟨(diskProdIntervalRetraction (y, (t : ℝ))).2, diskProdIntervalRetraction_snd_mem hy t.2⟩) := by
  rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
  · have hyb : y ∈ ball (0 : Fin n → ℝ) 1 := mem_ball.mpr hlt
    have h : ∃ (j : cell (univ : Set X) n) (y' : Fin n → ℝ),
        y' ∈ ball (0 : Fin n → ℝ) 1 ∧ j ∉ A.I n ∧ map n j y' = map n i y := ⟨i, y, hyb, hi, rfl⟩
    unfold openCellRetraction; rw [dif_pos h]
    obtain ⟨hij, hyy⟩ := eq_of_map_eq_map h.choose_spec.choose_spec.1 hyb
      h.choose_spec.choose_spec.2.2
    ext
    · simp only [hyy]; simp only [hij]
    · simp only [hyy]
  · have hfr : map n i y ∈ relativeSkeleton A n := skeletonLT_subset_relativeSkeleton A n
      (cellFrontier_subset_skeletonLT n i ⟨y, by simpa using heq, rfl⟩)
    rw [openCellRetraction_of_mem_relativeSkeleton A hfr]
    have := diskProdIntervalRetraction_of_mem_sphere (E := Fin n → ℝ) (by simpa using heq) t.2
    ext
    · simp only [this]
    · simp only [this]

lemma openCellRetraction_mem {n : ℕ} {p : X × I} (hp : p.1 ∈ relativeSkeleton A (n + 1)) :
    (openCellRetraction A n p).1 ∈ relativeSkeleton A (n + 1) ∧ ((openCellRetraction A n p).2 = 0 ∨ (openCellRetraction A n p).1 ∈ relativeSkeleton A n) := by
  by_cases h : ∃ (i : cell (univ : Set X) n) (y : Fin n → ℝ),
      y ∈ ball (0 : Fin n → ℝ) 1 ∧ i ∉ A.I n ∧ map n i y = p.1
  · obtain ⟨i, y, hy, hi, hx⟩ := h
    obtain ⟨x, t⟩ := p
    simp only at hx; subst hx
    rw [openCellRetraction_map A hi (ball_subset_closedBall hy) t]
    rcases diskProdIntervalRetraction_mem (ball_subset_closedBall hy) t.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨skeletonLT_subset_relativeSkeleton A _ (closedCell_subset_skeletonLT n i ⟨_, h1, rfl⟩), Or.inl ?_⟩
      ext; exact h2
    · have : map n i (diskProdIntervalRetraction (y, (t : ℝ))).1 ∈ relativeSkeleton A n :=
        skeletonLT_subset_relativeSkeleton A n (cellFrontier_subset_skeletonLT n i ⟨_, h1, rfl⟩)
      exact ⟨relativeSkeleton_mono A (Nat.le_succ n) this, Or.inr this⟩
  · rw [openCellRetraction_of_not_exists A h]
    refine ⟨hp, ?_⟩
    right
    rcases hp with hp | hp
    · exact Or.inl hp
    · rw [skeletonLT_succ_eq_union_closedCell] at hp
      rcases hp with hp | hp
      · exact Or.inr hp
      · obtain ⟨i, y, hy, hx⟩ := mem_iUnion.mp hp
        rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
        · by_cases hi : i ∈ A.I n
          · exact Or.inl (A.openCell_subset_of_mem hi ⟨y, mem_ball.mpr hlt, hx⟩)
          · exact absurd ⟨i, y, mem_ball.mpr hlt, hi, hx⟩ h
        · exact Or.inr (cellFrontier_subset_skeletonLT n i ⟨y, by simpa using heq, hx⟩)

lemma continuous_openCellRetraction_closedCell {n : ℕ} {i : cell (univ : Set X) n} (hi : i ∉ A.I n) :
    Continuous (fun p : closedCell n i × I => openCellRetraction A n ((p.1 : X), p.2)) := by
  apply (isQuotientMap_closedBallToClosedCell n i).continuous_lift_prod_left
  have hmodel : Continuous (fun p : closedBall (0 : Fin n → ℝ) 1 × I =>
      diskProdIntervalRetraction ((p.1 : Fin n → ℝ), (p.2 : ℝ))) :=
    continuousOn_diskProdIntervalRetraction.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  have hcont : Continuous (fun p : closedBall (0 : Fin n → ℝ) 1 × I =>
      ((map n i (diskProdIntervalRetraction ((p.1 : Fin n → ℝ), (p.2 : ℝ))).1,
        ⟨(diskProdIntervalRetraction ((p.1 : Fin n → ℝ), (p.2 : ℝ))).2, diskProdIntervalRetraction_snd_mem p.1.2 p.2.2⟩) : X × I)) := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuousOn n i).comp_continuous (continuous_fst.comp hmodel)
        fun p => diskProdIntervalRetraction_fst_mem p.1.2 p.2.2
    · exact (continuous_snd.comp hmodel).subtype_mk _
  convert hcont using 1
  funext p
  exact openCellRetraction_map A hi p.1.2 p.2

lemma continuousOn_openCellRetraction [RelCWComplex.FiniteType (univ : Set X)] (n : ℕ) :
    ContinuousOn (openCellRetraction A n) ((relativeSkeleton A (n + 1)) ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S : Set (X × I) := (relativeSkeleton A (n + 1)) ×ˢ univ
  let K : Option (cell (univ : Set X) n) → Set S
    | none => {p | (p : X × I).1 ∈ relativeSkeleton A n}
    | some i => {p | (p : X × I).1 ∈ closedCell n i}
  have hval : Continuous (fun p : S => (p : X × I).1) := by fun_prop
  refine LocallyFinite.continuous (f := K) (locallyFinite_of_finite K) ?_ ?_ ?_
  · refine eq_univ_of_forall fun p => ?_
    have hp : (p : X × I).1 ∈ relativeSkeleton A (n + 1) := p.2.1
    rcases hp with hp | hp
    · exact mem_iUnion.mpr ⟨none, Or.inl hp⟩
    · rw [skeletonLT_succ_eq_union_closedCell] at hp
      rcases hp with hp | hp
      · exact mem_iUnion.mpr ⟨none, Or.inr hp⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨some i, hi⟩
  · rintro (_ | i)
    · exact (isClosed_relativeSkeleton A n).preimage hval
    · exact isClosed_closedCell.preimage hval
  · rintro (_ | i)
    · refine (continuous_subtype_val.continuousOn).congr ?_
      intro p hp
      exact openCellRetraction_of_mem_relativeSkeleton A hp
    · by_cases hi : i ∈ A.I n
      · refine (continuous_subtype_val.continuousOn).congr ?_
        intro p hp
        exact openCellRetraction_of_mem_relativeSkeleton A (subcomplex_subset_relativeSkeleton A n (A.closedCell_subset_of_mem hi hp))
      · rw [continuousOn_iff_continuous_domRestrict]
        let θ : K (some i) → closedCell n i × I := fun p => (⟨(p.1 : X × I).1, p.2⟩, (p.1 : X × I).2)
        have hθ : Continuous θ := by fun_prop
        exact (continuous_openCellRetraction_closedCell A hi).comp hθ

noncomputable def iteratedOpenCellRetraction : ℕ → (X × I → X × I)
  | 0 => id
  | k + 1 => iteratedOpenCellRetraction k ∘ openCellRetraction A k

lemma iteratedOpenCellRetraction_of_mem_bottomUnionSubcomplexProd (k : ℕ) {p : X × I} (hp : p ∈ bottomUnionSubcomplexProd A) : iteratedOpenCellRetraction A k p = p := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iteratedOpenCellRetraction, Function.comp_apply, openCellRetraction_of_mem_bottomUnionSubcomplexProd A hp, ih]

lemma iteratedOpenCellRetraction_mem (k : ℕ) {p : X × I} (hp : p.1 ∈ relativeSkeleton A k) : iteratedOpenCellRetraction A k p ∈ bottomUnionSubcomplexProd A := by
  induction k generalizing p with
  | zero =>
    rcases hp with hp | hp
    · exact Or.inr hp
    · simp [CWComplex.skeletonLT_zero_eq_empty] at hp
  | succ k ih =>
    simp only [iteratedOpenCellRetraction, Function.comp_apply]
    obtain ⟨h1, h2 | h2⟩ := openCellRetraction_mem A hp
    · rw [iteratedOpenCellRetraction_of_mem_bottomUnionSubcomplexProd A k (Or.inl h2)]; exact Or.inl h2
    · exact ih h2

lemma continuousOn_iteratedOpenCellRetraction [RelCWComplex.FiniteType (univ : Set X)] (k : ℕ) :
    ContinuousOn (iteratedOpenCellRetraction A k) ((relativeSkeleton A k) ×ˢ univ) := by
  induction k with
  | zero => exact continuousOn_id
  | succ k ih =>
    simp only [iteratedOpenCellRetraction]
    have hW : ContinuousOn (iteratedOpenCellRetraction A k) ((univ ×ˢ {0}) ∪ (relativeSkeleton A k) ×ˢ univ) := by
      refine ContinuousOn.union_of_isClosed ?_ ih (isClosed_univ.prod isClosed_singleton)
        ((isClosed_relativeSkeleton A k).prod isClosed_univ)
      refine continuousOn_id.congr ?_
      rintro p ⟨-, hp⟩
      exact iteratedOpenCellRetraction_of_mem_bottomUnionSubcomplexProd A k (Or.inl hp)
    refine hW.comp (continuousOn_openCellRetraction A k) ?_
    intro p hp
    obtain ⟨h1, h2 | h2⟩ := openCellRetraction_mem A hp.1
    · exact Or.inl ⟨mem_univ _, h2⟩
    · exact Or.inr ⟨h2, mem_univ _⟩

variable [RelCWComplex.Finite (univ : Set X)]

def cylinderRetraction : C(X × I, X × I) :=
  ⟨iteratedOpenCellRetraction A (exists_skeletonLT_eq_univ X).choose, by
    have hd := (exists_skeletonLT_eq_univ X).choose_spec
    have h := continuousOn_iteratedOpenCellRetraction A (exists_skeletonLT_eq_univ X).choose
    rw [relativeSkeleton, hd, union_univ, univ_prod_univ] at h
    exact continuousOn_univ.mp h⟩

lemma cylinderRetraction_mem (p : X × I) : cylinderRetraction A p ∈ bottomUnionSubcomplexProd A := by
  apply iteratedOpenCellRetraction_mem
  have hd := (exists_skeletonLT_eq_univ X).choose_spec
  rw [relativeSkeleton, hd]; exact Or.inr (mem_univ _)

lemma cylinderRetraction_of_mem {p : X × I} (hp : p ∈ bottomUnionSubcomplexProd A) : cylinderRetraction A p = p :=
  iteratedOpenCellRetraction_of_mem_bottomUnionSubcomplexProd A _ hp

@[simp] lemma cylinderRetraction_mk_zero (x : X) : cylinderRetraction A (x, 0) = (x, 0) :=
  cylinderRetraction_of_mem A (Or.inl rfl)

@[simp] lemma cylinderRetraction_of_mem_subcomplex {x : X} (hx : x ∈ (A : Set X)) (t : I) :
    cylinderRetraction A (x, t) = (x, t) :=
  cylinderRetraction_of_mem A (Or.inr hx)

def homotopyExtension {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (H : C(A × I, Y))
    (hH : ∀ a : A, H (a, 0) = f a) : C(X × I, Y) := by
  classical
  let g : X × I → Y := fun p => if h : p.1 ∈ (A : Set X) then H (⟨p.1, h⟩, p.2) else f p.1
  have hg : ContinuousOn g (bottomUnionSubcomplexProd A) := by
    have hT : bottomUnionSubcomplexProd A = (univ ×ˢ {0}) ∪ ((A : Set X) ×ˢ univ) := by
      ext p
      simp only [bottomUnionSubcomplexProd, mem_setOf_eq, mem_union, mem_prod, mem_univ, true_and, and_true,
        mem_singleton_iff]
    rw [hT]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_singleton)
      (A.closed.prod isClosed_univ)
    · refine (f.continuous.comp continuous_fst).continuousOn.congr ?_
      rintro ⟨x, t⟩ ⟨-, ht⟩
      rw [mem_singleton_iff] at ht; subst ht
      by_cases h : x ∈ (A : Set X)
      · simp only [g, dif_pos h]; exact hH ⟨x, h⟩
      · simp only [g, dif_neg h, Function.comp_apply]
    · rw [continuousOn_iff_continuous_domRestrict]
      have : ((A : Set X) ×ˢ (univ : Set I)).domRestrict g =
          fun p : ↥((A : Set X) ×ˢ (univ : Set I)) => H (⟨p.1.1, p.2.1⟩, p.1.2) := by
        funext p; simp only [Set.domRestrict_apply, g, dif_pos p.2.1]
      rw [this]; fun_prop
  exact ⟨g ∘ cylinderRetraction A, hg.comp_continuous (cylinderRetraction A).continuous (cylinderRetraction_mem A)⟩

lemma homotopyExtension_apply_zero {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (H : C(A × I, Y))
    (hH : ∀ a : A, H (a, 0) = f a) (x : X) : homotopyExtension A f H hH (x, 0) = f x := by
  classical
  show (fun p : X × I => if h : p.1 ∈ (A : Set X) then H (⟨p.1, h⟩, p.2) else f p.1)
    (cylinderRetraction A (x, 0)) = f x
  rw [cylinderRetraction_mk_zero]
  by_cases h : x ∈ (A : Set X)
  · simp only [dif_pos h]; exact hH ⟨x, h⟩
  · simp only [dif_neg h]

lemma homotopyExtension_apply_of_mem {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (H : C(A × I, Y))
    (hH : ∀ a : A, H (a, 0) = f a) (a : A) (t : I) : homotopyExtension A f H hH (a, t) = H (a, t) := by
  classical
  show (fun p : X × I => if h : p.1 ∈ (A : Set X) then H (⟨p.1, h⟩, p.2) else f p.1)
    (cylinderRetraction A (a, t)) = H (a, t)
  rw [cylinderRetraction_of_mem_subcomplex A a.2]
  simp only [dif_pos (show ((a : X) ∈ (A : Set X)) from a.2)]

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
