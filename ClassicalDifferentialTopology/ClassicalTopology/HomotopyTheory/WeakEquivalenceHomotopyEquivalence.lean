import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.MapCylinderDeformationRetract
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CylinderRetractionOfCells

open scoped unitInterval Topology Topology.Homotopy
open Set Metric Topology

noncomputable section

universe u v w

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

namespace Cube

variable {k : ℕ}

def toClosedBall (k : ℕ) : C(I^(Fin k), Fin k → ℝ) := ⟨fun u j => 2 * (u j : ℝ) - 1, by fun_prop⟩

@[simp] lemma toClosedBall_apply (u : I^(Fin k)) (j : Fin k) : toClosedBall k u j = 2 * (u j : ℝ) - 1 := rfl

lemma toClosedBall_mem_closedBall (u : I^(Fin k)) : toClosedBall k u ∈ closedBall (0 : Fin k → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  exact abs_two_mul_sub_one_le_one (u j)

lemma toClosedBall_mem_sphere_of_mem_boundary {u : I^(Fin k)} (hu : u ∈ Cube.boundary (Fin k)) :
    toClosedBall k u ∈ sphere (0 : Fin k → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (mem_closedBall_zero_iff.1 (toClosedBall_mem_closedBall u)) ?_
  obtain ⟨j, hj⟩ := hu
  calc (1 : ℝ) = ‖toClosedBall k u j‖ := by
        rcases hj with h | h <;> simp [h] <;> norm_num
    _ ≤ ‖toClosedBall k u‖ := norm_le_pi_norm _ j

def ofClosedBall (k : ℕ) : C((Fin k → ℝ), I^(Fin k)) :=
  ⟨fun v j => Set.projIcc 0 1 zero_le_one ((v j + 1) / 2),
    continuous_pi fun j => continuous_projIcc.comp (by fun_prop)⟩

@[simp] lemma ofClosedBall_toClosedBall (u : I^(Fin k)) : ofClosedBall k (toClosedBall k u) = u := by
  ext j
  simp only [ofClosedBall, ContinuousMap.coe_mk, toClosedBall_apply]
  rw [show (2 * (u j : ℝ) - 1 + 1) / 2 = u j by ring, Set.projIcc_val]

lemma toClosedBall_ofClosedBall {v : Fin k → ℝ} (hv : v ∈ closedBall (0 : Fin k → ℝ) 1) :
    toClosedBall k (ofClosedBall k v) = v := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hv
  ext j
  have h := hv j
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [toClosedBall_apply, ofClosedBall, ContinuousMap.coe_mk]
  rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  ring

lemma ofClosedBall_mem_boundary {v : Fin k → ℝ} (hv : v ∈ sphere (0 : Fin k → ℝ) 1) :
    ofClosedBall k v ∈ Cube.boundary (Fin k) := by
  rw [mem_sphere_zero_iff_norm] at hv
  have hle : ∀ j, |v j| ≤ 1 := fun j => by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm v j).trans hv.le
  by_contra hne
  have hlt : ∀ j, |v j| < 1 := by
    intro j
    refine lt_of_le_of_ne (hle j) fun h => hne ⟨j, ?_⟩
    rcases (abs_eq zero_le_one).1 h with h | h
    · right; simp only [ofClosedBall, ContinuousMap.coe_mk, h]; norm_num [Set.projIcc_of_right_le]
    · left; simp only [ofClosedBall, ContinuousMap.coe_mk, h]; norm_num [Set.projIcc_of_le_left]
  have : ‖v‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun j => by rw [Real.norm_eq_abs]; exact hlt j
  exact absurd hv this.ne

end Cube

section

open RelCWComplex

variable {W : Type w} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
  [RelCWComplex.Finite (univ : Set W)]
  {Z : Type v} [TopologicalSpace Z] {C : Set Z}

def CubeMapsCompressRelBoundary (Z : Type v) [TopologicalSpace Z] (C : Set Z) : Prop :=
  ∀ (k : ℕ) (φ : C(I^(Fin k), Z)), (∀ u ∈ Cube.boundary (Fin k), φ u ∈ C) →
    ∃ φ' : C(I^(Fin k), Z), (∀ u, φ' u ∈ C) ∧ φ.HomotopicRel φ' (Cube.boundary (Fin k))

theorem cubeMapsCompressRelBoundary_of_trivial (hj : ∀ z : Z, ∃ c ∈ C, Joined z c)
    (ht : ∀ (n : ℕ) (c : Z) (hc : c ∈ C) (b : RelativeHomotopyGroup n Z C c hc), b = ⟦GenLoop.const⟧) :
    CubeMapsCompressRelBoundary Z C := by
  intro k φ hφ
  cases k with
  | zero =>
    obtain ⟨c, hc, ⟨γ⟩⟩ := hj (φ 0)
    refine ⟨ContinuousMap.const _ c, fun _ => hc, ⟨?_⟩⟩
    refine
      { toFun := fun p => γ p.1, continuous_toFun := (by fun_prop), map_zero_left := fun u => ?_,
        map_one_left := fun u => ?_, prop' := ?_ }
    · rw [γ.source]; exact congrArg φ (Subsingleton.elim _ _)
    · rw [γ.target]; rfl
    · rintro t u ⟨j, _⟩; exact j.elim0
  | succ n => exact exists_homotopicRel_mem_of_relativeHomotopyGroup_trivial (ht n) φ hφ

variable (C)

theorem exists_homotopic_succ_skeletonLT_mem (hZ : CubeMapsCompressRelBoundary Z C) (k : ℕ) (g : C(W, Z))
    (hg : ∀ w ∈ (skeletonLT (univ : Set W) (k : ℕ∞) : Set W), g w ∈ C) :
    ∃ g' : C(W, Z), g.Homotopic g' ∧
      ∀ w ∈ (skeletonLT (univ : Set W) ((k + 1 : ℕ) : ℕ∞) : Set W), g' w ∈ C := by
  classical
  let χ : ∀ i : cell (univ : Set W) k, (Fin k → ℝ) → W := fun i => map k i
  have hχc : ∀ i, Continuous fun u : I^(Fin k) => χ i (Cube.toClosedBall k u) := fun i =>
    (RelCWComplex.continuousOn k i).comp_continuous (Cube.toClosedBall k).continuous
      Cube.toClosedBall_mem_closedBall
  let φ : ∀ i : cell (univ : Set W) k, C(I^(Fin k), Z) := fun i =>
    ⟨fun u => g (χ i (Cube.toClosedBall k u)), g.continuous.comp (hχc i)⟩
  have hφb : ∀ i, ∀ u ∈ Cube.boundary (Fin k), φ i u ∈ C := fun i u hu =>
    hg _ (cellFrontier_subset_skeletonLT k i ⟨_, Cube.toClosedBall_mem_sphere_of_mem_boundary hu, rfl⟩)
  choose φ' hφ'C hH using fun i => hZ k (φ i) (hφb i)
  have H : ∀ i, (φ i).HomotopyRel (φ' i) (Cube.boundary (Fin k)) := fun i => (hH i).some
  let hfun : I × W → Z := fun p =>
    if h : ∃ i : cell (univ : Set W) k, p.2 ∈ openCell k i then
      H h.choose (p.1, Cube.ofClosedBall k ((map k h.choose).symm p.2))
    else g p.2
  have hskel : ∀ t, ∀ w ∈ (skeletonLT (univ : Set W) (k : ℕ∞) : Set W), hfun (t, w) = g w := by
    intro t w hw
    have : ¬ ∃ i : cell (univ : Set W) k, w ∈ openCell k i := fun ⟨i, hi⟩ =>
      (disjoint_skeletonLT_openCell (le_refl (k : ℕ∞))).le_bot ⟨hw, hi⟩
    simp only [hfun, this, dif_neg, not_false_eq_true]
  have hcell : ∀ t (i : cell (univ : Set W) k), ∀ v ∈ closedBall (0 : Fin k → ℝ) 1,
      hfun (t, χ i v) = H i (t, Cube.ofClosedBall k v) := by
    intro t i v hv
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
    · have hvb : v ∈ ball (0 : Fin k → ℝ) 1 := mem_ball_zero_iff.2 hlt
      have hmem : χ i v ∈ openCell k i := ⟨v, hvb, rfl⟩
      have hex : ∃ j : cell (univ : Set W) k, χ i v ∈ openCell k j := ⟨i, hmem⟩
      have hji : hex.choose = i := by
        have h := hex.choose_spec
        have := eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨_, h, hmem⟩)
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
        exact this
      have hsrc : v ∈ (map k i).source := by rw [source_eq]; exact hvb
      simp only [hfun, hex, dif_pos]
      rw [hji, show (map k i).symm (χ i v) = v from (map k i).left_inv hsrc]
    · have hvs : v ∈ sphere (0 : Fin k → ℝ) 1 := mem_sphere_zero_iff_norm.2 heq
      have hw : χ i v ∈ (skeletonLT (univ : Set W) (k : ℕ∞) : Set W) :=
        cellFrontier_subset_skeletonLT k i ⟨v, hvs, rfl⟩
      rw [hskel t _ hw, (H i).eq_fst t (Cube.ofClosedBall_mem_boundary hvs)]
      change g (χ i v) = g (χ i (Cube.toClosedBall k (Cube.ofClosedBall k v)))
      rw [Cube.toClosedBall_ofClosedBall hv]
  have hskel_succ : (skeletonLT (univ : Set W) ((k + 1 : ℕ) : ℕ∞) : Set W) =
      (skeletonLT (univ : Set W) (k : ℕ∞) : Set W) ∪ ⋃ i : cell (univ : Set W) k, closedCell k i := by
    rw [Nat.cast_succ, skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
  have hcont : ContinuousOn hfun (univ ×ˢ (skeletonLT (univ : Set W) ((k + 1 : ℕ) : ℕ∞) : Set W)) := by
    let F : Option (cell (univ : Set W) k) → Set (I × W) := fun o =>
      o.elim (univ ×ˢ (skeletonLT (univ : Set W) (k : ℕ∞) : Set W)) fun i => univ ×ˢ closedCell k i
    have hF : (univ ×ˢ (skeletonLT (univ : Set W) ((k + 1 : ℕ) : ℕ∞) : Set W)) = ⋃ o, F o := by
      rw [hskel_succ, prod_union, prod_iUnion]
      ext p
      simp only [F, mem_union, mem_iUnion]
      constructor
      · rintro (h | ⟨i, h⟩)
        · exact ⟨none, h⟩
        · exact ⟨some i, h⟩
      · rintro ⟨_ | i, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, h⟩
    rw [hF]
    haveI : Finite (cell (univ : Set W) k) := RelCWComplex.FiniteType.finite_cell k
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite F) (fun o => ?_) (fun o => ?_)
    · cases o with
      | none => exact isClosed_univ.prod (skeletonLT (univ : Set W) _).closed
      | some i => exact isClosed_univ.prod isClosed_closedCell
    · cases o with
      | none =>
        exact (g.continuous.comp continuous_snd).continuousOn.congr fun p ⟨_, hp⟩ => hskel p.1 p.2 hp
      | some i =>
        let S : Set (I × W) := univ ×ˢ closedCell k i
        let Ψ : I × (I^(Fin k)) → S := fun q =>
          ⟨(q.1, χ i (Cube.toClosedBall k q.2)), ⟨mem_univ _, _, Cube.toClosedBall_mem_closedBall _, rfl⟩⟩
        have hΨc : Continuous Ψ := (continuous_fst.prodMk ((hχc i).comp continuous_snd)).subtype_mk _
        have hΨs : Function.Surjective Ψ := by
          rintro ⟨⟨t, w⟩, -, v, hv, hw⟩
          refine ⟨(t, Cube.ofClosedBall k v), Subtype.ext (Prod.ext rfl ?_)⟩
          change χ i (Cube.toClosedBall k (Cube.ofClosedBall k v)) = w
          rw [Cube.toClosedBall_ofClosedBall hv]; exact hw
        have hΨq : IsQuotientMap Ψ := (hΨc.isClosedMap).isQuotientMap hΨc hΨs
        change ContinuousOn hfun S
        rw [continuousOn_iff_continuous_restrict, hΨq.continuous_iff]
        have : S.domRestrict hfun ∘ Ψ = fun q => H i (q.1, q.2) := by
          funext q
          change hfun (q.1, χ i (Cube.toClosedBall k q.2)) = _
          rw [hcell q.1 i _ (Cube.toClosedBall_mem_closedBall _), Cube.ofClosedBall_toClosedBall]
        rw [this]
        exact (H i).continuous
  let A : Subcomplex (univ : Set W) := skeletonLT (univ : Set W) ((k + 1 : ℕ) : ℕ∞)
  let HA : C(A × I, Z) := ⟨fun p => hfun (p.2, (p.1 : W)),
    hcont.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      fun p => ⟨mem_univ _, p.1.2⟩⟩
  have hval : ∀ (t : I) (a : A), (hfun (t, (a : W)) ∈ C ∨ t ≠ 1) ∧ (hfun (0, (a : W)) = g a) := by
    intro t a
    have ha : (a : W) ∈ (skeletonLT (univ : Set W) ((k + 1 : ℕ) : ℕ∞) : Set W) := a.2
    rw [hskel_succ] at ha
    rcases ha with ha | ha
    · refine ⟨Or.inl ?_, hskel 0 _ ha⟩
      rw [hskel t _ ha]; exact hg _ ha
    · obtain ⟨i, v, hv, hav⟩ := mem_iUnion.1 ha
      rw [← hav]
      refine ⟨?_, ?_⟩
      · by_cases ht : t = 1
        · left; subst ht
          rw [hcell 1 i v hv, (H i).apply_one]; exact hφ'C i _
        · exact Or.inr ht
      · rw [hcell 0 i v hv, (H i).apply_zero]
        change g (χ i (Cube.toClosedBall k (Cube.ofClosedBall k v))) = g (χ i v)
        rw [Cube.toClosedBall_ofClosedBall hv]
  have hHA : ∀ a : A, HA (a, 0) = g a := fun a => (hval 0 a).2
  let E := homotopyExtension A g HA hHA
  refine ⟨⟨fun w => E (w, 1), E.continuous.comp (by fun_prop)⟩,
    ⟨{ toFun := fun p => E (p.2, p.1), continuous_toFun := E.continuous.comp (by fun_prop),
       map_zero_left := fun w => homotopyExtension_apply_zero A g HA hHA w,
       map_one_left := fun w => rfl }⟩, fun w hw => ?_⟩
  change E (w, 1) ∈ C
  rw [show E (w, 1) = HA (⟨w, hw⟩, 1) from homotopyExtension_apply_of_mem A g HA hHA ⟨w, hw⟩ 1]
  exact ((hval 1 ⟨w, hw⟩).1).resolve_right (fun h => h rfl)

theorem exists_homotopic_forall_mem_of_trivial (hj : ∀ z : Z, ∃ c ∈ C, Joined z c)
    (ht : ∀ (n : ℕ) (c : Z) (hc : c ∈ C) (b : RelativeHomotopyGroup n Z C c hc), b = ⟦GenLoop.const⟧)
    (g : C(W, Z)) : ∃ g' : C(W, Z), g.Homotopic g' ∧ ∀ w, g' w ∈ C := by
  have hZ := cubeMapsCompressRelBoundary_of_trivial hj ht
  have step : ∀ k : ℕ, ∃ g' : C(W, Z), g.Homotopic g' ∧
      ∀ w ∈ (skeletonLT (univ : Set W) (k : ℕ∞) : Set W), g' w ∈ C := by
    intro k
    induction k with
    | zero =>
      refine ⟨g, ContinuousMap.Homotopic.refl g, fun w hw => ?_⟩
      rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hw
      exact absurd hw (Set.notMem_empty w)
    | succ k ih =>
      obtain ⟨g₁, h₁, hg₁⟩ := ih
      obtain ⟨g₂, h₂, hg₂⟩ := exists_homotopic_succ_skeletonLT_mem C hZ k g₁ hg₁
      exact ⟨g₂, h₁.trans h₂, hg₂⟩
  obtain ⟨d, hd⟩ := exists_skeletonLT_eq_univ W
  obtain ⟨g', h, hg'⟩ := step d
  exact ⟨g', h, fun w => hg' w (by rw [hd]; exact mem_univ w)⟩

end

section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem IsWeakHomotopyEquiv.of_comp_left {Z : Type w} [TopologicalSpace Z] {f : C(Y, Z)} {g : C(X, Y)}
    (hf : IsWeakHomotopyEquiv f) (hfg : IsWeakHomotopyEquiv (f.comp g)) : IsWeakHomotopyEquiv g := by
  refine ⟨?_, fun n x => ?_⟩
  · have h := hfg.1; rw [zerothHomotopyMap_comp] at h
    exact (Function.Bijective.of_comp_iff' hf.1 _).1 h
  · have h := hfg.2 n x; rw [homotopyGroupMap_comp] at h
    exact (Function.Bijective.of_comp_iff' (hf.2 n (g x)) _).1 h

variable [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]

theorem IsWeakHomotopyEquiv.exists_right_homotopy_inverse (f : C(X, Y)) (hf : IsWeakHomotopyEquiv f) :
    ∃ g : C(Y, X), (f.comp g).Homotopic (ContinuousMap.id Y) := by
  obtain ⟨g₁, hg₁, hC⟩ := exists_homotopic_forall_mem_of_trivial (CylinderOfMap.domainEnd f) (CylinderOfMap.exists_joined_mem_domainEnd f hf)
    (fun n c hc b => RelativeHomotopyGroup.eq_const_of_isWeakHomotopyEquiv_subsetInclusion (CylinderOfMap.isWeakHomotopyEquiv_subsetInclusion_domainEnd f hf)
      n c hc b) (CylinderOfMap.codomainInclusion f)
  let g : C(Y, X) := ((CylinderOfMap.homeomorphRangeDomainInclusion f).symm : C(Set.range (CylinderOfMap.domainInclusion f), X)).comp
    ⟨fun y => ⟨g₁ y, hC y⟩, g₁.continuous.subtype_mk _⟩
  have hg : (CylinderOfMap.domainInclusion f).comp g = g₁ := by
    ext y
    change ((CylinderOfMap.homeomorphRangeDomainInclusion f) ((CylinderOfMap.homeomorphRangeDomainInclusion f).symm ⟨g₁ y, hC y⟩) : CylinderOfMap f) = g₁ y
    rw [Homeomorph.apply_symm_apply]
  refine ⟨g, ?_⟩
  have e1 : f.comp g = (CylinderOfMap.retraction f).comp ((CylinderOfMap.domainInclusion f).comp g) :=
    ContinuousMap.ext fun _ => rfl
  rw [e1, hg, ← CylinderOfMap.retraction_comp_codomainInclusion f]
  exact (ContinuousMap.Homotopic.refl (CylinderOfMap.retraction f)).comp hg₁.symm

variable [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

theorem exists_homotopyEquiv_toFun_eq (f : C(X, Y)) (hf : IsWeakHomotopyEquiv f) : ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨g, hfg⟩ := hf.exists_right_homotopy_inverse f
  have hg : IsWeakHomotopyEquiv g :=
    IsWeakHomotopyEquiv.of_comp_left hf (IsWeakHomotopyEquiv.of_homotopy hfg.some.symm isWeakHomotopyEquiv_id)
  obtain ⟨h, hgh⟩ := hg.exists_right_homotopy_inverse g
  have hgf : (g.comp f).Homotopic (ContinuousMap.id X) := by
    have h1 : (g.comp f).Homotopic ((g.comp f).comp (g.comp h)) := by
      have := (ContinuousMap.Homotopic.refl (g.comp f)).comp hgh.symm
      rwa [ContinuousMap.comp_id] at this
    have h2 : ((g.comp f).comp (g.comp h)).Homotopic (g.comp h) := by
      have := (ContinuousMap.Homotopic.refl g).comp (hfg.comp (ContinuousMap.Homotopic.refl h))
      rw [ContinuousMap.id_comp] at this
      exact this
    exact (h1.trans h2).trans hgh
  exact ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg }, rfl⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
