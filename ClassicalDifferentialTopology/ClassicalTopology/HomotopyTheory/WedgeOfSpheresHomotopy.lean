import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyGroupMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToCellularMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SpherePowerCWComplex

open Set Metric Topology Function unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex

section

variable {N : Type*} {J : Type*} {Y : J → Type*} [∀ j, TopologicalSpace (Y j)] (y : ∀ j, Y j)

abbrev projContinuousMap (j : J) : C((∀ j, Y j), Y j) := ⟨fun p => p j, continuous_apply j⟩

theorem HomotopyGroup.bijective_pi_map_proj :
    Function.Bijective (fun a : HomotopyGroup N (∀ j, Y j) y => fun j => HomotopyGroup.map (projContinuousMap j) a) := by
  constructor
  · intro a b h
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    simp only [HomotopyGroup.map_mk] at h
    have hj : ∀ j, GenLoop.Homotopic (GenLoop.map (projContinuousMap j) p) (GenLoop.map (projContinuousMap j) q) :=
      fun j => Quotient.exact (congr_fun h j)
    have H := fun j => (hj j).some
    apply Quotient.sound
    refine ⟨{ toFun := fun ty => fun j => H j ty
              continuous_toFun := continuous_pi fun j => (H j).continuous
              map_zero_left := fun z => funext fun j => (H j).apply_zero z
              map_one_left := fun z => funext fun j => (H j).apply_one z
              prop' := fun t z hz => funext fun j => (H j).prop' t z hz }⟩
  · intro c
    choose p hp using fun j => Quotient.exists_rep (c j)
    refine ⟨⟦⟨⟨fun z j => p j z, continuous_pi fun j => (p j).1.continuous⟩, fun z hz => funext fun j => (p j).2 z hz⟩⟧, ?_⟩
    funext j
    show HomotopyGroup.map (projContinuousMap j) _ = c j
    rw [HomotopyGroup.map_mk, ← hp j]
    rfl

end

section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]

def cubeEmbedding (k : ℕ) : C(I^(Fin k), Fin k → ℝ) := ⟨fun y i => (y i : ℝ), by fun_prop⟩

lemma cubeEmbedding_injective (k : ℕ) : Function.Injective (cubeEmbedding k) := by
  intro y y' h; funext i; exact Subtype.ext (congr_fun h i)

def cylinderEmbedding (k : ℕ) : C(I × I^(Fin k), Fin (k + 1) → ℝ) :=
  ⟨fun p => Fin.cons (p.1 : ℝ) (fun i => (p.2 i : ℝ)), by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop⟩

lemma cylinderEmbedding_injective (k : ℕ) : Function.Injective (cylinderEmbedding k) := by
  intro p q h
  have h0 := congr_fun h 0
  simp only [cylinderEmbedding, ContinuousMap.coe_mk, Fin.cons_zero] at h0
  have hs : ∀ j : Fin k, (p.2 j : ℝ) = q.2 j := fun j => by
    have := congr_fun h j.succ
    simpa [cylinderEmbedding] using this
  exact Prod.ext (Subtype.ext h0) (funext fun j => Subtype.ext (hs j))

variable {a : Y} (ha0 : a ∈ (skeletonLT (univ : Set Y) 1 : Set Y)) (m : ℕ) (hm : 1 ≤ m)

abbrev inclusionContinuousMap (A : Set Y) : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev skeletonBasePointOfMem : (skeletonLT (univ : Set Y) m : Set Y) :=
  ⟨a, skeletonLT_mono (by exact_mod_cast hm) ha0⟩

include ha0 hm in
theorem HomotopyGroup.surjective_map_inclusion_skeletonLT {k : ℕ} (hkm : k + 1 ≤ m) :
    Function.Surjective (HomotopyGroup.map (N := Fin k) (x := skeletonBasePointOfMem ha0 m hm)
      (inclusionContinuousMap (skeletonLT (univ : Set Y) m : Set Y))) := by
  intro b
  induction b using Quotient.inductionOn with | h p => ?_
  have hak : a ∈ (skeletonLT (univ : Set Y) m : Set Y) := (skeletonBasePointOfMem ha0 m hm).2
  obtain ⟨p', H, hp'⟩ := exists_homotopyRel_into_skeletonLT_of_succ_le (cubeEmbedding k) (cubeEmbedding_injective k) p.1 m hkm
  have hB : Cube.boundary (Fin k) ⊆ {z | p.1 z ∈ (skeletonLT (univ : Set Y) m : Set Y)} := by
    intro z hz
    have : (p : C(I^(Fin k), Y)) z = a := p.2 z hz
    simp only [mem_setOf_eq]
    rw [show p.1 z = a from this]; exact hak
  have hp'b : ∀ z ∈ Cube.boundary (Fin k), p' z = a := fun z hz => by
    rw [← H.eq_snd 1 (hB hz), H.eq_fst 1 (hB hz)]; exact p.2 z hz
  refine ⟨⟦⟨⟨fun z => ⟨p' z, hp' z⟩, by fun_prop⟩, fun z hz => Subtype.ext (hp'b z hz)⟩⟧, ?_⟩
  rw [HomotopyGroup.map_mk]
  apply Quotient.sound
  exact ⟨(H.mono hB).symm⟩

include ha0 hm in
theorem HomotopyGroup.injective_map_inclusion_skeletonLT {k : ℕ} (hkm : k + 2 ≤ m) :
    Function.Injective (HomotopyGroup.map (N := Fin k) (x := skeletonBasePointOfMem ha0 m hm)
      (inclusionContinuousMap (skeletonLT (univ : Set Y) m : Set Y))) := by
  intro b b' h
  induction b using Quotient.inductionOn with | h p => ?_
  induction b' using Quotient.inductionOn with | h q => ?_
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at h
  obtain ⟨G⟩ := Quotient.exact h
  have hak : a ∈ (skeletonLT (univ : Set Y) m : Set Y) := (skeletonBasePointOfMem ha0 m hm).2
  obtain ⟨G', HG, hG'⟩ := exists_homotopyRel_into_skeletonLT_of_succ_le (cylinderEmbedding k) (cylinderEmbedding_injective k)
    (G : C(I × I^(Fin k), Y)) m (by omega)
  have h0 : ∀ z, G (0, z) = (p z : Y) := fun z => G.apply_zero z
  have h1 : ∀ z, G (1, z) = (q z : Y) := fun z => G.apply_one z
  let R : Set (I × I^(Fin k)) := {c | (G : C(I × I^(Fin k), Y)) c ∈ (skeletonLT (univ : Set Y) m : Set Y)}
  have hends : ∀ z, ((0 : I), z) ∈ R ∧ ((1 : I), z) ∈ R := fun z =>
    ⟨by simp only [R, mem_setOf_eq]; rw [show (G : C(I × I^(Fin k), Y)) (0, z) = G (0, z) from rfl, h0]; exact (p z).2,
     by simp only [R, mem_setOf_eq]; rw [show (G : C(I × I^(Fin k), Y)) (1, z) = G (1, z) from rfl, h1]; exact (q z).2⟩
  have hside : ∀ t, ∀ z ∈ Cube.boundary (Fin k), (t, z) ∈ R := fun t z hz => by
    simp only [R, mem_setOf_eq]
    rw [show (G : C(I × I^(Fin k), Y)) (t, z) = G (t, z) from rfl, G.eq_fst t hz]
    exact (p z).2
  apply Quotient.sound
  refine ⟨{ toFun := fun c => ⟨G' c, hG' c⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun z => Subtype.ext (by
              show G' (0, z) = (p z : Y)
              rw [← HG.eq_snd 1 (hends z).1, HG.eq_fst 1 (hends z).1]; exact h0 z)
            map_one_left := fun z => Subtype.ext (by
              show G' (1, z) = (q z : Y)
              rw [← HG.eq_snd 1 (hends z).2, HG.eq_fst 1 (hends z).2]; exact h1 z)
            prop' := fun t z hz => Subtype.ext (by
              show G' (t, z) = (p z : Y)
              rw [← HG.eq_snd 1 (hside t z hz), HG.eq_fst 1 (hside t z hz)]; exact G.eq_fst t hz) }⟩

theorem HomotopyGroup.bijective_map_inclusion_skeletonLT {k : ℕ} (hkm : k + 2 ≤ m) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (x := skeletonBasePointOfMem ha0 m hm)
      (inclusionContinuousMap (skeletonLT (univ : Set Y) m : Set Y))) :=
  ⟨HomotopyGroup.injective_map_inclusion_skeletonLT ha0 m hm hkm,
    HomotopyGroup.surjective_map_inclusion_skeletonLT ha0 m hm (by omega)⟩

end

section

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {n : ℕ}
  (i₀ : cell (univ : Set X) 0) (h0 : ∀ i : cell (univ : Set X) 0, i = i₀)
  (hmid : ∀ m, m ≠ 0 → m ≠ n → IsEmpty (cell (univ : Set X) m)) (hn : 1 ≤ n)

def basePoint : X := map 0 i₀ 0

include h0 hmid in
omit [RelCWComplex.Finite (univ : Set X)] in
lemma skeletonLT_eq_singleton_basePoint_of_le (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (skeletonLT (univ : Set X) m : Set X) = {basePoint i₀} := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  apply Subset.antisymm
  · intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨l, hl, c, hc⟩ := hx
    have hl' : l < m := by exact_mod_cast hl
    by_cases hl0 : l = 0
    · subst hl0
      rw [h0 c] at hc
      obtain ⟨y, -, rfl⟩ := hc
      rw [Subsingleton.elim y 0]; rfl
    · exact ((hmid l hl0 (by omega)).false c).elim
  · rintro x rfl
    simp only [mem_iUnion, exists_prop]
    exact ⟨0, by exact_mod_cast hm1, i₀, ⟨0, by simp, rfl⟩⟩

include hmid in
omit [RelCWComplex.Finite (univ : Set X)] in
lemma skeletonLT_succ_top_eq_univ : (skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) = univ := by
  apply eq_univ_of_forall; intro x
  have hx : x ∈ (⋃ (m : ℕ) (j : cell (univ : Set X) m), openCell m j) := by
    rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ _
  simp only [mem_iUnion] at hx
  obtain ⟨m, j, hj⟩ := hx
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  simp only [mem_iUnion, exists_prop]
  refine ⟨m, ?_, j, hj⟩
  by_contra h
  have : n + 1 ≤ m := by exact_mod_cast not_lt.mp h
  exact (hmid m (by omega) (by omega)).false j

include hmid in
lemma compl_openCell_eq_skeletonLT_union (α : cell (univ : Set X) n) :
    (openCell n α)ᶜ = (skeletonLT (univ : Set X) n : Set X) ∪ ⋃ (β : cell (univ : Set X) n) (_ : β ≠ α), closedCell n β := by
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ (skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) := by
      rw [skeletonLT_succ_top_eq_univ hmid]; exact mem_univ _
    rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx'
    rcases hx' with h | h
    · exact Or.inl h
    · obtain ⟨β, hβ⟩ := mem_iUnion.mp h
      by_cases hβα : β = α
      · subst hβα
        rw [← cellFrontier_union_openCell_eq_closedCell] at hβ
        rcases hβ with h | h
        · exact Or.inl (cellFrontier_subset_skeletonLT n β h)
        · exact absurd h hx
      · exact Or.inr (mem_iUnion₂.mpr ⟨β, hβα, hβ⟩)
  · rintro x (h | h) hx
    · exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) h hx
    · obtain ⟨β, hβα, hβ⟩ := mem_iUnion₂.mp h
      rw [← cellFrontier_union_openCell_eq_closedCell] at hβ
      rcases hβ with h' | h'
      · exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) (cellFrontier_subset_skeletonLT n β h') hx
      · exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simpa using hβα)) h' hx

include hmid in
lemma isOpen_openCell_top (α : cell (univ : Set X) n) : IsOpen (openCell n α) := by
  rw [← isClosed_compl_iff, compl_openCell_eq_skeletonLT_union hmid α]
  refine (skeletonLT (univ : Set X) n).closed.union ?_
  haveI : Finite {β : cell (univ : Set X) n // β ≠ α} := Subtype.finite
  have : (⋃ (β : cell (univ : Set X) n) (_ : β ≠ α), closedCell n β) =
      ⋃ β : {β : cell (univ : Set X) n // β ≠ α}, closedCell n β.1 := by
    ext x; simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [this]
  exact isClosed_iUnion_of_finite fun β => isClosed_closedCell

def cellCollapseFun (α : cell (univ : Set X) n) (x : X) : Sphere n := by
  classical
  exact if h : ∃ y ∈ ball (0 : Fin n → ℝ) 1, map n α y = x
    then sphereCharacteristicMap n ⟨h.choose, ball_subset_closedBall h.choose_spec.1⟩ else northPole n

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
lemma cellCollapseFun_of_notMem_openCell (α : cell (univ : Set X) n) {x : X} (hx : x ∉ openCell n α) :
    cellCollapseFun α x = northPole n := by
  have : ¬ ∃ y ∈ ball (0 : Fin n → ℝ) 1, map n α y = x := fun ⟨y, hy, hyx⟩ => hx ⟨y, hy, hyx⟩
  simp only [cellCollapseFun, dif_neg this]

lemma cellCollapseFun_map_eq_sphereCharacteristicMap (α : cell (univ : Set X) n) (y : SupNormUnitClosedBall n) : cellCollapseFun α (map n α y) = sphereCharacteristicMap n y := by
  rcases (mem_closedBall.mp y.2).lt_or_eq with hlt | heq
  · have hyb : (y : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := mem_ball.mpr hlt
    have h : ∃ y' ∈ ball (0 : Fin n → ℝ) 1, map n α y' = map n α y := ⟨y, hyb, rfl⟩
    simp only [cellCollapseFun, dif_pos h]
    have := (map n α).injOn (by rw [source_eq]; exact h.choose_spec.1) (by rw [source_eq]; exact hyb)
      h.choose_spec.2
    congr 1; exact Subtype.ext this
  · have hfr : map n α y ∉ openCell n α := fun h =>
      Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl)
        (cellFrontier_subset_skeletonLT n α ⟨y, by simpa using heq, rfl⟩) h
    rw [cellCollapseFun_of_notMem_openCell α hfr]
    exact ((sphereCharacteristicMap_eq_northPole_iff y).mpr ((mem_boundarySphere_iff y).mpr (by simpa using heq))).symm

include hmid in
lemma continuous_cellCollapseFun (α : cell (univ : Set X) n) : Continuous (cellCollapseFun α) := by
  have hcov : closedCell n α ∪ (openCell n α)ᶜ = univ := by
    rw [← cellFrontier_union_openCell_eq_closedCell, union_assoc, union_compl_self, union_univ]
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedCell (isOpen_openCell_top hmid α).isClosed_compl
  · rw [continuousOn_iff_continuous_restrict]
    apply (isQuotientMap_closedBallToClosedCell n α).continuous_iff.mpr
    have : (closedCell n α).domRestrict (cellCollapseFun α) ∘ closedBallToClosedCell n α = fun y => sphereCharacteristicMap n y := by
      funext y; exact cellCollapseFun_map_eq_sphereCharacteristicMap α y
    rw [this]; exact (sphereCharacteristicMap n).continuous
  · exact continuousOn_const.congr fun x hx => cellCollapseFun_of_notMem_openCell α hx

def cellCollapse (α : cell (univ : Set X) n) : C(X, Sphere n) := ⟨cellCollapseFun α, continuous_cellCollapseFun hmid α⟩

@[simp] lemma cellCollapse_apply (α : cell (univ : Set X) n) (x : X) : cellCollapse hmid α x = cellCollapseFun α x := rfl

include hn in
lemma cellCollapse_basePoint (α : cell (univ : Set X) n) : cellCollapse hmid α (basePoint i₀) = northPole n := by
  apply cellCollapseFun_of_notMem_openCell
  intro h
  have hb : basePoint i₀ ∈ (skeletonLT (univ : Set X) n : Set X) :=
    skeletonLT_mono (by exact_mod_cast hn) (closedCell_subset_skeletonLT 0 i₀ ⟨0, by simp, rfl⟩)
  exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) hb h

lemma cellCollapse_of_mem_openCell_ne {α β : cell (univ : Set X) n} (hβα : β ≠ α) {x : X} (hx : x ∈ openCell n β) :
    cellCollapse hmid α x = northPole n :=
  cellCollapseFun_of_notMem_openCell α fun h => Set.disjoint_left.mp (disjoint_openCell_of_ne (by simpa using hβα)) hx h

variable {r : ℕ} (e : cell (univ : Set X) n ≃ Fin r)

def cellCollapsePi : C(X, Fin r → Sphere n) := ⟨fun x j => cellCollapse hmid (e.symm j) x, continuous_pi fun j => (cellCollapse hmid (e.symm j)).continuous⟩

@[simp] lemma cellCollapsePi_apply (x : X) (j : Fin r) : cellCollapsePi hmid e x j = cellCollapse hmid (e.symm j) x := rfl

include hn in
lemma cellCollapsePi_basePoint : cellCollapsePi hmid e (basePoint i₀) = spherePowBasepoint n r := by
  funext j; exact cellCollapse_basePoint i₀ hmid hn (e.symm j)

lemma cellCollapsePi_map_of_mem_ball (α : cell (univ : Set X) n) (y : SupNormUnitClosedBall n) (hy : (y : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1) :
    cellCollapsePi hmid e (map n α y) = Function.update (spherePowBasepoint n r) (e α) (sphereCharacteristicMap n y) := by
  funext j
  rw [cellCollapsePi_apply]
  by_cases hj : j = e α
  · subst hj; rw [Function.update_self, Equiv.symm_apply_apply]; exact cellCollapseFun_map_eq_sphereCharacteristicMap α y
  · rw [Function.update_of_ne hj]
    exact cellCollapse_of_mem_openCell_ne hmid (fun h => hj (by rw [h, Equiv.apply_symm_apply])) ⟨y, hy, rfl⟩

include h0 hmid hn in
lemma eq_basePoint_or_mem_openCell (x : X) : x = basePoint i₀ ∨ ∃ α : cell (univ : Set X) n, x ∈ openCell n α := by
  have hx : x ∈ (skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) := by
    rw [skeletonLT_succ_top_eq_univ hmid]; exact mem_univ _
  rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
  rcases hx with h | h
  · left; have := skeletonLT_eq_singleton_basePoint_of_le i₀ h0 hmid n hn le_rfl; rw [this] at h; exact h
  · obtain ⟨α, hα⟩ := mem_iUnion.mp h
    rw [← cellFrontier_union_openCell_eq_closedCell] at hα
    rcases hα with h | h
    · left
      have h' := cellFrontier_subset_skeletonLT n α h
      have := skeletonLT_eq_singleton_basePoint_of_le i₀ h0 hmid n hn le_rfl; rw [this] at h'; exact h'
    · exact Or.inr ⟨α, h⟩

include h0 hn in
lemma cellCollapsePi_injective : Function.Injective (cellCollapsePi hmid e) := by
  intro x x' h
  rcases eq_basePoint_or_mem_openCell i₀ h0 hmid hn x with rfl | ⟨α, y, hy, rfl⟩ <;>
    rcases eq_basePoint_or_mem_openCell i₀ h0 hmid hn x' with rfl | ⟨α', y', hy', rfl⟩
  · rfl
  · exfalso
    have := congr_fun h (e α')
    rw [cellCollapsePi_basePoint i₀ hmid hn, cellCollapsePi_map_of_mem_ball hmid e α' ⟨y', ball_subset_closedBall hy'⟩ hy', Function.update_self] at this
    exact (mem_ball_zero_iff.mp hy').ne ((mem_boundarySphere_iff _).mp ((sphereCharacteristicMap_eq_northPole_iff _).mp this.symm))
  · exfalso
    have := congr_fun h (e α)
    rw [cellCollapsePi_basePoint i₀ hmid hn, cellCollapsePi_map_of_mem_ball hmid e α ⟨y, ball_subset_closedBall hy⟩ hy, Function.update_self] at this
    exact (mem_ball_zero_iff.mp hy).ne ((mem_boundarySphere_iff _).mp ((sphereCharacteristicMap_eq_northPole_iff _).mp this))
  · by_cases hαα : α = α'
    · subst hαα
      have := congr_fun h (e α)
      rw [cellCollapsePi_map_of_mem_ball hmid e α ⟨y, ball_subset_closedBall hy⟩ hy, cellCollapsePi_map_of_mem_ball hmid e α ⟨y', ball_subset_closedBall hy'⟩ hy',
        Function.update_self, Function.update_self] at this
      have hinj := sphereCharacteristicMap_injOn_compl_boundarySphere (by rw [compl_boundarySphere_eq]; exact hy) (by rw [compl_boundarySphere_eq]; exact hy') this
      rw [Subtype.ext_iff] at hinj
      simp only at hinj
      rw [hinj]
    · exfalso
      have := congr_fun h (e α)
      rw [cellCollapsePi_map_of_mem_ball hmid e α ⟨y, ball_subset_closedBall hy⟩ hy, cellCollapsePi_map_of_mem_ball hmid e α' ⟨y', ball_subset_closedBall hy'⟩ hy',
        Function.update_self, Function.update_of_ne (fun h => hαα (e.injective h.symm).symm)] at this
      exact (mem_ball_zero_iff.mp hy).ne ((mem_boundarySphere_iff _).mp ((sphereCharacteristicMap_eq_northPole_iff _).mp this))

include h0 hn in
lemma range_cellCollapsePi : range (cellCollapsePi hmid e) = sphereWedge n r := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rcases eq_basePoint_or_mem_openCell i₀ h0 hmid hn x with rfl | ⟨α, y, hy, rfl⟩
    · rw [cellCollapsePi_basePoint i₀ hmid hn]; exact spherePowBasepoint_mem_sphereWedge n r
    · rw [cellCollapsePi_map_of_mem_ball hmid e α ⟨y, ball_subset_closedBall hy⟩ hy]; exact update_spherePowBasepoint_mem_sphereWedge n r _ _
  · intro g hg
    rcases exists_eq_update_of_mem_sphereWedge n r hg with rfl | ⟨j, s, hs, rfl⟩
    · exact ⟨basePoint i₀, cellCollapsePi_basePoint i₀ hmid hn e⟩
    · obtain ⟨y, hy, hys⟩ := exists_sphereCharacteristicMap_eq s hs
      refine ⟨map n (e.symm j) y, ?_⟩
      have hy' : (y : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := by
        have := hy; rw [← mem_compl_iff, compl_boundarySphere_eq] at this; exact this
      rw [cellCollapsePi_map_of_mem_ball hmid e (e.symm j) y hy', Equiv.apply_symm_apply, hys]

abbrev SphereWedge (n r : ℕ) : Set (Fin r → Sphere n) := (skeletonLT (univ : Set (Fin r → Sphere n)) (n + 2 : ℕ) : Set _)

include h0 hn in
lemma range_cellCollapsePi_eq_sphereWedge_skeleton (hn2 : 2 ≤ n) : range (cellCollapsePi hmid e) = SphereWedge n r := by
  rw [range_cellCollapsePi i₀ h0 hmid hn, SphereWedge, skeletonLT_succ_succ_spherePow n hn2, skeletonLT_succ_spherePow_eq_sphereWedge n hn]

include h0 hn in
lemma cellCollapsePi_mem_sphereWedge (hn2 : 2 ≤ n) (x : X) : cellCollapsePi hmid e x ∈ SphereWedge n r := by
  rw [← range_cellCollapsePi_eq_sphereWedge_skeleton i₀ h0 hmid hn e hn2]; exact ⟨x, rfl⟩

def equivSphereWedge (hn2 : 2 ≤ n) : X ≃ SphereWedge n r :=
  Equiv.ofBijective (fun x => (⟨cellCollapsePi hmid e x, cellCollapsePi_mem_sphereWedge i₀ h0 hmid hn e hn2 x⟩ : SphereWedge n r))
    ⟨fun x x' h => cellCollapsePi_injective i₀ h0 hmid hn e (congrArg Subtype.val h),
     fun w => by
      have hw : (w : Fin r → Sphere n) ∈ range (cellCollapsePi hmid e) := by
        rw [range_cellCollapsePi_eq_sphereWedge_skeleton i₀ h0 hmid hn e hn2]; exact w.2
      obtain ⟨x, hx⟩ := hw
      exact ⟨x, Subtype.ext hx⟩⟩

def homeomorphSphereWedge (hn2 : 2 ≤ n) : X ≃ₜ SphereWedge n r := by
  haveI : CompactSpace X := compactSpace_of_finite
  exact Continuous.homeoOfEquivCompactToT2 (f := equivSphereWedge i₀ h0 hmid hn e hn2)
    ((cellCollapsePi hmid e).continuous.subtype_mk _)

@[simp] lemma homeomorphSphereWedge_apply_coe (hn2 : 2 ≤ n) (x : X) : ((homeomorphSphereWedge i₀ h0 hmid hn e hn2 x : SphereWedge n r) : Fin r → Sphere n) = cellCollapsePi hmid e x := rfl

include h0 hn in
theorem bijective_pi_map_cellCollapse (hn2 : 2 ≤ n) :
    Function.Bijective (fun a : HomotopyGroup (Fin n) X (basePoint i₀) =>
      fun α : cell (univ : Set X) n => HomotopyGroup.map (cellCollapse hmid α) a) := by
  classical
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (cell (univ : Set X) n)
  let Qh := homeomorphSphereWedge i₀ h0 hmid hn e hn2
  let QhC : C(X, SphereWedge n r) := Qh
  have hQ : Function.Bijective (HomotopyGroup.map (N := Fin n) (x := basePoint i₀) QhC) :=
    HomotopyGroup.bijective_map_of_homotopyEquiv Qh.toHomotopyEquiv (basePoint i₀)
  have hbase : QhC (basePoint i₀) = skeletonBasePointOfMem (Y := Fin r → Sphere n) (a := spherePowBasepoint n r)
      (by rw [skeletonLT_one_spherePow_eq_singleton n hn]; rfl) (n + 2) (by omega) :=
    Subtype.ext (cellCollapsePi_basePoint i₀ hmid hn e)
  have hI : Function.Bijective (HomotopyGroup.map (N := Fin n) (x := QhC (basePoint i₀))
      (inclusionContinuousMap (SphereWedge n r))) := by
    rw [hbase]
    exact HomotopyGroup.bijective_map_inclusion_skeletonLT _ (n + 2) (by omega) le_rfl
  have hP := HomotopyGroup.bijective_pi_map_proj (N := Fin n) ((inclusionContinuousMap (SphereWedge n r)) (QhC (basePoint i₀)))
  have hchain := hP.comp (hI.comp hQ)
  have heq : (fun a : HomotopyGroup (Fin n) X (basePoint i₀) =>
      fun j : Fin r => HomotopyGroup.map (cellCollapse hmid (e.symm j)) a) =
      (fun b => fun j => HomotopyGroup.map (projContinuousMap j) b) ∘
        (HomotopyGroup.map (inclusionContinuousMap (SphereWedge n r)) ∘ HomotopyGroup.map (N := Fin n) (x := basePoint i₀) QhC) := by
    funext a j
    show HomotopyGroup.map (cellCollapse hmid (e.symm j)) a =
      HomotopyGroup.map (projContinuousMap j) (HomotopyGroup.map (inclusionContinuousMap (SphereWedge n r)) (HomotopyGroup.map QhC a))
    rw [← HomotopyGroup.map_comp, ← HomotopyGroup.map_comp]
    rfl
  have F2 : Function.Bijective (fun a : HomotopyGroup (Fin n) X (basePoint i₀) =>
      fun j : Fin r => HomotopyGroup.map (cellCollapse hmid (e.symm j)) a) := by
    rw [heq]; exact hchain
  constructor
  · intro a b h
    apply F2.1
    funext j
    exact congr_fun h (e.symm j)
  · intro c
    obtain ⟨a, ha⟩ := F2.2 fun j => c (e.symm j)
    refine ⟨a, funext fun α => ?_⟩
    have := congr_fun ha (e α)
    simp only at this
    rw [Equiv.symm_apply_apply] at this
    exact this

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
