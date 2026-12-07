import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SphereCWComplex
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ProductCWComplex

open Set Metric Topology Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere

section

variable (S : Type) [TopologicalSpace S]

def finConsHomeomorph (r : ℕ) : S × (Fin r → S) ≃ₜ (Fin (r + 1) → S) where
  toFun p := Fin.cons p.1 p.2
  invFun g := (g 0, Fin.tail g)
  left_inv p := by simp
  right_inv g := by simp
  continuous_toFun := Continuous.finCons (A := fun _ => S) continuous_fst continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply _)

@[simp] lemma finConsHomeomorph_apply (r : ℕ) (p : S × (Fin r → S)) : finConsHomeomorph S r p = Fin.cons p.1 p.2 := rfl
@[simp] lemma finConsHomeomorph_symm_apply (r : ℕ) (g : Fin (r + 1) → S) : (finConsHomeomorph S r).symm g = (g 0, Fin.tail g) := rfl

def unitHomeomorphFinZero : Unit ≃ₜ (Fin 0 → S) where
  toFun _ := finZeroElim
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => i.elim0
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

variable [T2Space S] [CWComplex (univ : Set S)] [RelCWComplex.Finite (univ : Set S)]

noncomputable def finiteCWComplexPiFin : (r : ℕ) → {C : CWComplex (univ : Set (Fin r → S)) // @RelCWComplex.Finite _ _ (univ : Set (Fin r → S)) ∅ (@CWComplex.instRelCWComplex _ _ _ C)}
  | 0 => ⟨cwComplexOfHomeomorph (unitHomeomorphFinZero S), finite_cwComplexOfHomeomorph (unitHomeomorphFinZero S)⟩
  | r + 1 =>
    letI : CWComplex (univ : Set (Fin r → S)) := (finiteCWComplexPiFin r).1
    haveI : RelCWComplex.Finite (univ : Set (Fin r → S)) := (finiteCWComplexPiFin r).2
    ⟨cwComplexOfHomeomorph (finConsHomeomorph S r), finite_cwComplexOfHomeomorph (finConsHomeomorph S r)⟩

@[reducible] def cwComplexPiFin (r : ℕ) : CWComplex (univ : Set (Fin r → S)) := (finiteCWComplexPiFin S r).1

lemma finite_cwComplexPiFin (r : ℕ) : letI := cwComplexPiFin S r; RelCWComplex.Finite (univ : Set (Fin r → S)) :=
  (finiteCWComplexPiFin S r).2

section

attribute [local instance] cwComplexPiFin finite_cwComplexPiFin

lemma cwComplexPiFin_succ (r : ℕ) : cwComplexPiFin S (r + 1) = cwComplexOfHomeomorph (finConsHomeomorph S r) := rfl

lemma cwComplexPiFin_zero : cwComplexPiFin S 0 = cwComplexOfHomeomorph (unitHomeomorphFinZero S) := rfl

lemma skeletonLT_piFin_succ (r : ℕ) (m : ℕ∞) :
    (skeletonLT (univ : Set (Fin (r + 1) → S)) m : Set _) =
      finConsHomeomorph S r '' (skeletonLT (univ : Set (S × (Fin r → S))) m : Set _) := by
  exact skeletonLT_cwComplexOfHomeomorph (finConsHomeomorph S r) m

lemma mem_skeletonLT_piFin_succ_iff (r : ℕ) (m : ℕ∞) (g : Fin (r + 1) → S) :
    g ∈ (skeletonLT (univ : Set (Fin (r + 1) → S)) m : Set _) ↔
      (g 0, Fin.tail g) ∈ (skeletonLT (univ : Set (S × (Fin r → S))) m : Set _) := by
  rw [skeletonLT_piFin_succ]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro h; exact ⟨_, h, by simp⟩

lemma skeletonLT_piFin_zero (m : ℕ∞) (hm : 1 ≤ m) :
    (skeletonLT (univ : Set (Fin 0 → S)) m : Set (Fin 0 → S)) = univ := by
  refine (skeletonLT_cwComplexOfHomeomorph (unitHomeomorphFinZero S) m).trans ?_
  have : (skeletonLT (univ : Set Unit) m : Set Unit) = univ := by
    apply eq_univ_of_forall; intro u
    have h1 : u ∈ (skeletonLT (univ : Set Unit) 1 : Set Unit) := by
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; simp only [mem_iUnion, exists_prop]
      exact ⟨0, by norm_num, (), ⟨0, Metric.mem_ball_self one_pos, Subsingleton.elim _ _⟩⟩
    exact skeletonLT_mono hm h1
  rw [this, image_univ, (unitHomeomorphFinZero S).range_coe]

lemma cell_piFin_succ (r m : ℕ) :
    cell (univ : Set (Fin (r + 1) → S)) m = ProductCell (univ : Set S) (univ : Set (Fin r → S)) m := rfl

lemma cell_piFin_zero (m : ℕ) : cell (univ : Set (Fin 0 → S)) m = PointCWComplex.cell m := rfl

end

end

section

variable (n : ℕ)

abbrev Sphere (n : ℕ) : Type := unitSphere n

instance instCWComplexUnivPiFinSphere (r : ℕ) : CWComplex (univ : Set (Fin r → Sphere n)) := cwComplexPiFin (Sphere n) r

instance instRelCWComplexFiniteUnivPiFinSphere (r : ℕ) : RelCWComplex.Finite (univ : Set (Fin r → Sphere n)) := finite_cwComplexPiFin (Sphere n) r

lemma skeletonLT_succ_sphere_eq_univ : (skeletonLT (univ : Set (Sphere n)) (n + 1 : ℕ) : Set (Sphere n)) = univ := by
  apply eq_univ_of_forall
  intro p
  have hp : p ∈ (⋃ (m : ℕ) (j : cell (univ : Set (Sphere n)) m), openCell m j) := by
    rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ _
  simp only [mem_iUnion] at hp
  obtain ⟨m, j, hj⟩ := hp
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  simp only [mem_iUnion, exists_prop]
  refine ⟨m, ?_, j, hj⟩
  rcases eq_zero_or_eq_of_cell_unitSphere n j with h | h <;> subst h <;> exact_mod_cast (by omega)

def spherePowBasepoint (r : ℕ) : Fin r → Sphere n := fun _ => northPole n

lemma dvd_of_cell_spherePow (r : ℕ) : ∀ {m : ℕ} (_ : cell (univ : Set (Fin r → Sphere n)) m), n ∣ m := by
  induction r with
  | zero =>
    intro m c
    rcases m with _ | m
    · exact dvd_zero n
    · exact (c : PointCWComplex.cell (m + 1)).elim
  | succ r ih =>
    intro m c
    obtain ⟨⟨⟨m₁, c₁⟩, ⟨m₂, c₂⟩⟩, hm⟩ := (c : ProductCell (univ : Set (Sphere n)) (univ : Set (Fin r → Sphere n)) m)
    simp only at hm
    rw [← hm]
    refine dvd_add ?_ (ih c₂)
    rcases eq_zero_or_eq_of_cell_unitSphere n c₁ with h | h
    · rw [h]; exact dvd_zero n
    · rw [h]

lemma skeletonLT_one_spherePow_eq_singleton (hn : 1 ≤ n) (r : ℕ) :
    (skeletonLT (univ : Set (Fin r → Sphere n)) 1 : Set _) = {spherePowBasepoint n r} := by
  induction r with
  | zero =>
    rw [skeletonLT_piFin_zero _ 1 le_rfl]
    ext g; simp only [mem_univ, mem_singleton_iff, true_iff]; funext i; exact i.elim0
  | succ r ih =>
    ext g
    rw [mem_skeletonLT_piFin_succ_iff, mem_singleton_iff]
    constructor
    · intro h
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at h
      simp only [mem_iUnion, exists_prop] at h
      obtain ⟨m, hm, c, hc⟩ := h
      have hm0 : m = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hm)
      subst hm0
      rw [openCell_univ_prod] at hc
      obtain ⟨⟨⟨m₁, c₁⟩, ⟨m₂, c₂⟩⟩, hmm⟩ := c
      simp only at hmm hc
      obtain ⟨h1, h2⟩ := hc
      have hm₁ : m₁ = 0 := by omega
      have hm₂ : m₂ = 0 := by omega
      subst hm₁; subst hm₂
      have hg0 : g 0 = northPole n := by
        have : g 0 ∈ (skeletonLT (univ : Set (Sphere n)) 1 : Set _) := by
          rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; simp only [mem_iUnion, exists_prop]
          exact ⟨0, by norm_num, c₁, h1⟩
        rwa [skeletonLT_one_unitSphere hn, mem_singleton_iff] at this
      have hgt : Fin.tail g = spherePowBasepoint n r := by
        have : Fin.tail g ∈ (skeletonLT (univ : Set (Fin r → Sphere n)) 1 : Set _) := by
          rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; simp only [mem_iUnion, exists_prop]
          exact ⟨0, by norm_num, c₂, h2⟩
        rwa [ih, mem_singleton_iff] at this
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hg0
      · exact congr_fun hgt j
    · rintro rfl
      have h1 : (spherePowBasepoint n (r + 1)) 0 ∈ (skeletonLT (univ : Set (Sphere n)) 1 : Set _) :=
        northPole_mem_skeletonLT_one n
      have h2 : Fin.tail (spherePowBasepoint n (r + 1)) ∈ (skeletonLT (univ : Set (Fin r → Sphere n)) 1 : Set _) := by
        rw [ih]; rfl
      have := mk_mem_skeletonLT_add_sub_one (X := Sphere n) (Y := Fin r → Sphere n) h1 h2
      exact this

noncomputable def sphereWedge : (r : ℕ) → Set (Fin r → Sphere n)
  | 0 => univ
  | r + 1 => {g | (g 0 = northPole n ∧ Fin.tail g ∈ sphereWedge r) ∨ Fin.tail g = spherePowBasepoint n r}

lemma spherePowBasepoint_mem_sphereWedge (r : ℕ) : spherePowBasepoint n r ∈ sphereWedge n r := by
  rcases r with _ | r
  · exact mem_univ _
  · exact Or.inr rfl

lemma skeletonLT_succ_spherePow_eq_sphereWedge (hn : 1 ≤ n) (r : ℕ) :
    (skeletonLT (univ : Set (Fin r → Sphere n)) (n + 1 : ℕ) : Set _) = sphereWedge n r := by
  induction r with
  | zero => rw [skeletonLT_piFin_zero _ _ (by exact_mod_cast Nat.le_add_left 1 n)]; rfl
  | succ r ih =>
    ext g
    rw [mem_skeletonLT_piFin_succ_iff]
    constructor
    · intro h
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at h
      simp only [mem_iUnion, exists_prop] at h
      obtain ⟨m, hm, c, hc⟩ := h
      rw [openCell_univ_prod] at hc
      obtain ⟨⟨⟨m₁, c₁⟩, ⟨m₂, c₂⟩⟩, hmm⟩ := c
      simp only at hmm hc
      obtain ⟨h1, h2⟩ := hc
      have hm' : m < n + 1 := by exact_mod_cast hm
      rcases eq_zero_or_eq_of_cell_unitSphere n c₁ with hm₁ | hm₁
      · subst hm₁
        left
        refine ⟨?_, ?_⟩
        · have : g 0 ∈ (skeletonLT (univ : Set (Sphere n)) 1 : Set _) := by
            rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; simp only [mem_iUnion, exists_prop]
            exact ⟨0, by norm_num, c₁, h1⟩
          rwa [skeletonLT_one_unitSphere hn, mem_singleton_iff] at this
        · rw [← ih, ← CWComplex.iUnion_openCell_eq_skeletonLT]
          simp only [mem_iUnion, exists_prop]
          exact ⟨m₂, by exact_mod_cast (by omega : m₂ < n + 1), c₂, h2⟩
      · subst hm₁
        right
        have hm₂ : m₂ = 0 := by omega
        subst hm₂
        have : Fin.tail g ∈ (skeletonLT (univ : Set (Fin r → Sphere m₁)) 1 : Set _) := by
          rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; simp only [mem_iUnion, exists_prop]
          exact ⟨0, by norm_num, c₂, h2⟩
        rwa [skeletonLT_one_spherePow_eq_singleton m₁ hn, mem_singleton_iff] at this
    · rintro (⟨h0, ht⟩ | ht)
      · have h1 : g 0 ∈ (skeletonLT (univ : Set (Sphere n)) 1 : Set _) := by
          rw [h0]; exact northPole_mem_skeletonLT_one n
        have h2 : Fin.tail g ∈ (skeletonLT (univ : Set (Fin r → Sphere n)) (n + 1 : ℕ) : Set _) := by
          rw [ih]; exact ht
        have := mk_mem_skeletonLT_add_sub_one (X := Sphere n) (Y := Fin r → Sphere n) h1 h2
        simpa using this
      · have h1 : g 0 ∈ (skeletonLT (univ : Set (Sphere n)) (n + 1 : ℕ) : Set _) := by
          rw [skeletonLT_succ_sphere_eq_univ]; exact mem_univ _
        have h2 : Fin.tail g ∈ (skeletonLT (univ : Set (Fin r → Sphere n)) 1 : Set _) := by
          rw [skeletonLT_one_spherePow_eq_singleton n hn, ht]; rfl
        have := mk_mem_skeletonLT_add_sub_one (X := Sphere n) (Y := Fin r → Sphere n) h1 h2
        simpa using this

lemma skeletonLT_succ_succ_spherePow (hn : 2 ≤ n) (r : ℕ) :
    (skeletonLT (univ : Set (Fin r → Sphere n)) (n + 2 : ℕ) : Set (Fin r → Sphere n)) =
      (skeletonLT (univ : Set (Fin r → Sphere n)) (n + 1 : ℕ) : Set (Fin r → Sphere n)) := by
  apply Subset.antisymm _ (skeletonLT_mono (by exact_mod_cast Nat.le_succ (n + 1)))
  intro g hg
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hg ⊢
  simp only [mem_iUnion, exists_prop] at hg ⊢
  obtain ⟨m, hm, c, hc⟩ := hg
  refine ⟨m, ?_, c, hc⟩
  have hm' : m < n + 2 := by exact_mod_cast hm
  obtain ⟨k, rfl⟩ := dvd_of_cell_spherePow n r c
  have : n * k < n + 1 := by
    rcases k with _ | _ | k
    · simp
    · omega
    · nlinarith
  exact_mod_cast this

lemma update_spherePowBasepoint_mem_sphereWedge (r : ℕ) (j : Fin r) (s : Sphere n) : Function.update (spherePowBasepoint n r) j s ∈ sphereWedge n r := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · right
      funext i
      simp [Fin.tail, spherePowBasepoint, Function.update, Fin.succ_ne_zero]
    · left
      constructor
      · simp [Function.update, spherePowBasepoint, (Fin.succ_ne_zero j').symm]
      · have : Fin.tail (Function.update (spherePowBasepoint n (r + 1)) j'.succ s) = Function.update (spherePowBasepoint n r) j' s := by
          funext i
          simp only [Fin.tail, Function.update_apply, spherePowBasepoint, Fin.succ_inj]
        rw [this]; exact ih j'

lemma exists_eq_update_of_mem_sphereWedge (r : ℕ) {g : Fin r → Sphere n} (hg : g ∈ sphereWedge n r) :
    g = spherePowBasepoint n r ∨ ∃ (j : Fin r) (s : Sphere n), s ≠ northPole n ∧ g = Function.update (spherePowBasepoint n r) j s := by
  induction r with
  | zero => left; funext i; exact i.elim0
  | succ r ih =>
    rcases hg with ⟨h0, ht⟩ | ht
    · rcases ih ht with h | ⟨j, s, hs, hj⟩
      · left; funext i; refine Fin.cases h0 (fun i' => ?_) i; exact congr_fun h i'
      · right
        refine ⟨j.succ, s, hs, funext fun i => Fin.cases ?_ (fun i' => ?_) i⟩
        · rw [h0]; simp [Function.update, spherePowBasepoint, (Fin.succ_ne_zero j).symm]
        · have := congr_fun hj i'
          simp only [Fin.tail] at this
          rw [show Function.update (spherePowBasepoint n (r + 1)) j.succ s i'.succ = Function.update (spherePowBasepoint n r) j s i' by
            simp only [Function.update_apply, spherePowBasepoint, Fin.succ_inj]]
          exact this
    · by_cases h0 : g 0 = northPole n
      · left; funext i; refine Fin.cases h0 (fun i' => ?_) i; exact congr_fun ht i'
      · right
        refine ⟨0, g 0, h0, funext fun i => Fin.cases (by simp) (fun i' => ?_) i⟩
        rw [Function.update_of_ne (Fin.succ_ne_zero i')]
        exact congr_fun ht i'

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
