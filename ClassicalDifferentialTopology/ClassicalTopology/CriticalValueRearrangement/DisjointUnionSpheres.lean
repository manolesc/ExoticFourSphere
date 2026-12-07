import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ImmersionOfInjectiveDerivative
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Instances.Sphere

open scoped Manifold Topology ContDiff
open Set Function Metric

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

structure CompactManifold (m : ℕ) : Type 1 where
  carrier : Type
  [instTopologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin m)) carrier]
  [isManifold : IsManifold (𝓡 m) ∞ carrier]

attribute [instance] CompactManifold.instTopologicalSpace CompactManifold.t2Space CompactManifold.compactSpace CompactManifold.instChartedSpace CompactManifold.isManifold

abbrev UnitSphere (m : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

noncomputable def disjointUnionSpheres (m : ℕ) : ℕ → CompactManifold m
  | 0 => CompactManifold.mk (UnitSphere m)
  | k + 1 => CompactManifold.mk (UnitSphere m ⊕ (disjointUnionSpheres m k).carrier)

noncomputable def disjointUnionSpheresElim {m : ℕ} {V : Type u} : (k : ℕ) → (Fin (k + 1) → UnitSphere m → V) → (disjointUnionSpheres m k).carrier → V
  | 0, φ => φ 0
  | k + 1, φ => Sum.elim (φ 0) (disjointUnionSpheresElim k fun i => φ i.succ)

variable {m n : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]

omit [TopologicalSpace V] in
@[simp] lemma disjointUnionSpheresElim_succ_inl (k : ℕ) (φ : Fin (k + 2) → UnitSphere m → V) (a : UnitSphere m) :
    disjointUnionSpheresElim (k + 1) φ (Sum.inl a) = φ 0 a := rfl

omit [TopologicalSpace V] in
@[simp] lemma disjointUnionSpheresElim_succ_inr (k : ℕ) (φ : Fin (k + 2) → UnitSphere m → V) (b : (disjointUnionSpheres m k).carrier) :
    disjointUnionSpheresElim (k + 1) φ (Sum.inr b) = disjointUnionSpheresElim k (fun i => φ i.succ) b := rfl

omit [TopologicalSpace V] in
theorem range_disjointUnionSpheresElim : ∀ (k : ℕ) (φ : Fin (k + 1) → UnitSphere m → V), range (disjointUnionSpheresElim k φ) = ⋃ i, range (φ i)
  | 0, φ => by
    ext x
    simp only [disjointUnionSpheresElim, mem_iUnion]
    refine ⟨fun h => ⟨0, h⟩, fun ⟨i, h⟩ => ?_⟩
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by omega
    exact h
  | k + 1, φ => by
    ext x
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with a | b
      · exact ⟨0, a, rfl⟩
      · have hb : disjointUnionSpheresElim k (fun i => φ i.succ) b ∈ ⋃ i, range (φ (Fin.succ i)) := by
          rw [← range_disjointUnionSpheresElim k]; exact mem_range_self b
        obtain ⟨i, z, hz⟩ := by simpa only [mem_iUnion, mem_range] using hb
        exact ⟨i.succ, z, hz⟩
    · rintro ⟨i, y, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact ⟨Sum.inl y, rfl⟩
      · have : φ j.succ y ∈ range (disjointUnionSpheresElim k fun i => φ i.succ) := by
          rw [range_disjointUnionSpheresElim k]; exact mem_iUnion.2 ⟨j, y, rfl⟩
        obtain ⟨b, hb⟩ := this
        exact ⟨Sum.inr b, hb⟩

omit [TopologicalSpace V] in
theorem injective_disjointUnionSpheresElim : ∀ (k : ℕ) (φ : Fin (k + 1) → UnitSphere m → V), (∀ i, Injective (φ i)) →
    (Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) → Injective (disjointUnionSpheresElim k φ)
  | 0, _, hφ, _ => hφ 0
  | k + 1, φ, hφ, hd => by
    refine Function.Injective.sumElim (hφ 0) (injective_disjointUnionSpheresElim k _ (fun i => hφ i.succ)
      (fun i j hij => hd (by simpa using hij))) fun a b hab => ?_
    have hb : disjointUnionSpheresElim k (fun i => φ i.succ) b ∈ ⋃ i : Fin (k + 1), range (φ i.succ) := by
      rw [← range_disjointUnionSpheresElim]; exact mem_range_self b
    obtain ⟨i, y, hy⟩ := mem_iUnion.1 hb
    exact Set.disjoint_left.1 (hd (Fin.succ_ne_zero i).symm) (mem_range_self a) ⟨y, hy.trans hab.symm⟩

theorem contMDiff_disjointUnionSpheresElim : ∀ (k : ℕ) (φ : Fin (k + 1) → UnitSphere m → V), (∀ i, ContMDiff (𝓡 m) (𝓡 n) ∞ (φ i)) →
    ContMDiff (𝓡 m) (𝓡 n) ∞ (disjointUnionSpheresElim k φ)
  | 0, _, hφ => hφ 0
  | k + 1, _, hφ => ContMDiff.sumElim (hφ 0) (contMDiff_disjointUnionSpheresElim k _ fun i => hφ i.succ)

lemma mfderiv_sumElim_inl {P P' : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]
    [TopologicalSpace P'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P']
    {f : P → V} {g : P' → V} (x : P)
    (h : MDifferentiableAt (𝓡 m) (𝓡 n) (Sum.elim f g) (Sum.inl x)) :
    mfderiv (𝓡 m) (𝓡 n) (Sum.elim f g) (Sum.inl x) = mfderiv (𝓡 m) (𝓡 n) f x := by
  have e : f = Sum.elim f g ∘ Sum.inl := rfl
  conv_rhs => rw [e]
  rw [mfderiv_comp x h (ContMDiff.inl.mdifferentiableAt (n := ∞) (by simp)), mfderiv_sumInl (p := Sum.inl x)]
  rfl

lemma mfderiv_sumElim_inr {P P' : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]
    [TopologicalSpace P'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P']
    {f : P → V} {g : P' → V} (x : P')
    (h : MDifferentiableAt (𝓡 m) (𝓡 n) (Sum.elim f g) (Sum.inr x)) :
    mfderiv (𝓡 m) (𝓡 n) (Sum.elim f g) (Sum.inr x) = mfderiv (𝓡 m) (𝓡 n) g x := by
  have e : g = Sum.elim f g ∘ Sum.inr := rfl
  conv_rhs => rw [e]
  rw [mfderiv_comp x h (ContMDiff.inr.mdifferentiableAt (n := ∞) (by simp)), mfderiv_sumInr]
  rfl

theorem injective_mfderiv_disjointUnionSpheresElim : ∀ (k : ℕ) (φ : Fin (k + 1) → UnitSphere m → V), (∀ i, ContMDiff (𝓡 m) (𝓡 n) ∞ (φ i)) →
    (∀ i x, Injective (mfderiv (𝓡 m) (𝓡 n) (φ i) x)) → ∀ y, Injective (mfderiv (𝓡 m) (𝓡 n) (disjointUnionSpheresElim k φ) y)
  | 0, _, _, hφ, y => hφ 0 y
  | k + 1, φ, hc, hφ, y => by
    have hdiff : ∀ z, MDifferentiableAt (𝓡 m) (𝓡 n) (disjointUnionSpheresElim (k + 1) φ) z := fun z =>
      (contMDiff_disjointUnionSpheresElim (k + 1) φ hc z).mdifferentiableAt (by simp)
    rcases y with x | x
    · have goal : Injective (mfderiv (𝓡 m) (𝓡 n) (Sum.elim (φ 0) (disjointUnionSpheresElim k fun i => φ i.succ)) (Sum.inl x)) := by
        rw [mfderiv_sumElim_inl x (hdiff (Sum.inl x))]
        exact hφ 0 x
      exact goal
    · have goal : Injective (mfderiv (𝓡 m) (𝓡 n) (Sum.elim (φ 0) (disjointUnionSpheresElim k fun i => φ i.succ)) (Sum.inr x)) := by
        rw [mfderiv_sumElim_inr x (hdiff (Sum.inr x))]
        exact injective_mfderiv_disjointUnionSpheresElim k _ (fun i => hc i.succ) (fun i => hφ i.succ) x
      exact goal

variable [IsManifold (𝓡 n) ∞ V] [T2Space V] [CompactSpace V]

theorem exists_diffeotopy_disjoint_family {l : ℕ} (hT : TransversePositionByIsotopy.{0, 0, u} m l n) (hdim : m + l < n)
    {k : ℕ} (φ : Fin (k + 1) → UnitSphere m → V) (hφ : ∀ i, ContMDiff (𝓡 m) (𝓡 n) ∞ (φ i))
    (hφd : ∀ i x, Injective (mfderiv (𝓡 m) (𝓡 n) (φ i) x)) (hφi : ∀ i, Injective (φ i))
    (hdis : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (ψ : UnitSphere l → V) (hψ : ContMDiff (𝓡 l) (𝓡 n) ∞ ψ) (hψe : Manifold.IsSmoothEmbedding (𝓡 l) (𝓡 n) ∞ ψ) :
    ∃ H : SmoothIdentityIsotopy n V, ∀ i, Disjoint (range (H.1 1 ∘ φ i)) (range ψ) := by
  have hΦ := contMDiff_disjointUnionSpheresElim k φ hφ
  have hΦe : Manifold.IsSmoothEmbedding (𝓡 m) (𝓡 n) ∞ (disjointUnionSpheresElim k φ) :=
    isSmoothEmbedding_of_injective_mfderiv_of_compactSpace (by simp) hΦ (injective_mfderiv_disjointUnionSpheresElim k φ hφ hφd)
      (injective_disjointUnionSpheresElim k φ hφi hdis)
  obtain ⟨H, hH⟩ := exists_diffeotopy_disjoint_range hT hdim (disjointUnionSpheres m k).carrier (UnitSphere l) V (disjointUnionSpheresElim k φ) ψ hΦ hΦe hψ hψe
  refine ⟨H, fun i => Set.disjoint_of_subset_left ?_ hH⟩
  rw [range_comp, range_comp, range_disjointUnionSpheresElim]
  exact image_mono (subset_iUnion (fun i => range (φ i)) i)

omit [IsManifold (𝓡 n) ∞ V] [T2Space V] [CompactSpace V] in
theorem IsTransverse.of_disjointUnionSpheresElim {l : ℕ} : ∀ (k₀ k₁ : ℕ) (φ : Fin (k₀ + 1) → UnitSphere m → V) (ψ : Fin (k₁ + 1) → UnitSphere l → V),
    (∀ i, ContMDiff (𝓡 m) (𝓡 n) ∞ (φ i)) → (∀ j, ContMDiff (𝓡 l) (𝓡 n) ∞ (ψ j)) →
    IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) (disjointUnionSpheresElim k₀ φ) (disjointUnionSpheresElim k₁ ψ) →
    ∀ i j, IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) (φ i) (ψ j) := by
  have left : ∀ (k₀ : ℕ) (φ : Fin (k₀ + 1) → UnitSphere m → V) {Q : Type} [TopologicalSpace Q]
      [ChartedSpace (EuclideanSpace ℝ (Fin l)) Q] (g : Q → V), (∀ i, ContMDiff (𝓡 m) (𝓡 n) ∞ (φ i)) →
      IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) (disjointUnionSpheresElim k₀ φ) g → ∀ i, IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) (φ i) g := by
    intro k₀
    induction k₀ with
    | zero => intro φ Q _ _ g _ h i; obtain ⟨i, hi⟩ := i; obtain rfl : i = 0 := (by omega); exact h
    | succ k ih =>
      intro φ Q _ _ g hc h i
      have hdiff : ∀ z, MDifferentiableAt (𝓡 m) (𝓡 n) (disjointUnionSpheresElim (k + 1) φ) z := fun z =>
        (contMDiff_disjointUnionSpheresElim (k + 1) φ hc z).mdifferentiableAt (by simp)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · intro u v huv
        have key : LinearMap.range (mfderiv (𝓡 m) (𝓡 n) (Sum.elim (φ 0) (disjointUnionSpheresElim k fun i => φ i.succ)) (Sum.inl u)).toLinearMap
            ⊔ LinearMap.range (mfderiv (𝓡 l) (𝓡 n) g v).toLinearMap = ⊤ := h (Sum.inl u) v huv
        rwa [mfderiv_sumElim_inl u (hdiff (Sum.inl u))] at key
      · have h' : IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) (disjointUnionSpheresElim k fun i => φ i.succ) g := by
          intro u v huv
          have key : LinearMap.range (mfderiv (𝓡 m) (𝓡 n) (Sum.elim (φ 0) (disjointUnionSpheresElim k fun i => φ i.succ)) (Sum.inr u)).toLinearMap
              ⊔ LinearMap.range (mfderiv (𝓡 l) (𝓡 n) g v).toLinearMap = ⊤ := h (Sum.inr u) v huv
          rwa [mfderiv_sumElim_inr u (hdiff (Sum.inr u))] at key
        exact ih _ g (fun i => hc i.succ) h' i'
  have right : ∀ (k₁ : ℕ) (ψ : Fin (k₁ + 1) → UnitSphere l → V) {P : Type} [TopologicalSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] (f : P → V), (∀ j, ContMDiff (𝓡 l) (𝓡 n) ∞ (ψ j)) →
      IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) f (disjointUnionSpheresElim k₁ ψ) → ∀ j, IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) f (ψ j) := by
    intro k₁
    induction k₁ with
    | zero => intro ψ P _ _ f _ h j; obtain ⟨j, hj⟩ := j; obtain rfl : j = 0 := (by omega); exact h
    | succ k ih =>
      intro ψ P _ _ f hc h j
      have hdiff : ∀ z, MDifferentiableAt (𝓡 l) (𝓡 n) (disjointUnionSpheresElim (k + 1) ψ) z := fun z =>
        (contMDiff_disjointUnionSpheresElim (k + 1) ψ hc z).mdifferentiableAt (by simp)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · intro u v huv
        have key : LinearMap.range (mfderiv (𝓡 m) (𝓡 n) f u).toLinearMap ⊔
            LinearMap.range (mfderiv (𝓡 l) (𝓡 n) (Sum.elim (ψ 0) (disjointUnionSpheresElim k fun j => ψ j.succ)) (Sum.inl v)).toLinearMap = ⊤ :=
          h u (Sum.inl v) huv
        rwa [mfderiv_sumElim_inl v (hdiff (Sum.inl v))] at key
      · have h' : IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) f (disjointUnionSpheresElim k fun j => ψ j.succ) := by
          intro u v huv
          have key : LinearMap.range (mfderiv (𝓡 m) (𝓡 n) f u).toLinearMap ⊔
              LinearMap.range (mfderiv (𝓡 l) (𝓡 n) (Sum.elim (ψ 0) (disjointUnionSpheresElim k fun j => ψ j.succ)) (Sum.inr v)).toLinearMap = ⊤ :=
            h u (Sum.inr v) huv
          rwa [mfderiv_sumElim_inr v (hdiff (Sum.inr v))] at key
        exact ih _ f (fun j => hc j.succ) h' j'
  intro k₀ k₁ φ ψ hφ hψ h i j
  exact right k₁ ψ (φ i) hψ (left k₀ φ (disjointUnionSpheresElim k₁ ψ) hφ h i) j

theorem exists_diffeotopy_transverse_families_fin {l : ℕ} (hT : TransversePositionByIsotopy.{0, 0, u} m l n)
    {k₀ : ℕ} (φ : Fin (k₀ + 1) → UnitSphere m → V) (hφ : ∀ i, ContMDiff (𝓡 m) (𝓡 n) ∞ (φ i))
    (hφd : ∀ i x, Injective (mfderiv (𝓡 m) (𝓡 n) (φ i) x)) (hφi : ∀ i, Injective (φ i))
    (hφdis : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    {k₁ : ℕ} (ψ : Fin (k₁ + 1) → UnitSphere l → V) (hψ : ∀ j, ContMDiff (𝓡 l) (𝓡 n) ∞ (ψ j))
    (hψd : ∀ j x, Injective (mfderiv (𝓡 l) (𝓡 n) (ψ j) x)) (hψi : ∀ j, Injective (ψ j))
    (hψdis : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))) :
    ∃ H : SmoothIdentityIsotopy n V, ∀ i j, IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) (H.1 1 ∘ φ i) (ψ j) := by
  have hΦ := contMDiff_disjointUnionSpheresElim k₀ φ hφ
  have hΦe : Manifold.IsSmoothEmbedding (𝓡 m) (𝓡 n) ∞ (disjointUnionSpheresElim k₀ φ) :=
    isSmoothEmbedding_of_injective_mfderiv_of_compactSpace (by simp) hΦ (injective_mfderiv_disjointUnionSpheresElim k₀ φ hφ hφd)
      (injective_disjointUnionSpheresElim k₀ φ hφi hφdis)
  have hΨ := contMDiff_disjointUnionSpheresElim k₁ ψ hψ
  have hΨe : Manifold.IsSmoothEmbedding (𝓡 l) (𝓡 n) ∞ (disjointUnionSpheresElim k₁ ψ) :=
    isSmoothEmbedding_of_injective_mfderiv_of_compactSpace (by simp) hΨ (injective_mfderiv_disjointUnionSpheresElim k₁ ψ hψ hψd)
      (injective_disjointUnionSpheresElim k₁ ψ hψi hψdis)
  obtain ⟨H, hH⟩ := hT (disjointUnionSpheres m k₀).carrier (disjointUnionSpheres l k₁).carrier V (disjointUnionSpheresElim k₀ φ) (disjointUnionSpheresElim k₁ ψ) hΦ hΦe hΨ hΨe
  have hcomp : ∀ (k : ℕ) (φ : Fin (k + 1) → UnitSphere m → V),
      (H.1 1 : V → V) ∘ disjointUnionSpheresElim k φ = disjointUnionSpheresElim k (fun i => H.1 1 ∘ φ i) := by
    intro k
    induction k with
    | zero => intro φ; rfl
    | succ k ih =>
      intro φ; funext z
      rcases z with a | b
      · rfl
      · exact congr_fun (ih fun i => φ i.succ) b
  rw [hcomp] at hH
  exact ⟨H, IsTransverse.of_disjointUnionSpheresElim k₀ k₁ _ ψ (fun i => (H.1 1).contMDiff.comp (hφ i)) hψ hH⟩

theorem exists_diffeotopy_transverse_families {l : ℕ} (hT : TransversePositionByIsotopy.{0, 0, u} m l n)
    {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀] (φ : ι₀ → UnitSphere m → V) (hφ : ∀ i, ContMDiff (𝓡 m) (𝓡 n) ∞ (φ i))
    (hφd : ∀ i x, Injective (mfderiv (𝓡 m) (𝓡 n) (φ i) x)) (hφi : ∀ i, Injective (φ i))
    (hφdis : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    {ι₁ : Type*} [Fintype ι₁] [Nonempty ι₁] (ψ : ι₁ → UnitSphere l → V) (hψ : ∀ j, ContMDiff (𝓡 l) (𝓡 n) ∞ (ψ j))
    (hψd : ∀ j x, Injective (mfderiv (𝓡 l) (𝓡 n) (ψ j) x)) (hψi : ∀ j, Injective (ψ j))
    (hψdis : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))) :
    ∃ H : SmoothIdentityIsotopy n V, ∀ i j, IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) (H.1 1 ∘ φ i) (ψ j) := by
  obtain ⟨k₀, ⟨e₀⟩⟩ : ∃ k, Nonempty (ι₀ ≃ Fin (k + 1)) :=
    ⟨Fintype.card ι₀ - 1, ⟨(Fintype.equivFin ι₀).trans (finCongr (by have := Fintype.card_pos (α := ι₀); omega))⟩⟩
  obtain ⟨k₁, ⟨e₁⟩⟩ : ∃ k, Nonempty (ι₁ ≃ Fin (k + 1)) :=
    ⟨Fintype.card ι₁ - 1, ⟨(Fintype.equivFin ι₁).trans (finCongr (by have := Fintype.card_pos (α := ι₁); omega))⟩⟩
  obtain ⟨H, hH⟩ := exists_diffeotopy_transverse_families_fin hT (fun i' => φ (e₀.symm i')) (fun i' => hφ _)
    (fun i' => hφd _) (fun i' => hφi _) (fun i' j' h => hφdis (e₀.symm.injective.ne h)) (fun j' => ψ (e₁.symm j'))
    (fun j' => hψ _) (fun j' => hψd _) (fun j' => hψi _) (fun i' j' h => hψdis (e₁.symm.injective.ne h))
  refine ⟨H, fun i j => ?_⟩
  simpa using hH (e₀ i) (e₁ j)

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
