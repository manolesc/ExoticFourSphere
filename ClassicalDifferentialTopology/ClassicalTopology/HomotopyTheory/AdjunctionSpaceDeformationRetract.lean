import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyCompression
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.AdjunctionSpace

open scoped unitInterval Topology
open Set Topology

noncomputable section

universe u v

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

section

variable {K : Type u} {D : Type v} [TopologicalSpace K] [TopologicalSpace D]

theorem AdjunctionSpace.exists_homotopyEquiv_inl_of_strongDeformRetract (S : Set D) (f : C(S, K)) (R : C(I × D, D))
    (hR0 : ∀ d, R (0, d) = d) (hRS : ∀ (t : I) (s : S), R (t, s) = s) (hR1 : ∀ d, R (1, d) ∈ S) :
    ∃ e : K ≃ₕ AdjunctionSpace S f, e.toFun = AdjunctionSpace.inl S f := by
  let r : C(AdjunctionSpace S f, K) := AdjunctionSpace.lift S f (ContinuousMap.id K)
    ⟨fun d => f ⟨R (1, d), hR1 d⟩, f.continuous.comp ((R.continuous.comp (by fun_prop)).subtype_mk _)⟩
    (fun s => by change f ⟨R (1, s), hR1 s⟩ = f s; congr 1; exact Subtype.ext (hRS 1 s))
  have hr_inl : r.comp (AdjunctionSpace.inl S f) = ContinuousMap.id K := rfl
  let φt : I × (K ⊕ D) → AdjunctionSpace S f := fun p =>
    Sum.elim (fun q : I × K => AdjunctionSpace.inl S f q.2) (fun q : I × D => AdjunctionSpace.inr S f (R q))
      (Homeomorph.prodSumDistrib p)
  have hφc : Continuous φt :=
    (((AdjunctionSpace.inl S f).continuous.comp continuous_snd).sumElim
      ((AdjunctionSpace.inr S f).continuous.comp R.continuous)).comp Homeomorph.prodSumDistrib.continuous
  have hφ_inl : ∀ t k, φt (t, Sum.inl k) = AdjunctionSpace.inl S f k := fun _ _ => rfl
  have hφ_inr : ∀ t d, φt (t, Sum.inr d) = AdjunctionSpace.inr S f (R (t, d)) := fun _ _ => rfl
  let Φf : I × AdjunctionSpace S f → AdjunctionSpace S f := fun p =>
    Quot.lift (fun z => φt (p.1, z)) (by
      rintro _ _ ⟨s, rfl, rfl⟩
      change φt (p.1, Sum.inr (s : D)) = φt (p.1, Sum.inl (f s))
      rw [hφ_inr, hφ_inl, hRS]
      exact AdjunctionSpace.inr_coe S f s) p.2
  have hΦc : Continuous Φf := by
    apply (AdjunctionSpace.isQuotientMap_mk S f).continuous_lift_prod_right
    exact hφc
  let Φ : (ContinuousMap.id (AdjunctionSpace S f)).Homotopy ((AdjunctionSpace.inl S f).comp r) :=
    { toFun := Φf
      continuous_toFun := hΦc
      map_zero_left := fun q => by
        induction q using AdjunctionSpace.ind with
        | hl k => rfl
        | hr d => change AdjunctionSpace.inr S f (R (0, d)) = AdjunctionSpace.inr S f d; rw [hR0]
      map_one_left := fun q => by
        induction q using AdjunctionSpace.ind with
        | hl k => rfl
        | hr d =>
          change AdjunctionSpace.inr S f (R (1, d)) = AdjunctionSpace.inl S f (f ⟨R (1, d), hR1 d⟩)
          exact AdjunctionSpace.inr_of_mem S f (hR1 d) }
  exact ⟨{ toFun := AdjunctionSpace.inl S f, invFun := r,
           left_inv := by rw [hr_inl], right_inv := ⟨Φ.symm⟩ }, rfl⟩

end

namespace Cube

variable {m : ℕ}

def deformRetractTopSideFaces (m : ℕ) : C(I × (I^(Fin (m + 1))), I^(Fin (m + 1))) where
  toFun p := convexCombination p.1 p.2 (retractionTopSideFaces m p.2)
  continuous_toFun := continuous_convexCombination.comp
    (continuous_fst.prodMk (continuous_snd.prodMk ((retractionTopSideFaces m).continuous.comp continuous_snd)))

@[simp] lemma deformRetractTopSideFaces_zero (y : I^(Fin (m + 1))) : deformRetractTopSideFaces m (0, y) = y := by
  simp [deformRetractTopSideFaces]

lemma deformRetractTopSideFaces_one_mem (y : I^(Fin (m + 1))) : deformRetractTopSideFaces m (1, y) ∈ topSideFaces m := by
  simp only [deformRetractTopSideFaces, ContinuousMap.coe_mk, convexCombination_one]; exact retractionTopSideFaces_mem y

lemma deformRetractTopSideFaces_of_mem (t : I) {y : I^(Fin (m + 1))} (hy : y ∈ topSideFaces m) :
    deformRetractTopSideFaces m (t, y) = y := by
  simp only [deformRetractTopSideFaces, ContinuousMap.coe_mk, retractionTopSideFaces_of_mem hy]
  ext i; simp [convexCombination]; ring

end Cube

def unitIntervalConvexCombination (s a b : I) : I := ⟨(1 - s) * a + s * b, by
  constructor <;> nlinarith [unitInterval.nonneg s, unitInterval.le_one s, unitInterval.nonneg a,
    unitInterval.le_one a, unitInterval.nonneg b, unitInterval.le_one b]⟩

@[simp] lemma unitIntervalConvexCombination_zero (a b : I) : unitIntervalConvexCombination 0 a b = a := Subtype.ext (by simp [unitIntervalConvexCombination])
@[simp] lemma unitIntervalConvexCombination_one (a b : I) : unitIntervalConvexCombination 1 a b = b := Subtype.ext (by simp [unitIntervalConvexCombination])
@[simp] lemma unitIntervalConvexCombination_self (s a : I) : unitIntervalConvexCombination s a a = a := Subtype.ext (by simp [unitIntervalConvexCombination]; ring)
lemma continuous_unitIntervalConvexCombination : Continuous fun p : I × I × I => unitIntervalConvexCombination p.1 p.2.1 p.2.2 :=
  Continuous.subtype_mk (by fun_prop) _

namespace Cube

variable {m : ℕ}

abbrev cylinderBase (m : ℕ) : Set (I × (I^(Fin m))) := HomotopyExtensionRetraction.cylinderBase (Cube.boundary (Fin m))

lemma isClosed_cylinderBase : IsClosed (cylinderBase m) := HomotopyExtensionRetraction.isClosed_cylinderBase Cube.isClosed_boundary

def deformRetractCylinderBase (m : ℕ) : C(I × (I × (I^(Fin m))), I × (I^(Fin m))) where
  toFun p := (unitIntervalConvexCombination p.1 p.2.1 ((homotopyExtensionRetraction (Fin m)).retraction p.2).1,
    fun i => unitIntervalConvexCombination p.1 (p.2.2 i) (((homotopyExtensionRetraction (Fin m)).retraction p.2).2 i))
  continuous_toFun := by
    have hr := (homotopyExtensionRetraction (Fin m)).retraction.continuous
    refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
    · exact continuous_unitIntervalConvexCombination.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_fst.comp (hr.comp continuous_snd))))
    · exact continuous_unitIntervalConvexCombination.comp (continuous_fst.prodMk
        (((continuous_apply i).comp continuous_snd.snd).prodMk
          ((continuous_apply i).comp (continuous_snd.comp (hr.comp continuous_snd)))))

@[simp] lemma deformRetractCylinderBase_zero (z : I × (I^(Fin m))) : deformRetractCylinderBase m (0, z) = z := by
  ext <;> simp [deformRetractCylinderBase]

lemma deformRetractCylinderBase_one_mem (z : I × (I^(Fin m))) : deformRetractCylinderBase m (1, z) ∈ cylinderBase m := by
  have : deformRetractCylinderBase m (1, z) = (homotopyExtensionRetraction (Fin m)).retraction z := by
    ext <;> simp [deformRetractCylinderBase]
  rw [this]; exact (homotopyExtensionRetraction (Fin m)).retraction_mem z

lemma deformRetractCylinderBase_of_mem (s : I) {z : I × (I^(Fin m))} (hz : z ∈ cylinderBase m) :
    deformRetractCylinderBase m (s, z) = z := by
  have hr : (homotopyExtensionRetraction (Fin m)).retraction z = z := (homotopyExtensionRetraction (Fin m)).retraction_eq_self z hz
  ext <;> simp [deformRetractCylinderBase, hr]

theorem exists_homotopyEquiv_inl_cylinderBase {K : Type u} [TopologicalSpace K] (ψ : C(cylinderBase m, K)) :
    ∃ e : K ≃ₕ AdjunctionSpace (cylinderBase m) ψ, e.toFun = AdjunctionSpace.inl (cylinderBase m) ψ :=
  AdjunctionSpace.exists_homotopyEquiv_inl_of_strongDeformRetract (cylinderBase m) ψ (deformRetractCylinderBase m) deformRetractCylinderBase_zero
    (fun t s => deformRetractCylinderBase_of_mem t s.2) deformRetractCylinderBase_one_mem

def adjunctionTopFace {K : Type u} [TopologicalSpace K] (ψ : C(cylinderBase (m + 1), K)) : Set (AdjunctionSpace (cylinderBase (m + 1)) ψ) :=
  (fun u : I^(Fin (m + 1)) => AdjunctionSpace.inr (cylinderBase (m + 1)) ψ (1, u)) '' univ

theorem contractibleSpace_adjunctionTopFace {K : Type u} [TopologicalSpace K] (Ψ : C(I^(Fin (m + 1)), K)) (k₀ : K)
    (hJ : ∀ u ∈ topSideFaces m, Ψ u = k₀)
    (hinj : ∀ u ∈ Cube.boundary (Fin (m + 1)), ∀ u' ∈ Cube.boundary (Fin (m + 1)),
      Ψ u = Ψ u' → u = u' ∨ (u ∈ topSideFaces m ∧ u' ∈ topSideFaces m))
    (ψ : C(cylinderBase (m + 1), K)) (hψ : ∀ z : cylinderBase (m + 1), ψ z = Ψ z.1.2)
    [T2Space (AdjunctionSpace (cylinderBase (m + 1)) ψ)] :
    ContractibleSpace (adjunctionTopFace ψ) := by
  let Y := AdjunctionSpace (cylinderBase (m + 1)) ψ
  let ι : C(I × (I^(Fin (m + 1))), Y) := AdjunctionSpace.inr (cylinderBase (m + 1)) ψ
  let χ : (I^(Fin (m + 1))) → adjunctionTopFace ψ := fun u => ⟨ι (1, u), u, mem_univ _, rfl⟩
  have hχc : Continuous χ := (ι.continuous.comp (by fun_prop)).subtype_mk _
  have hχs : Function.Surjective χ := by rintro ⟨_, u, -, rfl⟩; exact ⟨u, rfl⟩
  have hχq : IsQuotientMap χ := hχc.isClosedMap.isQuotientMap hχc hχs
  have hmem1 : ∀ u ∈ Cube.boundary (Fin (m + 1)), ((1 : I), u) ∈ cylinderBase (m + 1) := fun u hu => Or.inr hu
  have hι_eq : ∀ u u', ι (1, u) = ι (1, u') → u = u' ∨ (u ∈ topSideFaces m ∧ u' ∈ topSideFaces m) := by
    intro u u' h
    by_cases huu : u = u'
    · exact Or.inl huu
    rcases (AdjunctionSpace.inr_eq_inr_iff (cylinderBase (m + 1)) ψ).1 h with h | ⟨hz, hz', hψψ⟩
    · exact Or.inl (by simpa using congrArg Prod.snd h)
    · have hu : u ∈ Cube.boundary (Fin (m + 1)) := hz.resolve_left one_ne_zero
      have hu' : u' ∈ Cube.boundary (Fin (m + 1)) := hz'.resolve_left one_ne_zero
      rw [hψ, hψ] at hψψ
      exact hinj u hu u' hu' hψψ
  have hι_J : ∀ u ∈ topSideFaces m, ι (1, u) = AdjunctionSpace.inl (cylinderBase (m + 1)) ψ k₀ := fun u hu => by
    rw [show ι (1, u) = AdjunctionSpace.inr (cylinderBase (m + 1)) ψ (1, u) from rfl,
      AdjunctionSpace.inr_of_mem (cylinderBase (m + 1)) ψ (hmem1 u (topSideFaces_subset_boundary hu)), hψ]
    exact congrArg _ (hJ u hu)
  let cf : I × adjunctionTopFace ψ → adjunctionTopFace ψ := fun p =>
    χ (deformRetractTopSideFaces m (p.1, (hχs p.2).choose))
  have hcf : ∀ s u, cf (s, χ u) = χ (deformRetractTopSideFaces m (s, u)) := by
    intro s u
    have hc := (hχs (χ u)).choose_spec
    rcases hι_eq _ _ (congrArg Subtype.val hc) with h | ⟨h1, h2⟩
    · simp only [cf]; rw [h]
    · simp only [cf]
      rw [deformRetractTopSideFaces_of_mem s h1, deformRetractTopSideFaces_of_mem s h2]
      exact hc
  have hcc : Continuous cf := by
    apply hχq.continuous_lift_prod_right
    have : (fun p : I × (I^(Fin (m + 1))) => cf (p.1, χ p.2)) =
        fun p => χ (deformRetractTopSideFaces m (p.1, p.2)) := funext fun p => hcf p.1 p.2
    rw [this]
    exact hχc.comp (deformRetractTopSideFaces m).continuous
  refine (contractible_iff_id_nullhomotopic _).2 ⟨χ (corner m), ⟨?_⟩⟩
  refine { toFun := cf, continuous_toFun := hcc, map_zero_left := fun a => ?_,
           map_one_left := fun a => ?_ }
  · obtain ⟨u, rfl⟩ := hχs a
    change cf (0, χ u) = χ u
    rw [hcf, deformRetractTopSideFaces_zero]
  · obtain ⟨u, rfl⟩ := hχs a
    change cf (1, χ u) = χ (corner m)
    rw [hcf]
    exact Subtype.ext ((hι_J _ (deformRetractTopSideFaces_one_mem u)).trans (hι_J _ corner_mem_topSideFaces).symm)

end Cube

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
