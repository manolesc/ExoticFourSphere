import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.GridHomotopyExtension
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeRadialPush

noncomputable section

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace HomotopyExcision

open CubicalGrid

variable {X : Type*} [TopologicalSpace X]

structure PairConnectivity (Z C : Set X) (m : ℕ) : Prop where
  exists_mem_joinedIn : ∀ z ∈ Z, ∃ c ∈ C, JoinedIn Z z c
  subsingleton_relativeHomotopyGroup : ∀ k, k + 1 ≤ m → ∀ (c : Z) (hc : c ∈ (Subtype.val ⁻¹' C : Set Z))
    (b : RelativeHomotopyGroup k Z (Subtype.val ⁻¹' C) c hc), b = ⟦GenLoop.const⟧

variable {N M : ℕ}

def CoordinateCountCondition (A B : Set X) (m n : ℕ) (g : C(I^(Fin N), X)) (W : Face N M) : Prop :=
  ∀ y ∈ W.carrier, (g y ∉ B → y ∈ W.smallCoordsAtLeast (m + 1)) ∧ (g y ∉ A → y ∈ W.largeCoordsAtLeast (n + 1))

section

variable [NeZero M] {A B : Set X} {m n : ℕ}

structure FaceHomotopy (A B : Set X) (m n : ℕ) (g : C(I^(Fin N), X)) (W : Face N M) {d : ℕ}
    (hd : W.dim = d) where
  homotopy : C(I × I^(Fin d), X)
  apply_zero : ∀ u, homotopy (0, u) = g (W.affineChartFun hd u)
  apply_of_mem_boundary : ∀ t u, u ∈ Cube.boundary (Fin d) → homotopy (t, u) = g (W.affineChartFun hd u)
  mem_left_of_mapsTo : Set.MapsTo g W.carrier A → ∀ t u, homotopy (t, u) ∈ A
  mem_right_of_mapsTo : Set.MapsTo g W.carrier B → ∀ t u, homotopy (t, u) ∈ B
  mem_of_mapsTo_subset_inter : ∀ S ⊆ A ∩ B, Set.MapsTo g W.carrier S → ∀ t u, homotopy (t, u) ∈ S
  coordinateCountCondition_apply_one : ∀ u, (homotopy (1, u) ∉ B → W.affineChartFun hd u ∈ W.smallCoordsAtLeast (m + 1)) ∧
    (homotopy (1, u) ∉ A → W.affineChartFun hd u ∈ W.largeCoordsAtLeast (n + 1))

variable (g : C(I^(Fin N), X)) (W : Face N M) {d : ℕ} (hd : W.dim = d)

def FaceHomotopy.ofMapsToInter (hC : Set.MapsTo g W.carrier (A ∩ B)) : FaceHomotopy A B m n g W hd where
  homotopy := ⟨fun z => g (W.affineChartFun hd z.2), g.continuous.comp ((W.continuous_affineChartFun hd).comp continuous_snd)⟩
  apply_zero _ := rfl
  apply_of_mem_boundary _ _ _ := rfl
  mem_left_of_mapsTo h _ u := h (W.affineChartFun_mem_carrier hd u)
  mem_right_of_mapsTo h _ u := h (W.affineChartFun_mem_carrier hd u)
  mem_of_mapsTo_subset_inter _ _ h _ u := h (W.affineChartFun_mem_carrier hd u)
  coordinateCountCondition_apply_one u := ⟨fun h => absurd (hC (W.affineChartFun_mem_carrier hd u)).2 h, fun h => absurd (hC (W.affineChartFun_mem_carrier hd u)).1 h⟩

structure FaceCompression (Z C : Set X) (g : C(I^(Fin N), X)) (W : Face N M) {d : ℕ} (hd : W.dim = d) where
  homotopy : C(I × I^(Fin d), X)
  apply_zero : ∀ u, homotopy (0, u) = g (W.affineChartFun hd u)
  apply_of_mem_boundary : ∀ t u, u ∈ Cube.boundary (Fin d) → homotopy (t, u) = g (W.affineChartFun hd u)
  apply_mem : ∀ t u, homotopy (t, u) ∈ Z
  apply_one_mem_subspace : ∀ u, homotopy (1, u) ∈ C

def FaceCompression.ofDimZero {Z C : Set X} (hZ : PairConnectivity Z C m) (hd : W.dim = 0) (hg : Set.MapsTo g W.carrier Z) :
    FaceCompression Z C g W hd := by
  haveI : IsEmpty (Fin 0) := Fin.isEmpty'
  let u₀ : I^(Fin 0) := isEmptyElim
  have hu : ∀ u : I^(Fin 0), u = u₀ := fun u => Subsingleton.elim _ _
  have hmem : g (W.affineChartFun hd u₀) ∈ Z := hg (W.affineChartFun_mem_carrier hd u₀)
  let c := Classical.choose (hZ.exists_mem_joinedIn _ hmem)
  have hc : c ∈ C ∧ JoinedIn Z (g (W.affineChartFun hd u₀)) c := Classical.choose_spec (hZ.exists_mem_joinedIn _ hmem)
  let γ : Path (g (W.affineChartFun hd u₀)) c := hc.2.somePath
  exact
    { homotopy := ⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩
      apply_zero := fun u => by rw [hu u]; exact γ.source
      apply_of_mem_boundary := fun t u hu' => by obtain ⟨j, _⟩ := hu'; exact isEmptyElim j
      apply_mem := fun t u => hc.2.somePath_mem t
      apply_one_mem_subspace := fun u => by change γ 1 ∈ C; rw [γ.target]; exact hc.1 }

def FaceCompression.ofDimSuccLe {Z C : Set X} (hZ : PairConnectivity Z C m) {k : ℕ} (hk : k + 1 ≤ m)
    (hd : W.dim = k + 1) (hg : Set.MapsTo g W.carrier Z) (hbd : Set.MapsTo g W.boundary C) :
    FaceCompression Z C g W hd := by
  let φ : C(I^(Fin (k + 1)), Z) :=
    ⟨fun u => ⟨g (W.affineChartFun hd u), hg (W.affineChartFun_mem_carrier hd u)⟩,
      (g.continuous.comp (W.continuous_affineChartFun hd)).subtype_mk _⟩
  have hφ : ∀ u ∈ Cube.boundary (Fin (k + 1)), φ u ∈ (Subtype.val ⁻¹' C : Set Z) := fun u hu =>
    hbd ((W.affineChartFun_mem_boundary_iff hd u).mpr hu)
  have h := exists_homotopicRel_mem_of_relativeHomotopyGroup_trivial (Z := Z) (C := (Subtype.val ⁻¹' C : Set Z)) (n := k) (hZ.subsingleton_relativeHomotopyGroup k hk) φ hφ
  let φ' := Classical.choose h
  have hφ' : (∀ u, φ' u ∈ (Subtype.val ⁻¹' C : Set Z)) ∧ φ.HomotopicRel φ' (Cube.boundary (Fin (k + 1))) :=
    Classical.choose_spec h
  let Hrel := hφ'.2.some
  exact
    { homotopy := ⟨fun z => (Hrel z : X), continuous_subtype_val.comp Hrel.continuous⟩
      apply_zero := fun u => by change ((Hrel (0, u) : Z) : X) = _; rw [Hrel.apply_zero]; rfl
      apply_of_mem_boundary := fun t u hu => by
        change ((Hrel (t, u) : Z) : X) = _; rw [Hrel.eq_fst t hu]; rfl
      apply_mem := fun t u => (Hrel (t, u)).2
      apply_one_mem_subspace := fun u => by change ((Hrel (1, u) : Z) : X) ∈ C; rw [Hrel.apply_one]; exact hφ'.1 u }

variable {g W hd}

def FaceCompression.toFaceHomotopyOfMapsToLeft (Φ : FaceCompression A (A ∩ B) g W hd) (hgA : Set.MapsTo g W.carrier A)
    (hC : ¬ Set.MapsTo g W.carrier (A ∩ B)) : FaceHomotopy A B m n g W hd where
  homotopy := Φ.homotopy
  apply_zero := Φ.apply_zero
  apply_of_mem_boundary := Φ.apply_of_mem_boundary
  mem_left_of_mapsTo _ := Φ.apply_mem
  mem_right_of_mapsTo h := absurd (fun _ hy => ⟨hgA hy, h hy⟩) hC
  mem_of_mapsTo_subset_inter _ hS h := absurd (fun _ hy => hS (h hy)) hC
  coordinateCountCondition_apply_one u := ⟨fun h => absurd (Φ.apply_one_mem_subspace u).2 h, fun h => absurd (Φ.apply_one_mem_subspace u).1 h⟩

def FaceCompression.toFaceHomotopyOfMapsToRight (Φ : FaceCompression B (A ∩ B) g W hd) (hgB : Set.MapsTo g W.carrier B)
    (hC : ¬ Set.MapsTo g W.carrier (A ∩ B)) : FaceHomotopy A B m n g W hd where
  homotopy := Φ.homotopy
  apply_zero := Φ.apply_zero
  apply_of_mem_boundary := Φ.apply_of_mem_boundary
  mem_left_of_mapsTo h := absurd (fun _ hy => ⟨h hy, hgB hy⟩) hC
  mem_right_of_mapsTo _ := Φ.apply_mem
  mem_of_mapsTo_subset_inter _ hS h := absurd (fun _ hy => hS (h hy)) hC
  coordinateCountCondition_apply_one u := ⟨fun h => absurd (Φ.apply_one_mem_subspace u).2 h, fun h => absurd (Φ.apply_one_mem_subspace u).1 h⟩

variable (g W hd)

lemma smallCoordCount_eq (u : I^(Fin d)) :
    CubeRadialPush.smallCoordCount u = (Finset.univ.filter fun j : Fin d => (u j : ℝ) < 1 / 2).card := rfl

lemma largeCoordCount_eq (u : I^(Fin d)) :
    CubeRadialPush.largeCoordCount u = (Finset.univ.filter fun j : Fin d => 1 / 2 < (u j : ℝ)).card := rfl

def FaceHomotopy.ofSmallCornerPush (hmd : m + 1 ≤ d) (hgA : Set.MapsTo g W.carrier A)
    (hC : ¬ Set.MapsTo g W.carrier (A ∩ B))
    (hlow : ∀ W' : Face N M, W'.dim < W.dim → W'.carrier ⊆ W.carrier → CoordinateCountCondition A B m n g W') :
    FaceHomotopy A B m n g W hd where
  homotopy := ⟨fun z => g (W.affineChartFun hd (CubeRadialPush.pushHomotopy d z)),
    g.continuous.comp ((W.continuous_affineChartFun hd).comp (CubeRadialPush.pushHomotopy d).continuous)⟩
  apply_zero u := by change g (W.affineChartFun hd (CubeRadialPush.pushHomotopy d (0, u))) = _; rw [CubeRadialPush.pushHomotopy_zero]
  apply_of_mem_boundary t u hu := by
    change g (W.affineChartFun hd (CubeRadialPush.pushHomotopy d (t, u))) = _
    rw [CubeRadialPush.pushHomotopy_of_mem_boundary t hu]
  mem_left_of_mapsTo h t u := h (W.affineChartFun_mem_carrier hd _)
  mem_right_of_mapsTo h := absurd (fun _ hy => ⟨hgA hy, h hy⟩) hC
  mem_of_mapsTo_subset_inter _ hS h := absurd (fun _ hy => hS (h hy)) hC
  coordinateCountCondition_apply_one u := by
    change (g (W.affineChartFun hd (CubeRadialPush.pushHomotopy d (1, u))) ∉ B → _) ∧
      (g (W.affineChartFun hd (CubeRadialPush.pushHomotopy d (1, u))) ∉ A → _)
    rw [CubeRadialPush.pushHomotopy_one]
    refine ⟨fun hB => ?_, fun hA => absurd (hgA (W.affineChartFun_mem_carrier hd _)) hA⟩
    have key : m + 1 ≤ CubeRadialPush.smallCoordCount u := by
      by_cases hb : CubeRadialPush.pushMap d u ∈ Cube.boundary (Fin d)
      · have hz : W.affineChartFun hd (CubeRadialPush.pushMap d u) ∈ W.smallCoordsAtLeast (m + 1) := by
          refine W.mem_smallCoordsAtLeast_of_mem_boundary (m + 1) ((W.affineChartFun_mem_boundary_iff hd _).mpr hb) fun W' h1 h2 h3 => ?_
          exact (hlow W' h1 h2 _ h3).1 hB
        have hz' : m + 1 ≤ CubeRadialPush.smallCoordCount (CubeRadialPush.pushMap d u) := by
          rw [smallCoordCount_eq, ← W.card_smallCoords_affineChartFun hd]; exact hz.2
        by_contra hlt
        exact absurd (CubeRadialPush.pushMap_mem_boundary_and_smallCoordCount_lt hmd (not_le.mp hlt)).2 (not_lt.mpr hz')
      · exact CubeRadialPush.le_smallCoordCount_of_pushMap_notMem_boundary hmd hb
    refine ⟨W.affineChartFun_mem_carrier hd u, ?_⟩
    rw [W.card_smallCoords_affineChartFun hd, ← smallCoordCount_eq]; exact key

def FaceHomotopy.ofLargeCornerPush (hnd : n + 1 ≤ d) (hgB : Set.MapsTo g W.carrier B)
    (hC : ¬ Set.MapsTo g W.carrier (A ∩ B))
    (hlow : ∀ W' : Face N M, W'.dim < W.dim → W'.carrier ⊆ W.carrier → CoordinateCountCondition A B m n g W') :
    FaceHomotopy A B m n g W hd where
  homotopy := ⟨fun z => g (W.affineChartFun hd (CubeRadialPush.mirroredPushHomotopy d z)),
    g.continuous.comp ((W.continuous_affineChartFun hd).comp (CubeRadialPush.mirroredPushHomotopy d).continuous)⟩
  apply_zero u := by change g (W.affineChartFun hd (CubeRadialPush.mirroredPushHomotopy d (0, u))) = _; rw [CubeRadialPush.mirroredPushHomotopy_zero]
  apply_of_mem_boundary t u hu := by
    change g (W.affineChartFun hd (CubeRadialPush.mirroredPushHomotopy d (t, u))) = _
    rw [CubeRadialPush.mirroredPushHomotopy_of_mem_boundary t hu]
  mem_left_of_mapsTo h := absurd (fun _ hy => ⟨h hy, hgB hy⟩) hC
  mem_right_of_mapsTo h t u := h (W.affineChartFun_mem_carrier hd _)
  mem_of_mapsTo_subset_inter _ hS h := absurd (fun _ hy => hS (h hy)) hC
  coordinateCountCondition_apply_one u := by
    change (g (W.affineChartFun hd (CubeRadialPush.mirroredPushHomotopy d (1, u))) ∉ B → _) ∧
      (g (W.affineChartFun hd (CubeRadialPush.mirroredPushHomotopy d (1, u))) ∉ A → _)
    rw [CubeRadialPush.mirroredPushHomotopy_one]
    refine ⟨fun hB => absurd (hgB (W.affineChartFun_mem_carrier hd _)) hB, fun hA => ?_⟩
    have key : n + 1 ≤ CubeRadialPush.largeCoordCount u := by
      by_cases hb : CubeRadialPush.mirroredPushMap d u ∈ Cube.boundary (Fin d)
      · have hz : W.affineChartFun hd (CubeRadialPush.mirroredPushMap d u) ∈ W.largeCoordsAtLeast (n + 1) := by
          refine W.mem_largeCoordsAtLeast_of_mem_boundary (n + 1) ((W.affineChartFun_mem_boundary_iff hd _).mpr hb) fun W' h1 h2 h3 => ?_
          exact (hlow W' h1 h2 _ h3).2 hA
        have hz' : n + 1 ≤ CubeRadialPush.largeCoordCount (CubeRadialPush.mirroredPushMap d u) := by
          rw [largeCoordCount_eq, ← W.card_largeCoords_affineChartFun hd]; exact hz.2
        by_contra hlt
        exact absurd (CubeRadialPush.mirroredPushMap_mem_boundary_and_largeCoordCount_lt hnd (not_le.mp hlt)).2 (not_lt.mpr hz')
      · exact CubeRadialPush.le_largeCoordCount_of_mirroredPushMap_notMem hnd hb
    refine ⟨W.affineChartFun_mem_carrier hd u, ?_⟩
    rw [W.card_largeCoords_affineChartFun hd, ← largeCoordCount_eq]; exact key

theorem nonempty_faceHomotopy (hA : PairConnectivity A (A ∩ B) m) (hB : PairConnectivity B (A ∩ B) n)
    (hAB : Set.MapsTo g W.carrier A ∨ Set.MapsTo g W.carrier B)
    (hlow : ∀ W' : Face N M, W'.dim < W.dim → W'.carrier ⊆ W.carrier → CoordinateCountCondition A B m n g W') :
    Nonempty (FaceHomotopy A B m n g W hd) := by
  by_cases hC : Set.MapsTo g W.carrier (A ∩ B)
  · exact ⟨FaceHomotopy.ofMapsToInter g W hd hC⟩
  have hbdA : W.dim ≤ m → Set.MapsTo g W.carrier A → Set.MapsTo g W.boundary (A ∩ B) := by
    intro hW_mem hgA y hy
    obtain ⟨W', h1, h2, h3⟩ := Face.exists_dim_lt_of_mem_boundary hy
    refine ⟨hgA (h2 h3), by_contra fun hyB => ?_⟩
    have := (hlow W' h1 h2 y h3).1 hyB
    rw [W'.smallCoordsAtLeast_eq_empty_of_dim_lt (by omega)] at this
    exact this
  have hbdB : W.dim ≤ n → Set.MapsTo g W.carrier B → Set.MapsTo g W.boundary (A ∩ B) := by
    intro hWn hgB y hy
    obtain ⟨W', h1, h2, h3⟩ := Face.exists_dim_lt_of_mem_boundary hy
    refine ⟨by_contra fun hyA => ?_, hgB (h2 h3)⟩
    have := (hlow W' h1 h2 y h3).2 hyA
    rw [W'.largeCoordsAtLeast_eq_empty_of_dim_lt (by omega)] at this
    exact this
  rcases hAB with hgA | hgB
  · rcases Nat.lt_or_ge d (m + 1) with hdm | hdm
    · rcases d with _ | k
      · exact ⟨(FaceCompression.ofDimZero g W hA hd hgA).toFaceHomotopyOfMapsToLeft hgA hC⟩
      · exact ⟨(FaceCompression.ofDimSuccLe g W hA (by omega) hd hgA (hbdA (by omega) hgA)).toFaceHomotopyOfMapsToLeft hgA hC⟩
    · exact ⟨FaceHomotopy.ofSmallCornerPush g W hd hdm hgA hC hlow⟩
  · rcases Nat.lt_or_ge d (n + 1) with hdn | hdn
    · rcases d with _ | k
      · exact ⟨(FaceCompression.ofDimZero g W hB hd hgB).toFaceHomotopyOfMapsToRight hgB hC⟩
      · exact ⟨(FaceCompression.ofDimSuccLe g W hB (by omega) hd hgB (hbdB (by omega) hgB)).toFaceHomotopyOfMapsToRight hgB hC⟩
    · exact ⟨FaceHomotopy.ofLargeCornerPush g W hd hdn hgB hC hlow⟩

end

section

instance instDecidableEqFace : DecidableEq (Face N M) := Classical.decEq _

variable [NeZero M] {A B : Set X} {m n : ℕ} (f : C(I^(Fin N), X))

structure PartialDeformation (A B : Set X) (m n : ℕ) (f : C(I^(Fin N), X)) (𝓓 : Finset (Face N M)) where
  map : C(I^(Fin N), X)
  homotopy : f.Homotopy map
  homotopy_mem_left : ∀ W : Face N M, Set.MapsTo f W.carrier A → ∀ t, ∀ y ∈ W.carrier, homotopy (t, y) ∈ A
  homotopy_mem_right : ∀ W : Face N M, Set.MapsTo f W.carrier B → ∀ t, ∀ y ∈ W.carrier, homotopy (t, y) ∈ B
  homotopy_mem_of_subset_inter : ∀ S ⊆ A ∩ B, ∀ W : Face N M, Set.MapsTo f W.carrier S → ∀ t, ∀ y ∈ W.carrier, homotopy (t, y) ∈ S
  coordinateCountCondition : ∀ W ∈ 𝓓, CoordinateCountCondition A B m n map W

def PartialDeformation.refl : PartialDeformation A B m n f (∅ : Finset (Face N M)) where
  map := f
  homotopy := ContinuousMap.Homotopy.refl f
  homotopy_mem_left _ h _ _ hy := h hy
  homotopy_mem_right _ h _ _ hy := h hy
  homotopy_mem_of_subset_inter _ _ _ h _ _ hy := h hy
  coordinateCountCondition _ h := absurd h (Finset.notMem_empty _)

variable {f}
variable (hA : PairConnectivity A (A ∩ B) m) (hB : PairConnectivity B (A ∩ B) n)
  (hLeb : ∀ W : Face N M, Set.MapsTo f W.carrier A ∨ Set.MapsTo f W.carrier B)

include hA hB hLeb in
theorem PartialDeformation.nonempty_insert {𝓓 : Finset (Face N M)} (s : PartialDeformation A B m n f 𝓓) (W₀ : Face N M) (hW₀ : W₀ ∉ 𝓓)
    (hlt : ∀ W' : Face N M, W'.dim < W₀.dim → W' ∈ 𝓓) (hle : ∀ W ∈ 𝓓, W.dim ≤ W₀.dim) :
    Nonempty (PartialDeformation A B m n f (insert W₀ 𝓓)) := by
  classical
  let g := s.map
  have hg : ∀ y, s.homotopy (1, y) = g y := fun y => s.homotopy.apply_one y
  have hgA : ∀ W : Face N M, Set.MapsTo f W.carrier A → Set.MapsTo g W.carrier A :=
    fun W h y hy => by rw [← hg]; exact s.homotopy_mem_left W h 1 y hy
  have hgB : ∀ W : Face N M, Set.MapsTo f W.carrier B → Set.MapsTo g W.carrier B :=
    fun W h y hy => by rw [← hg]; exact s.homotopy_mem_right W h 1 y hy
  have hgS : ∀ S ⊆ A ∩ B, ∀ W : Face N M, Set.MapsTo f W.carrier S → Set.MapsTo g W.carrier S :=
    fun S hS W h y hy => by rw [← hg]; exact s.homotopy_mem_of_subset_inter S hS W h 1 y hy
  have hgAB : Set.MapsTo g W₀.carrier A ∨ Set.MapsTo g W₀.carrier B :=
    (hLeb W₀).imp (hgA W₀) (hgB W₀)
  have hlow : ∀ W' : Face N M, W'.dim < W₀.dim → W'.carrier ⊆ W₀.carrier → CoordinateCountCondition A B m n g W' :=
    fun W' h1 _ => s.coordinateCountCondition W' (hlt W' h1)
  obtain ⟨Φ⟩ := nonempty_faceHomotopy g W₀ rfl hA hB hgAB hlow
  let 𝓢 : Set (Face N M) := ↑(insert W₀ 𝓓)
  have h𝓢 : ∀ W ∈ 𝓢, ∀ W' : Face N M, W'.carrier ⊆ W.carrier → W' ∈ 𝓢 := by
    intro W hW W' hW'
    have hW : W ∈ insert W₀ 𝓓 := by exact_mod_cast hW
    have hdimW : W.dim ≤ W₀.dim := by
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact le_rfl
      · exact hle W hW
    rcases Nat.lt_or_ge W'.dim W.dim with h | h
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hlt W' (h.trans_le hdimW)))
    · rw [Face.eq_of_carrier_subset_of_dim_le hW' h]; exact hW
  have hbd : ∀ y ∈ W₀.carrier, ∀ W ∈ 𝓓, y ∈ W.carrier → y ∈ W₀.boundary := by
    intro y hy W hW hyW
    by_contra hyb
    have h1 := Face.carrier_subset_of_mem_of_not_mem_boundary hy hyb hyW
    have h2 := Face.eq_of_carrier_subset_of_dim_le h1 (hle W hW)
    exact hW₀ (h2 ▸ hW)
  let h : I × (I^(Fin N)) → X := fun z =>
    if z.2 ∈ W₀.carrier then Φ.homotopy (z.1, W₀.clampedInvChart rfl z.2) else g z.2
  have h_of_mem : ∀ t, ∀ y ∈ W₀.carrier, h (t, y) = Φ.homotopy (t, W₀.clampedInvChart rfl y) := fun t y hy => if_pos hy
  have h_of_not_mem : ∀ t, ∀ y ∉ W₀.carrier, h (t, y) = g y := fun t y hy => if_neg hy
  have h_bdry : ∀ t, ∀ y ∈ W₀.boundary, h (t, y) = g y := by
    intro t y hy
    rw [h_of_mem t y hy.1, Φ.apply_of_mem_boundary t _ ((W₀.clampedInvChart_mem_boundary_iff rfl hy.1).mpr hy),
      W₀.affineChartFun_clampedInvChart rfl hy.1]
  have h_supp𝓓 : ∀ t y, (∃ W ∈ 𝓓, y ∈ W.carrier) → h (t, y) = g y := by
    rintro t y ⟨W, hW, hyW⟩
    by_cases hy : y ∈ W₀.carrier
    · exact h_bdry t y (hbd y hy W hW hyW)
    · exact h_of_not_mem t y hy
  have hsupp : (⋃ W ∈ 𝓢, W.carrier) = (⋃ W ∈ (↑𝓓 : Set (Face N M)), W.carrier) ∪ W₀.carrier := by
    ext y
    simp only [𝓢, Finset.coe_insert, Set.mem_iUnion, Set.mem_insert_iff, Finset.mem_coe, Set.mem_union,
      exists_prop]
    constructor
    · rintro ⟨W, rfl | hW, hy⟩
      · exact Or.inr hy
      · exact Or.inl ⟨W, hW, hy⟩
    · rintro (⟨W, hW, hy⟩ | hy)
      · exact ⟨W, Or.inr hW, hy⟩
      · exact ⟨W₀, Or.inl rfl, hy⟩
  have hmem𝓓 : ∀ y, y ∈ (⋃ W ∈ (↑𝓓 : Set (Face N M)), W.carrier) ↔ ∃ W ∈ 𝓓, y ∈ W.carrier := by
    intro y; simp
  have hclosed𝓓 : IsClosed (⋃ W ∈ (↑𝓓 : Set (Face N M)), W.carrier) :=
    isClosed_biUnion_finset fun W _ => W.isClosed_carrier
  have hh : ContinuousOn h {z : I × (I^(Fin N)) | z.2 ∈ ⋃ W ∈ 𝓢, W.carrier} := by
    rw [hsupp]
    have e : {z : I × (I^(Fin N)) | z.2 ∈ (⋃ W ∈ (↑𝓓 : Set (Face N M)), W.carrier) ∪ W₀.carrier} =
        {z | z.2 ∈ ⋃ W ∈ (↑𝓓 : Set (Face N M)), W.carrier} ∪ {z | z.2 ∈ W₀.carrier} := rfl
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hclosed𝓓.preimage continuous_snd)
      (W₀.isClosed_carrier.preimage continuous_snd)
    · refine (g.continuous.comp continuous_snd).continuousOn.congr fun z hz => ?_
      exact h_supp𝓓 z.1 z.2 ((hmem𝓓 z.2).mp hz)
    · refine (Φ.homotopy.continuous.comp (continuous_fst.prodMk
        ((W₀.clampedInvChart rfl).continuous.comp continuous_snd))).continuousOn.congr fun z hz => ?_
      exact h_of_mem z.1 z.2 hz
  have h0 : ∀ y ∈ ⋃ W ∈ 𝓢, W.carrier, h (0, y) = g y := by
    intro y hy
    by_cases hyW : y ∈ W₀.carrier
    · rw [h_of_mem 0 y hyW, Φ.apply_zero, W₀.affineChartFun_clampedInvChart rfl hyW]
    · exact h_of_not_mem 0 y hyW
  obtain ⟨Hp, hHp0, hHp𝓢, hHploc⟩ := exists_grid_homotopy_extension 𝓢 h𝓢 g h hh h0
  have hvals : ∀ (T : Set X) (W : Face N M), Set.MapsTo g W.carrier T →
      (Set.MapsTo g W₀.carrier T → ∀ t u, Φ.homotopy (t, u) ∈ T) → ∀ t, ∀ y ∈ W.carrier, Hp (t, y) ∈ T := by
    intro T W hgW hΦ t y hy
    rcases hHploc W t y hy with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
    · rw [← he]; exact hgW hz
    · rw [← he]
      obtain ⟨hzW, hz𝓢⟩ := hz
      by_cases hzW₀ : z.2 ∈ W₀.carrier
      · by_cases hzb : z.2 ∈ W₀.boundary
        · rw [show z = (z.1, z.2) from rfl, h_bdry z.1 z.2 hzb]; exact hgW hzW
        · have hsub := Face.carrier_subset_of_mem_of_not_mem_boundary hzW₀ hzb hzW
          rw [show z = (z.1, z.2) from rfl, h_of_mem z.1 z.2 hzW₀]
          exact hΦ (fun w hw => hgW (hsub hw)) _ _
      · rw [show z = (z.1, z.2) from rfl, h_of_not_mem z.1 z.2 hzW₀]; exact hgW hzW
  let g' : C(I^(Fin N), X) := ⟨fun y => Hp (1, y), Hp.continuous.comp (by fun_prop)⟩
  let piece : g.Homotopy g' :=
    { toFun := Hp, continuous_toFun := Hp.continuous, map_zero_left := hHp0, map_one_left := fun _ => rfl }
  have hHp1 : ∀ W ∈ 𝓓, ∀ y ∈ W.carrier, g' y = g y := by
    intro W hW y hy
    change Hp (1, y) = g y
    rw [hHp𝓢 1 y (by rw [hsupp]; exact Or.inl ((hmem𝓓 y).mpr ⟨W, hW, hy⟩))]
    exact h_supp𝓓 1 y ⟨W, hW, hy⟩
  refine ⟨{ map := g', homotopy := s.homotopy.trans piece, homotopy_mem_left := ?_, homotopy_mem_right := ?_, homotopy_mem_of_subset_inter := ?_, coordinateCountCondition := ?_ }⟩
  · intro W hW t y hy
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact s.homotopy_mem_left W hW _ y hy
    · exact hvals A W (hgA W hW) Φ.mem_left_of_mapsTo _ y hy
  · intro W hW t y hy
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact s.homotopy_mem_right W hW _ y hy
    · exact hvals B W (hgB W hW) Φ.mem_right_of_mapsTo _ y hy
  · intro S hS W hW t y hy
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact s.homotopy_mem_of_subset_inter S hS W hW _ y hy
    · exact hvals S W (hgS S hS W hW) (Φ.mem_of_mapsTo_subset_inter S hS) _ y hy
  · intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW
    · intro y hy
      have e : g' y = Φ.homotopy (1, W.clampedInvChart rfl y) := by
        change Hp (1, y) = _
        rw [hHp𝓢 1 y (by rw [hsupp]; exact Or.inr hy), h_of_mem 1 y hy]
      have hP := Φ.coordinateCountCondition_apply_one (W.clampedInvChart rfl y)
      rw [W.affineChartFun_clampedInvChart rfl hy, ← e] at hP
      exact hP
    · intro y hy
      rw [hHp1 W hW y hy]
      exact s.coordinateCountCondition W hW y hy

include hA hB hLeb in
theorem PartialDeformation.nonempty_of_dim_closed (𝓓 : Finset (Face N M)) (hadm : ∀ W ∈ 𝓓, ∀ W' : Face N M, W'.dim < W.dim → W' ∈ 𝓓) :
    Nonempty (PartialDeformation A B m n f 𝓓) := by
  induction h : 𝓓.card generalizing 𝓓 with
  | zero =>
    rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨PartialDeformation.refl f⟩
  | succ k ih =>
    have hne : 𝓓.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨W₀, hW₀, hmax⟩ := Finset.exists_max_image 𝓓 Face.dim hne
    have hadm' : ∀ W ∈ 𝓓.erase W₀, ∀ W' : Face N M, W'.dim < W.dim → W' ∈ 𝓓.erase W₀ := by
      intro W hW W' hW'
      have hW𝓓 := Finset.mem_of_mem_erase hW
      exact Finset.mem_erase.mpr ⟨fun h => absurd (hmax W hW𝓓) (not_le.mpr (h ▸ hW')), hadm W hW𝓓 W' hW'⟩
    obtain ⟨s⟩ := ih (𝓓.erase W₀) hadm' (by rw [Finset.card_erase_of_mem hW₀, h, Nat.add_sub_cancel])
    have := s.nonempty_insert hA hB hLeb W₀ (Finset.notMem_erase W₀ 𝓓)
      (fun W' hW' => Finset.mem_erase.mpr ⟨fun h => by rw [h] at hW'; exact lt_irrefl _ hW', hadm W₀ hW₀ W' hW'⟩)
      (fun W hW => hmax W (Finset.mem_of_mem_erase hW))
    rwa [Finset.insert_erase hW₀] at this

end

section

variable {A B : Set X} {m n : ℕ}

theorem exists_deformation_of_faces_mapsTo [NeZero M] (hA : PairConnectivity A (A ∩ B) m) (hB : PairConnectivity B (A ∩ B) n)
    (f : C(I^(Fin N), X)) (hLeb : ∀ W : Face N M, Set.MapsTo f W.carrier A ∨ Set.MapsTo f W.carrier B) :
    ∃ H : C(I × I^(Fin N), X),
      (∀ y, H (0, y) = f y) ∧
      (∀ W : Face N M, Set.MapsTo f W.carrier A → ∀ t, ∀ y ∈ W.carrier, H (t, y) ∈ A) ∧
      (∀ W : Face N M, Set.MapsTo f W.carrier B → ∀ t, ∀ y ∈ W.carrier, H (t, y) ∈ B) ∧
      (∀ S ⊆ A ∩ B, ∀ W : Face N M, Set.MapsTo f W.carrier S → ∀ t, ∀ y ∈ W.carrier, H (t, y) ∈ S) ∧
      (∀ W : Face N M, ∀ y ∈ W.carrier,
        (H (1, y) ∉ B → y ∈ W.smallCoordsAtLeast (m + 1)) ∧ (H (1, y) ∉ A → y ∈ W.largeCoordsAtLeast (n + 1))) := by
  obtain ⟨s⟩ := PartialDeformation.nonempty_of_dim_closed hA hB hLeb (Finset.univ : Finset (Face N M))
    (fun _ _ W' _ => Finset.mem_univ W')
  refine ⟨s.homotopy, s.homotopy.apply_zero, s.homotopy_mem_left, s.homotopy_mem_right, s.homotopy_mem_of_subset_inter, fun W y hy => ?_⟩
  change (s.homotopy (1, y) ∉ B → _) ∧ (s.homotopy (1, y) ∉ A → _)
  rw [s.homotopy.apply_one]
  exact s.coordinateCountCondition W (Finset.mem_univ W) y hy

theorem exists_deformation (hAo : IsOpen A) (hBo : IsOpen B) (hAB : A ∪ B = Set.univ)
    (hA : PairConnectivity A (A ∩ B) m) (hB : PairConnectivity B (A ∩ B) n) (f : C(I^(Fin N), X)) :
    ∃ (M : ℕ) (_ : NeZero M) (H : C(I × I^(Fin N), X)),
      (∀ W : Face N M, Set.MapsTo f W.carrier A ∨ Set.MapsTo f W.carrier B) ∧
      (∀ y, H (0, y) = f y) ∧
      (∀ W : Face N M, Set.MapsTo f W.carrier A → ∀ t, ∀ y ∈ W.carrier, H (t, y) ∈ A) ∧
      (∀ W : Face N M, Set.MapsTo f W.carrier B → ∀ t, ∀ y ∈ W.carrier, H (t, y) ∈ B) ∧
      (∀ S ⊆ A ∩ B, ∀ W : Face N M, Set.MapsTo f W.carrier S → ∀ t, ∀ y ∈ W.carrier, H (t, y) ∈ S) ∧
      (∀ W : Face N M, ∀ y ∈ W.carrier,
        (H (1, y) ∉ B → y ∈ W.smallCoordsAtLeast (m + 1)) ∧ (H (1, y) ∉ A → y ∈ W.largeCoordsAtLeast (n + 1))) := by
  obtain ⟨M, hM, hLeb⟩ := exists_pos_forall_image_carrier_subset_or_subset hAo hBo hAB f
  haveI : NeZero M := ⟨hM.ne'⟩
  have hLeb' : ∀ W : Face N M, Set.MapsTo f W.carrier A ∨ Set.MapsTo f W.carrier B := fun W =>
    (hLeb W).imp (fun h y hy => h ⟨y, hy, rfl⟩) (fun h y hy => h ⟨y, hy, rfl⟩)
  obtain ⟨H, h0, h1, h2, h3, h4⟩ := exists_deformation_of_faces_mapsTo hA hB f hLeb'
  exact ⟨M, inferInstance, H, hLeb', h0, h1, h2, h3, h4⟩

end

end HomotopyExcision

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
