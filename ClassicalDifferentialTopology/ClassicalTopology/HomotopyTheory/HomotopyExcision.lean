import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyExcisionDeformation
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ExcisionComparisonInjective

noncomputable section

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace CubicalGrid.Face

variable {N M : ℕ} [NeZero M]

omit [NeZero M] in
lemma free_eq_univ_of_dim_eq {W : Face N M} (h : W.dim = N) : W.free = Finset.univ :=
  Finset.eq_univ_of_card W.free (by simpa [dim] using h)

theorem exists_face_mem_coord_const (y : I^(Fin N)) (l : Fin N) (hv : (y l : ℝ) = 0 ∨ (y l : ℝ) = 1) :
    ∃ W : Face N M, y ∈ W.carrier ∧ ∀ z ∈ W.carrier, z l = y l := by
  obtain ⟨W₀, hdim, hy⟩ := exists_dim_eq_and_mem_carrier (M := M) y
  have hl : l ∈ W₀.free := by rw [free_eq_univ_of_dim_eq hdim]; exact Finset.mem_univ l
  obtain ⟨h1, h2⟩ := (hy l).1 hl
  rcases hv with hv | hv
  · have hlo : W₀.lowerEndpoint l = 0 := by
      have : 0 ≤ W₀.lowerEndpoint l := by rw [lowerEndpoint]; exact div_nonneg (by positivity) mesh_pos.le
      linarith
    refine ⟨W₀.lowerFace l, (W₀.mem_lowerFace_carrier_iff hl y).mpr ⟨hy, by rw [hv, hlo]⟩, fun z hz => ?_⟩
    have := ((W₀.mem_lowerFace_carrier_iff hl z).mp hz).2
    exact Subtype.ext (by rw [this, hlo, hv])
  · have hhi : W₀.upperEndpoint l = 1 := by
      have : W₀.upperEndpoint l ≤ 1 := by
        rw [upperEndpoint, div_le_one mesh_pos]; exact_mod_cast W₀.index_lt_of_mem_free l hl
      linarith
    refine ⟨W₀.upperFace l hl, (W₀.mem_upperFace_carrier_iff hl y).mpr ⟨hy, by rw [hv, hhi]⟩, fun z hz => ?_⟩
    have := ((W₀.mem_upperFace_carrier_iff hl z).mp hz).2
    exact Subtype.ext (by rw [this, hhi, hv])

lemma exists_index_le_le (t : I) : ∃ a : ℕ, a < M ∧ (a : ℝ) / M ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((a : ℝ) + 1) / M := by
  have hM := NeZero.pos M
  refine ⟨min ⌊(M : ℝ) * (t : ℝ)⌋₊ (M - 1), by have := min_le_right ⌊(M : ℝ) * (t : ℝ)⌋₊ (M - 1); omega, ?_⟩
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hfl : (⌊(M : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ M * t := Nat.floor_le (by positivity)
  have hlt : (M : ℝ) * t < ⌊(M : ℝ) * (t : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [div_le_iff₀ mesh_pos, le_div_iff₀ mesh_pos]
  by_cases h : ⌊(M : ℝ) * (t : ℝ)⌋₊ ≤ M - 1
  · rw [min_eq_left h]; constructor <;> linarith
  · rw [min_eq_right (le_of_not_ge h)]
    have hM1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hM1]
    have : (M : ℝ) - 1 ≤ ⌊(M : ℝ) * (t : ℝ)⌋₊ := by rw [← hM1]; exact_mod_cast (not_le.mp h).le
    constructor <;> nlinarith

theorem exists_fullDim_face_mem_of_same_column {K : ℕ} (W : Face (K + 1) M) (hW : W.dim = K + 1) (y' : I^(Fin (K + 1)))
    (hy' : ∀ l, l ≠ Fin.last K → W.lowerEndpoint l ≤ (y' l : ℝ) ∧ (y' l : ℝ) ≤ W.upperEndpoint l) :
    ∃ W' : Face (K + 1) M, W'.dim = K + 1 ∧ y' ∈ W'.carrier ∧ ∀ l, l ≠ Fin.last K → W'.index l = W.index l := by
  obtain ⟨a, ha, ha1, ha2⟩ := exists_index_le_le (M := M) (y' (Fin.last K))
  have hfree := free_eq_univ_of_dim_eq hW
  refine ⟨⟨Finset.univ, Function.update W.index (Fin.last K) a, fun l _ => ?_, fun l => ?_⟩, by simp [dim],
    fun l => ⟨fun _ => ?_, fun h => absurd (Finset.mem_univ l) h⟩, fun l hl => by simp [hl]⟩
  · rcases eq_or_ne l (Fin.last K) with rfl | hl
    · simpa using ha
    · rw [Function.update_of_ne hl]; exact W.index_lt_of_mem_free l (by rw [hfree]; exact Finset.mem_univ l)
  · rcases eq_or_ne l (Fin.last K) with rfl | hl
    · simp; omega
    · rw [Function.update_of_ne hl]; exact W.index_le l
  · rcases eq_or_ne l (Fin.last K) with rfl | hl
    · simp only [lowerEndpoint, upperEndpoint, Function.update_self]; exact ⟨ha1, ha2⟩
    · have := hy' l hl
      simp only [lowerEndpoint, upperEndpoint, Function.update_of_ne hl] at this ⊢
      exact this

end CubicalGrid.Face

namespace HomotopyExcision

open CubicalGrid

variable {X : Type*} [TopologicalSpace X]

theorem exists_separating_graph {K : ℕ} {Sp Sq : Set (I^(Fin (K + 1)))} (hSp : IsClosed Sp)
    (hSq : IsClosed Sq) (hdisj : ∀ y ∈ Sp, ∀ y' ∈ Sq, Cube.init y ≠ Cube.init y')
    (hq1 : ∀ y ∈ Sq, ((y (Fin.last K) : I) : ℝ) < 1)
    (hqJ : ∀ y ∈ Sq, Cube.init y ∉ Cube.boundary (Fin K))
    (hp0 : ∀ y ∈ Sp, (0 : ℝ) < y (Fin.last K)) :
    ∃ φ : C(I^(Fin K), I), (∀ u ∈ Cube.boundary (Fin K), φ u = 0) ∧
      (∀ y ∈ Sq, ((y (Fin.last K) : I) : ℝ) < φ (Cube.init y)) ∧
      (∀ y ∈ Sp, ((φ (Cube.init y) : I) : ℝ) < y (Fin.last K)) := by
  have hcp : IsCompact Sp := hSp.isCompact
  have hcq : IsCompact Sq := hSq.isCompact
  set Kp := Cube.init '' Sp with hKp
  set Kq := Cube.init '' Sq with hKq
  have hKpc : IsClosed Kp := (hcp.image Cube.continuous_init).isClosed
  have hKqc : IsClosed Kq := (hcq.image Cube.continuous_init).isClosed
  have hF : IsClosed (Kp ∪ Cube.boundary (Fin K)) := hKpc.union (GraphPush.isClosed_cube_boundary K)
  have hdis : Disjoint (Kp ∪ Cube.boundary (Fin K)) Kq := by
    rw [Set.disjoint_iff]
    rintro u ⟨hu, ⟨y', hy', rfl⟩⟩
    rcases hu with ⟨y, hy, hyy⟩ | hu
    · exact hdisj y hy y' hy' hyy
    · exact hqJ y' hy' hu
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hF hKqc hdis
  set T : Set ℝ := insert 0 ((fun y : I^(Fin (K + 1)) => ((y (Fin.last K) : I) : ℝ)) '' Sq) with hT
  have hTc : IsCompact T := (hcq.image (by fun_prop)).insert 0
  obtain ⟨Mx, hMT, hM⟩ := hTc.exists_isGreatest ⟨0, Set.mem_insert _ _⟩
  have hM1 : Mx < 1 := by
    rcases hMT with h | ⟨y, hy, rfl⟩
    · rw [h]; exact one_pos
    · exact hq1 y hy
  have hM0 : 0 ≤ Mx := hM (Set.mem_insert _ _)
  set c : ℝ := (1 + Mx) / 2 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  have hcM : Mx < c := by rw [hc]; linarith
  refine ⟨⟨fun u => ⟨c * g u, ⟨mul_nonneg hc0 (hg01 u).1, mul_le_one₀ hc1 (hg01 u).1 (hg01 u).2⟩⟩,
    Continuous.subtype_mk (continuous_const.mul g.continuous) _⟩, ?_, ?_, ?_⟩
  · intro u hu
    apply Subtype.ext
    change c * g u = 0
    rw [hg0 (Or.inr hu)]; simp
  · intro y hy
    change ((y (Fin.last K) : I) : ℝ) < c * g (Cube.init y)
    rw [hg1 ⟨y, hy, rfl⟩]
    simp only [Pi.one_apply, mul_one]
    exact (hM (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)).trans_lt hcM
  · intro y hy
    change c * g (Cube.init y) < ((y (Fin.last K) : I) : ℝ)
    rw [hg0 (Or.inl ⟨y, hy, rfl⟩)]
    simpa using hp0 y hy

section

variable {A B : Set X} {m n : ℕ} (hAo : IsOpen A) (hBo : IsOpen B) (hAB : A ∪ B = Set.univ)
  (hA : PairConnectivity A (A ∩ B) m) (hB : PairConnectivity B (A ∩ B) n)

include hAo hBo hAB hA hB in
theorem exists_cube_deformation_into_first_set {K : ℕ} (hK : K + 1 ≤ m + n) (F : C(I^(Fin (K + 1)), X))
    (hFb : ∀ y : I^(Fin (K + 1)), y (Fin.last K) = 0 → F y ∈ B)
    (hFs : ∀ y ∈ CellLocalExcision.cubeSidesAndTop K, F y ∈ A) :
    ∃ (F₁ F₂ : C(I^(Fin (K + 1)), X)) (H : F.Homotopy F₁) (G : F₁.Homotopy F₂),
      (∀ (l : Fin (K + 1)) (v : I), ((v : ℝ) = 0 ∨ (v : ℝ) = 1) → (∀ y, y l = v → F y ∈ A) →
        ∀ t y, y l = v → H (t, y) ∈ A) ∧
      (∀ (l : Fin (K + 1)) (v : I), ((v : ℝ) = 0 ∨ (v : ℝ) = 1) → (∀ y, y l = v → F y ∈ B) →
        ∀ t y, y l = v → H (t, y) ∈ B) ∧
      (∀ S ⊆ A ∩ B, ∀ (l : Fin (K + 1)) (v : I), ((v : ℝ) = 0 ∨ (v : ℝ) = 1) → (∀ y, y l = v → F y ∈ S) →
        ∀ t y, y l = v → H (t, y) ∈ S) ∧
      (∀ t, ∀ y ∈ CellLocalExcision.cubeSidesAndTop K, G (t, y) = F₁ y) ∧
      (∀ t y, y (Fin.last K) = 0 → G (t, y) ∈ B) ∧
      (∀ y, F₂ y ∈ A) := by
  obtain ⟨M, hM, H, -, h0, hPA, hPB, hPS, hcoords⟩ := exists_deformation hAo hBo hAB hA hB F
  have hstays : ∀ (T : Set X),
      (∀ W : Face (K + 1) M, Set.MapsTo F W.carrier T → ∀ t, ∀ y ∈ W.carrier, H (t, y) ∈ T) →
      ∀ (l : Fin (K + 1)) (v : I), ((v : ℝ) = 0 ∨ (v : ℝ) = 1) → (∀ y, y l = v → F y ∈ T) →
        ∀ t y, y l = v → H (t, y) ∈ T := by
    intro T hP l v hv hF t y hy
    obtain ⟨W, hyW, hW⟩ := Face.exists_face_mem_coord_const (M := M) y l (by rw [hy]; exact hv)
    exact hP W (fun z hz => hF z (by rw [hW z hz, hy])) t y hyW
  let F₁ : C(I^(Fin (K + 1)), X) := ⟨fun y => H (1, y), H.continuous.comp (by fun_prop)⟩
  let Hh : F.Homotopy F₁ :=
    { toFun := H, continuous_toFun := H.continuous, map_zero_left := h0, map_one_left := fun _ => rfl }
  have F₁A_top : ∀ y : I^(Fin (K + 1)), y (Fin.last K) = 1 → F₁ y ∈ A := fun y hy =>
    hstays A hPA (Fin.last K) 1 (Or.inr rfl) (fun z hz => hFs z (Or.inl hz)) 1 y hy
  have F₁A_side : ∀ y : I^(Fin (K + 1)), Cube.init y ∈ Cube.boundary (Fin K) → F₁ y ∈ A := by
    rintro y ⟨j, hj⟩
    have hv : ((y (Fin.castSucc j) : I) : ℝ) = 0 ∨ ((y (Fin.castSucc j) : I) : ℝ) = 1 := by
      rcases hj with h | h
      · left; exact congrArg Subtype.val h
      · right; exact congrArg Subtype.val h
    refine hstays A hPA (Fin.castSucc j) (y (Fin.castSucc j)) hv (fun z hz => hFs z (Or.inr ⟨j, ?_⟩)) 1 y rfl
    rw [Cube.init_apply, hz]; exact hj
  have hF₁_mem_B_of_zero : ∀ y : I^(Fin (K + 1)), y (Fin.last K) = 0 → F₁ y ∈ B := fun y hy =>
    hstays B hPB (Fin.last K) 0 (Or.inl rfl) hFb 1 y hy
  set Sp : Set (I^(Fin (K + 1))) := {y | F₁ y ∉ B} with hSp_def
  set Sq : Set (I^(Fin (K + 1))) := {y | F₁ y ∉ A} with hSq_def
  have hSp : IsClosed Sp := hBo.isClosed_compl.preimage F₁.continuous
  have hSq : IsClosed Sq := hAo.isClosed_compl.preimage F₁.continuous
  have hdisj : ∀ y ∈ Sp, ∀ y' ∈ Sq, Cube.init y ≠ Cube.init y' := by
    intro y hy y' hy' heq
    obtain ⟨W, hW, hyW⟩ := Face.exists_dim_eq_and_mem_carrier (M := M) y
    have hfree := Face.free_eq_univ_of_dim_eq hW
    have hy'r : ∀ l, l ≠ Fin.last K → W.lowerEndpoint l ≤ (y' l : ℝ) ∧ (y' l : ℝ) ≤ W.upperEndpoint l := by
      intro l hl
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hl
      have e : y' (Fin.castSucc j) = y (Fin.castSucc j) := by
        have := congrFun heq j; simp only [Cube.init_apply] at this; exact this.symm
      rw [e]; exact (hyW _).1 (by rw [hfree]; exact Finset.mem_univ _)
    obtain ⟨W', hW', hy'W', hidx⟩ := Face.exists_fullDim_face_mem_of_same_column W hW y' hy'r
    have hS : m + 1 ≤ (W.smallCoords y).card := ((hcoords W y hyW).1 hy).2
    have hT : n + 1 ≤ (W'.largeCoords y').card := ((hcoords W' y' hy'W').2 hy').2
    refine CubeRadialPush.false_of_inter_subset_singleton_last hK _ _ hS hT fun l hl => ?_
    rw [Finset.mem_inter] at hl
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    have h1 : ((y (Fin.castSucc j) : I) : ℝ) < W.midpoint (Fin.castSucc j) := (Finset.mem_filter.mp hl.1).2
    have h2 : W'.midpoint (Fin.castSucc j) < ((y' (Fin.castSucc j) : I) : ℝ) := (Finset.mem_filter.mp hl.2).2
    have e : y' (Fin.castSucc j) = y (Fin.castSucc j) := by
      have := congrFun heq j; simp only [Cube.init_apply] at this; exact this.symm
    have hmid : W'.midpoint (Fin.castSucc j) = W.midpoint (Fin.castSucc j) := by
      simp only [Face.midpoint, hidx _ hne]
    rw [e, hmid] at h2
    exact lt_asymm h1 h2
  have hq1 : ∀ y ∈ Sq, ((y (Fin.last K) : I) : ℝ) < 1 := by
    intro y hy
    by_contra h
    have : y (Fin.last K) = 1 := Subtype.ext (le_antisymm (y (Fin.last K)).2.2 (not_lt.mp h))
    exact hy (F₁A_top y this)
  have hqJ : ∀ y ∈ Sq, Cube.init y ∉ Cube.boundary (Fin K) := fun y hy h => hy (F₁A_side y h)
  have hp0 : ∀ y ∈ Sp, (0 : ℝ) < y (Fin.last K) := by
    intro y hy
    by_contra h
    have : y (Fin.last K) = 0 := Subtype.ext (le_antisymm (not_lt.mp h) (y (Fin.last K)).2.1)
    exact hy (hF₁_mem_B_of_zero y this)
  obtain ⟨φ, hφJ, hφq, hφp⟩ := exists_separating_graph hSp hSq hdisj hq1 hqJ hp0
  let Gm : C(I × I^(Fin (K + 1)), X) := F₁.comp (GraphPush.graphPush φ)
  let F₂ : C(I^(Fin (K + 1)), X) := ⟨fun y => Gm (1, y), Gm.continuous.comp (by fun_prop)⟩
  let Gh : F₁.Homotopy F₂ :=
    { toFun := Gm, continuous_toFun := Gm.continuous,
      map_zero_left := fun y => by
        change F₁ (GraphPush.graphPush φ (0, y)) = F₁ y; rw [GraphPush.graphPush_zero]
      map_one_left := fun _ => rfl }
  refine ⟨F₁, F₂, Hh, Gh, hstays A hPA, hstays B hPB, fun S hS => hstays S (hPS S hS), ?_, ?_, ?_⟩
  · intro t y hy
    change F₁ (GraphPush.graphPush φ (t, y)) = F₁ y
    rw [GraphPush.graphPush_of_last_eq_one_or_mem_boundary φ hφJ hy]
  · intro t y hy
    by_contra h
    have h1 := hφp _ (show GraphPush.graphPush φ (t, y) ∈ Sp from h)
    rw [GraphPush.init_graphPush, GraphPush.graphPush_apply_last, hy, GraphPush.interpolateToOne_zero_right] at h1
    exact lt_irrefl _ (h1.trans_le (GraphPush.intervalMul_le_right _ _))
  · intro y
    by_contra h
    have h1 := hφq _ (show GraphPush.graphPush φ (1, y) ∈ Sq from h)
    rw [GraphPush.init_graphPush] at h1
    have h2 := GraphPush.intervalMul_le_graphPush_last φ 1 y
    rw [GraphPush.intervalMul_one_left] at h2
    exact lt_irrefl _ (h1.trans_le h2)

end

section

variable {A B : Set X} {m n : ℕ} (hAo : IsOpen A) (hBo : IsOpen B) (hAB : A ∪ B = Set.univ)
  (hA : PairConnectivity A (A ∩ B) m) (hB : PairConnectivity B (A ∩ B) n) {x₀ : X} (hx₀A : x₀ ∈ A) (hx₀B : x₀ ∈ B)

abbrev subsetInclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma mapsTo_subsetInclusion (A B : Set X) : Set.MapsTo (subsetInclusion A) (Subtype.val ⁻¹' (A ∩ B) : Set A) B := fun _ h => h.2

def inclusionMap (hx₀A : x₀ ∈ A) (hx₀B : x₀ ∈ B) (N : ℕ) :
    RelativeHomotopyGroup N A (Subtype.val ⁻¹' (A ∩ B)) ⟨x₀, hx₀A⟩ ⟨hx₀A, hx₀B⟩ → RelativeHomotopyGroup N X B x₀ hx₀B :=
  RelativeHomotopyGroup.map (n := N) (hx := (⟨hx₀A, hx₀B⟩ : (⟨x₀, hx₀A⟩ : A) ∈ (Subtype.val ⁻¹' (A ∩ B) : Set A)))
    (x := (⟨x₀, hx₀A⟩ : A)) (subsetInclusion A) (mapsTo_subsetInclusion A B)

lemma inclusionMap_mk (N : ℕ) (g : RelativeGenLoop N A (Subtype.val ⁻¹' (A ∩ B)) ⟨x₀, hx₀A⟩) :
    inclusionMap hx₀A hx₀B N (RelativeHomotopyGroup.mk g) = RelativeHomotopyGroup.mk (RelativeGenLoop.map g (subsetInclusion A) (mapsTo_subsetInclusion A B)) :=
  RelativeHomotopyGroup.map_mk _ _ _

lemma insertPenultimateCoord_castSucc_castSucc {i' : ℕ} (s : I) (y : I^(Fin (i' + 1))) (j : Fin i') :
    ExcisionComparison.insertPenultimateCoord i' (s, y) j.castSucc.castSucc = y j.castSucc := by
  rw [ExcisionComparison.insertPenultimateCoord_apply, Cube.snoc_castSucc, Cube.snoc_castSucc, Cube.init_apply]

include hAo hBo hAB hA hB in
theorem injective_inclusionMap {N : ℕ} (hN : N + 2 ≤ m + n) : Function.Injective (inclusionMap hx₀A hx₀B N) := by
  intro a a' haa'
  obtain ⟨f₀, rfl⟩ := RelativeHomotopyGroup.mk_surjective a
  obtain ⟨f₁, rfl⟩ := RelativeHomotopyGroup.mk_surjective a'
  rw [inclusionMap_mk, inclusionMap_mk] at haa'
  obtain ⟨Φ⟩ := RelativeHomotopyGroup.mk_eq_mk_iff.mp haa'
  have hΦB : ∀ s y, y (Fin.last N) = 0 → Φ (s, y) ∈ B := fun s y hy => (Φ.prop s).1 y hy
  have hΦJ : ∀ s y, (y (Fin.last N) = 1 ∨ Cube.init y ∈ Cube.boundary (Fin N)) → Φ (s, y) = x₀ :=
    fun s y hy => (Φ.prop s).2 y hy
  have hΦ0 : ∀ y, Φ (0, y) = (f₀ y : X) := fun y => Φ.apply_zero y
  have hΦ1 : ∀ y, Φ (1, y) = (f₁ y : X) := fun y => Φ.apply_one y
  let F : C(I^(Fin (N + 2)), X) := ExcisionComparison.homotopyOfPenultimateCoord (Φ : C(I × I^(Fin (N + 1)), X))
  have hFΦ : ∀ s y, F (ExcisionComparison.insertPenultimateCoord N (s, y)) = Φ (s, y) :=
    fun s y => ExcisionComparison.homotopyOfPenultimateCoord_insertPenultimateCoord _ s y
  have hF_eq : ∀ w : I^(Fin (N + 2)), F w =
      Φ (Cube.init w (Fin.last N), Cube.snoc (Cube.init (Cube.init w)) (w (Fin.last (N + 1)))) :=
    fun w => rfl
  have hFb : ∀ w : I^(Fin (N + 2)), w (Fin.last (N + 1)) = 0 → F w ∈ B := by
    intro w hw
    rw [hF_eq]
    exact hΦB _ _ (by rw [Cube.snoc_last]; exact hw)
  have hFtop : ∀ w : I^(Fin (N + 2)), w (Fin.last (N + 1)) = 1 → F w = x₀ := by
    intro w hw
    rw [hF_eq]
    exact hΦJ _ _ (Or.inl (by rw [Cube.snoc_last]; exact hw))
  have hFside : ∀ (w : I^(Fin (N + 2))) (j : Fin N),
      (w j.castSucc.castSucc = 0 ∨ w j.castSucc.castSucc = 1) → F w = x₀ := by
    intro w j hw
    rw [hF_eq]
    refine hΦJ _ _ (Or.inr ⟨j, ?_⟩)
    rw [Cube.init_snoc, Cube.init_apply, Cube.init_apply]; exact hw
  have hFA_s : ∀ w : I^(Fin (N + 2)), (w (Fin.last N).castSucc = 0 ∨ w (Fin.last N).castSucc = 1) → F w ∈ A := by
    intro w hw
    rw [hF_eq]
    rcases hw with h | h
    · rw [show Cube.init w (Fin.last N) = 0 from h, hΦ0]; exact (f₀ _).2
    · rw [show Cube.init w (Fin.last N) = 1 from h, hΦ1]; exact (f₁ _).2
  have hFs : ∀ w ∈ CellLocalExcision.cubeSidesAndTop (N + 1), F w ∈ A := by
    intro w hw
    rcases hw with hw | hw
    · rw [hFtop w hw]; exact hx₀A
    · rcases (Cube.mem_boundary_succ_iff _).mp hw with h | ⟨j, hj⟩
      · exact hFA_s w h
      · rw [hFside w j hj]; exact hx₀A
  obtain ⟨F₁, F₂, H, G, hHA, hH_mem_B, hHS, hGs, hGb, hF₂A⟩ := exists_cube_deformation_into_first_set hAo hBo hAB hA hB hN F hFb hFs
  have hS : ({x₀} : Set X) ⊆ A ∩ B := Set.singleton_subset_iff.mpr ⟨hx₀A, hx₀B⟩
  have hHbot : ∀ t s y, y (Fin.last N) = 0 → H (t, ExcisionComparison.insertPenultimateCoord N (s, y)) ∈ B :=
    fun t s y hy => hH_mem_B (Fin.last (N + 1)) 0 (Or.inl rfl) hFb t _ (by rw [ExcisionComparison.insertPenultimateCoord_apply_last]; exact hy)
  have hHx : ∀ t s y, (y (Fin.last N) = 1 ∨ Cube.init y ∈ Cube.boundary (Fin N)) →
      H (t, ExcisionComparison.insertPenultimateCoord N (s, y)) = x₀ := by
    intro t s y hy
    rcases hy with hy | ⟨j, hj⟩
    · exact hHS {x₀} hS (Fin.last (N + 1)) 1 (Or.inr rfl) (fun w hw => hFtop w hw) t _
        (by rw [ExcisionComparison.insertPenultimateCoord_apply_last]; exact hy)
    · have hv : ((y j.castSucc : I) : ℝ) = 0 ∨ ((y j.castSucc : I) : ℝ) = 1 := by
        rcases hj with h | h
        · left; exact congrArg Subtype.val h
        · right; exact congrArg Subtype.val h
      refine hHS {x₀} hS j.castSucc.castSucc (y j.castSucc) hv (fun w hw => hFside w j ?_) t _
        (insertPenultimateCoord_castSucc_castSucc s y j)
      rw [hw]; exact hj
  have hHA_s : ∀ t (s : I) y, (s = 0 ∨ s = 1) → H (t, ExcisionComparison.insertPenultimateCoord N (s, y)) ∈ A := by
    intro t s y hs
    have hv : ((s : I) : ℝ) = 0 ∨ ((s : I) : ℝ) = 1 := by
      rcases hs with h | h
      · left; rw [h]; rfl
      · right; rw [h]; rfl
    refine hHA (Fin.last N).castSucc s hv (fun w hw => hFA_s w ?_) t _ (ExcisionComparison.insertPenultimateCoord_apply_castSucc_last s y)
    rw [hw]; exact hs
  have hF₁ : ∀ w, H (1, w) = F₁ w := fun w => H.apply_one w
  have hF₂ : ∀ w, G (1, w) = F₂ w := fun w => G.apply_one w
  have step : ∀ (s : I), (s = 0 ∨ s = 1) → ∀ (f : RelativeGenLoop N A (Subtype.val ⁻¹' (A ∩ B)) ⟨x₀, hx₀A⟩),
      (∀ y, F (ExcisionComparison.insertPenultimateCoord N (s, y)) = (f y : X)) →
      ∃ g : RelativeGenLoop N A (Subtype.val ⁻¹' (A ∩ B)) ⟨x₀, hx₀A⟩,
        (∀ y, (g y : X) = F₁ (ExcisionComparison.insertPenultimateCoord N (s, y))) ∧
        (RelativeHomotopyGroup.mk f : RelativeHomotopyGroup N A (Subtype.val ⁻¹' (A ∩ B)) ⟨x₀, hx₀A⟩ ⟨hx₀A, hx₀B⟩) =
          RelativeHomotopyGroup.mk g := by
    intro s hs f hf
    let g : RelativeGenLoop N A (Subtype.val ⁻¹' (A ∩ B)) ⟨x₀, hx₀A⟩ :=
      ⟨⟨fun y => ⟨F₁ (ExcisionComparison.insertPenultimateCoord N (s, y)), by rw [← hF₁]; exact hHA_s 1 s y hs⟩,
          (F₁.continuous.comp ((ExcisionComparison.insertPenultimateCoord N).continuous.comp
            (continuous_const.prodMk continuous_id))).subtype_mk
              (fun y => by
                show F₁ (ExcisionComparison.insertPenultimateCoord N (s, y)) ∈ A
                rw [← hF₁]; exact hHA_s 1 s y hs)⟩,
        fun y hy => ⟨by change F₁ _ ∈ A; rw [← hF₁]; exact hHA_s 1 s y hs,
          by change F₁ _ ∈ B; rw [← hF₁]; exact hHbot 1 s y hy⟩,
        fun y hy => Subtype.ext (by change F₁ _ = x₀; rw [← hF₁]; exact hHx 1 s y hy)⟩
    refine ⟨g, fun y => rfl, RelativeHomotopyGroup.sound ⟨?_⟩⟩
    exact
      { toFun := fun z => ⟨H (z.1, ExcisionComparison.insertPenultimateCoord N (s, z.2)), hHA_s z.1 s z.2 hs⟩
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          ((ExcisionComparison.insertPenultimateCoord N).continuous.comp (continuous_const.prodMk continuous_snd)))).subtype_mk
            (fun z => hHA_s z.1 s z.2 hs)
        map_zero_left := fun y => Subtype.ext (by
          change H (0, ExcisionComparison.insertPenultimateCoord N (s, y)) = (f y : X)
          rw [H.apply_zero, hf])
        map_one_left := fun y => Subtype.ext (by
          change H (1, ExcisionComparison.insertPenultimateCoord N (s, y)) = F₁ (ExcisionComparison.insertPenultimateCoord N (s, y))
          rw [H.apply_one])
        prop' := fun t => ⟨fun y hy => ⟨hHA_s t s y hs, hHbot t s y hy⟩,
          fun y hy => Subtype.ext (hHx t s y hy)⟩ }
  have hF0 : ∀ y, F (ExcisionComparison.insertPenultimateCoord N (0, y)) = (f₀ y : X) := fun y => by rw [hFΦ, hΦ0]
  have hF1 : ∀ y, F (ExcisionComparison.insertPenultimateCoord N (1, y)) = (f₁ y : X) := fun y => by rw [hFΦ, hΦ1]
  obtain ⟨g₀, hg₀, e₀⟩ := step 0 (Or.inl rfl) f₀ hF0
  obtain ⟨g₁, hg₁, e₁⟩ := step 1 (Or.inr rfl) f₁ hF1
  rw [e₀, e₁]
  have hF₂x : ∀ s y, (y (Fin.last N) = 1 ∨ Cube.init y ∈ Cube.boundary (Fin N)) →
      F₂ (ExcisionComparison.insertPenultimateCoord N (s, y)) = x₀ := by
    intro s y hy
    rw [← hF₂, hGs 1 _ (ExcisionComparison.insertPenultimateCoord_mem_cubeSidesAndTop_of_mem s hy), ← hF₁]
    exact hHx 1 s y hy
  have hF₂B : ∀ s y, y (Fin.last N) = 0 → F₂ (ExcisionComparison.insertPenultimateCoord N (s, y)) ∈ B := by
    intro s y hy
    rw [← hF₂]; exact hGb 1 _ (by rw [ExcisionComparison.insertPenultimateCoord_apply_last]; exact hy)
  have hF₂0 : ∀ y, F₂ (ExcisionComparison.insertPenultimateCoord N (0, y)) = F₁ (ExcisionComparison.insertPenultimateCoord N (0, y)) :=
    fun y => by rw [← hF₂, hGs 1 _ (ExcisionComparison.insertPenultimateCoord_zero_mem_cubeSidesAndTop y)]
  have hF₂1 : ∀ y, F₂ (ExcisionComparison.insertPenultimateCoord N (1, y)) = F₁ (ExcisionComparison.insertPenultimateCoord N (1, y)) :=
    fun y => by rw [← hF₂, hGs 1 _ (ExcisionComparison.insertPenultimateCoord_one_mem_cubeSidesAndTop y)]
  apply RelativeHomotopyGroup.sound
  refine ⟨{ toFun := fun z => ⟨F₂ (ExcisionComparison.insertPenultimateCoord N z), hF₂A _⟩
            continuous_toFun := (F₂.continuous.comp (ExcisionComparison.insertPenultimateCoord N).continuous).subtype_mk
              (fun z => hF₂A _)
            map_zero_left := fun y => Subtype.ext (by
              change F₂ (ExcisionComparison.insertPenultimateCoord N (0, y)) = ((g₀ y : A) : X)
              rw [hF₂0, hg₀])
            map_one_left := fun y => Subtype.ext (by
              change F₂ (ExcisionComparison.insertPenultimateCoord N (1, y)) = ((g₁ y : A) : X)
              rw [hF₂1, hg₁])
            prop' := fun s => ⟨fun y hy => ⟨hF₂A _, hF₂B s y hy⟩, fun y hy => Subtype.ext (hF₂x s y hy)⟩ }⟩

end

end HomotopyExcision

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
