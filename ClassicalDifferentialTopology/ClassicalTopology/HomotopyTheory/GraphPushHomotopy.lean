import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyGroup
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace GraphPush

variable {i' : ℕ}

def intervalMul (s a : I) : I := ⟨(s : ℝ) * a, unitInterval.mul_mem s.2 a.2⟩

@[simp] lemma coe_intervalMul (s a : I) : (intervalMul s a : ℝ) = s * a := rfl
@[simp] lemma intervalMul_zero_left (a : I) : intervalMul 0 a = 0 := Subtype.ext (by simp)
@[simp] lemma intervalMul_zero_right (s : I) : intervalMul s 0 = 0 := Subtype.ext (by simp)
@[simp] lemma intervalMul_one_left (a : I) : intervalMul 1 a = a := Subtype.ext (by simp)
lemma intervalMul_le_right (s a : I) : (intervalMul s a : ℝ) ≤ a := by
  rw [coe_intervalMul]; exact mul_le_of_le_one_left a.2.1 s.2.2
lemma continuous_intervalMul : Continuous fun p : I × I => intervalMul p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

def interpolateToOne (a t : I) : I :=
  ⟨(a : ℝ) + (t : ℝ) * (1 - a), by
    constructor
    · nlinarith [a.2.1, a.2.2, t.2.1, t.2.2]
    · nlinarith [a.2.1, a.2.2, t.2.1, t.2.2]⟩

@[simp] lemma coe_interpolateToOne (a t : I) : (interpolateToOne a t : ℝ) = a + t * (1 - a) := rfl

lemma continuous_interpolateToOne : Continuous fun p : I × I => interpolateToOne p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

lemma le_interpolateToOne (a t : I) : (a : ℝ) ≤ interpolateToOne a t := by
  rw [coe_interpolateToOne]; nlinarith [a.2.2, t.2.1]

@[simp] lemma interpolateToOne_zero_left (t : I) : interpolateToOne 0 t = t := Subtype.ext (by simp)

@[simp] lemma interpolateToOne_one_right (a : I) : interpolateToOne a 1 = 1 := Subtype.ext (by simp)

lemma interpolateToOne_zero_right (a : I) : interpolateToOne a 0 = a := Subtype.ext (by simp)

def graphPush (φ : C(I^(Fin i'), I)) : C(I × I^(Fin (i' + 1)), I^(Fin (i' + 1))) where
  toFun p := Cube.snoc (Cube.init p.2) (interpolateToOne (intervalMul p.1 (φ (Cube.init p.2))) (p.2 (Fin.last i')))
  continuous_toFun := by
    have h1 : Continuous fun p : I × I^(Fin (i' + 1)) => Cube.init p.2 :=
      Cube.continuous_init.comp continuous_snd
    have h2 : Continuous fun p : I × I^(Fin (i' + 1)) => interpolateToOne (intervalMul p.1 (φ (Cube.init p.2))) (p.2 (Fin.last i')) :=
      continuous_interpolateToOne.comp ((continuous_intervalMul.comp (continuous_fst.prodMk (φ.continuous.comp h1))).prodMk
        ((continuous_apply (Fin.last i')).comp continuous_snd))
    exact (Cube.continuous_snoc (n := i')).comp (h1.prodMk h2)

variable (φ : C(I^(Fin i'), I))

lemma graphPush_apply (s : I) (y : I^(Fin (i' + 1))) :
    graphPush φ (s, y) = Cube.snoc (Cube.init y) (interpolateToOne (intervalMul s (φ (Cube.init y))) (y (Fin.last i'))) := rfl

@[simp] lemma init_graphPush (s : I) (y : I^(Fin (i' + 1))) : Cube.init (graphPush φ (s, y)) = Cube.init y := by
  rw [graphPush_apply]; exact Fin.init_snoc _ _

@[simp] lemma graphPush_apply_last (s : I) (y : I^(Fin (i' + 1))) :
    graphPush φ (s, y) (Fin.last i') = interpolateToOne (intervalMul s (φ (Cube.init y))) (y (Fin.last i')) := by
  rw [graphPush_apply]; exact Fin.snoc_last _ _

lemma graphPush_zero (y : I^(Fin (i' + 1))) : graphPush φ (0, y) = y := by
  rw [graphPush_apply, intervalMul_zero_left, interpolateToOne_zero_left]; exact Fin.snoc_init_self _

lemma graphPush_of_apply_init_eq_zero {s : I} {y : I^(Fin (i' + 1))} (h : φ (Cube.init y) = 0) :
    graphPush φ (s, y) = y := by
  rw [graphPush_apply, h, intervalMul_zero_right, interpolateToOne_zero_left]; exact Fin.snoc_init_self _

lemma graphPush_of_last_eq_one {s : I} {y : I^(Fin (i' + 1))} (h : y (Fin.last i') = 1) :
    graphPush φ (s, y) = y := by
  rw [graphPush_apply, h, interpolateToOne_one_right, ← h]; exact Fin.snoc_init_self _

lemma intervalMul_le_graphPush_last (s : I) (y : I^(Fin (i' + 1))) :
    ((intervalMul s (φ (Cube.init y)) : I) : ℝ) ≤ graphPush φ (s, y) (Fin.last i') := by
  rw [graphPush_apply_last]; exact le_interpolateToOne _ _

section

variable {X : Type*} [TopologicalSpace X] {B : Set X} {x : X} (f : RelativeGenLoop i' X B x)
  (hφ : ∀ u ∈ Cube.boundary (Fin i'), φ u = 0) {p q : X}
  (hq : ∀ y, f y = q → ((y (Fin.last i') : I) : ℝ) < φ (Cube.init y))
  (hp : ∀ y, f y = p → ((φ (Cube.init y) : I) : ℝ) < y (Fin.last i'))
  (hB : p ∉ B)

def graphPushHomotopy : C(I × I^(Fin (i' + 1)), X) := (f : C(I^(Fin (i' + 1)), X)).comp (graphPush φ)

lemma graphPushHomotopy_apply (s : I) (y : I^(Fin (i' + 1))) :
    graphPushHomotopy φ f (s, y) = f (graphPush φ (s, y)) := rfl

include hφ in
lemma graphPush_of_last_eq_one_or_mem_boundary {s : I} {y : I^(Fin (i' + 1))}
    (hy : y (Fin.last i') = 1 ∨ Cube.init y ∈ Cube.boundary (Fin i')) : graphPush φ (s, y) = y := by
  rcases hy with h | h
  · exact graphPush_of_last_eq_one φ h
  · exact graphPush_of_apply_init_eq_zero φ (hφ _ h)

include hp in
lemma graphPushHomotopy_ne_of_last_eq_zero (s : I) {y : I^(Fin (i' + 1))} (hy : y (Fin.last i') = 0) :
    graphPushHomotopy φ f (s, y) ≠ p := by
  intro h
  have h1 := hp _ h
  rw [init_graphPush, graphPush_apply_last, hy, interpolateToOne_zero_right] at h1
  have h2 : ((intervalMul s (φ (Cube.init y)) : I) : ℝ) ≤ φ (Cube.init y) := intervalMul_le_right _ _
  exact lt_irrefl _ (h1.trans_le h2)

include hq in
lemma graphPushHomotopy_one_ne (y : I^(Fin (i' + 1))) : graphPushHomotopy φ f (1, y) ≠ q := by
  intro h
  have h1 := hq _ h
  rw [init_graphPush] at h1
  have h2 := intervalMul_le_graphPush_last φ 1 y
  rw [intervalMul_one_left] at h2
  exact lt_irrefl _ (h1.trans_le h2 |>.trans_le le_rfl)

def toComplLoop (hB : p ∉ B) : RelativeGenLoop i' X ({p}ᶜ) x :=
  ⟨f, fun y hy => by
      intro h; rw [Set.mem_singleton_iff] at h; exact hB (h ▸ RelativeGenLoop.apply_mem_of_eq_zero f hy),
    fun y hy => f.2.2 y hy⟩

def graphPushedLoop : RelativeGenLoop i' X ({p}ᶜ) x :=
  ⟨⟨fun y => graphPushHomotopy φ f (1, y), (graphPushHomotopy φ f).continuous.comp (by fun_prop)⟩,
    fun y hy => graphPushHomotopy_ne_of_last_eq_zero φ f hp 1 hy,
    fun y hy => by
      change f (graphPush φ (1, y)) = x
      rw [graphPush_of_last_eq_one_or_mem_boundary φ hφ hy]; exact f.2.2 y hy⟩

lemma graphPushedLoop_apply (y : I^(Fin (i' + 1))) : (graphPushedLoop φ f hφ hp : C(I^(Fin (i' + 1)), X)) y = f (graphPush φ (1, y)) := rfl

include hq in
lemma graphPushedLoop_apply_ne_q (y : I^(Fin (i' + 1))) : (graphPushedLoop φ f hφ hp : C(I^(Fin (i' + 1)), X)) y ≠ q :=
  graphPushHomotopy_one_ne φ f hq y

lemma graphPushedLoop_apply_ne_p_of_last_eq_zero {y : I^(Fin (i' + 1))} (hy : y (Fin.last i') = 0) :
    (graphPushedLoop φ f hφ hp : C(I^(Fin (i' + 1)), X)) y ≠ p :=
  graphPushHomotopy_ne_of_last_eq_zero φ f hp 1 hy

theorem homotopic_toComplLoop_graphPushedLoop : RelativeGenLoop.Homotopic (toComplLoop f hB) (graphPushedLoop φ f hφ hp) := by
  refine ⟨{ toFun := graphPushHomotopy φ f
            continuous_toFun := (graphPushHomotopy φ f).continuous
            map_zero_left := fun y => by
              change f (graphPush φ (0, y)) = f y; rw [graphPush_zero]
            map_one_left := fun y => rfl
            prop' := fun s => ⟨fun y hy => ?_, fun y hy => ?_⟩ }⟩
  · exact graphPushHomotopy_ne_of_last_eq_zero φ f hp s hy
  · change f (graphPush φ (s, y)) = x
    rw [graphPush_of_last_eq_one_or_mem_boundary φ hφ hy]; exact f.2.2 y hy

end

section

lemma isClosed_cube_boundary (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have : Cube.boundary (Fin n) = ⋃ l : Fin n, ({y : I^(Fin n) | y l = 0} ∪ {y | y l = 1}) := by
    ext y; simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun l =>
    (isClosed_eq (continuous_apply l) continuous_const).union (isClosed_eq (continuous_apply l) continuous_const)

variable {X : Type*} [TopologicalSpace X] [T1Space X] (f : C(I^(Fin (i' + 1)), X)) {p q : X}

theorem exists_separating_graph
    (hdisj : ∀ y y', f y = p → f y' = q → Cube.init y ≠ Cube.init y')
    (hq1 : ∀ y, f y = q → ((y (Fin.last i') : I) : ℝ) < 1)
    (hqJ : ∀ y, f y = q → Cube.init y ∉ Cube.boundary (Fin i'))
    (hp0 : ∀ y, f y = p → (0 : ℝ) < y (Fin.last i')) :
    ∃ φ : C(I^(Fin i'), I), (∀ u ∈ Cube.boundary (Fin i'), φ u = 0) ∧
      (∀ y, f y = q → ((y (Fin.last i') : I) : ℝ) < φ (Cube.init y)) ∧
      (∀ y, f y = p → ((φ (Cube.init y) : I) : ℝ) < y (Fin.last i')) := by
  have hcp : IsCompact (f ⁻¹' {p}) := (isClosed_singleton.preimage f.continuous).isCompact
  have hcq : IsCompact (f ⁻¹' {q}) := (isClosed_singleton.preimage f.continuous).isCompact
  set Kp := Cube.init '' (f ⁻¹' {p}) with hKp
  set Kq := Cube.init '' (f ⁻¹' {q}) with hKq
  have hKpc : IsClosed Kp := (hcp.image Cube.continuous_init).isClosed
  have hKqc : IsClosed Kq := (hcq.image Cube.continuous_init).isClosed
  have hF : IsClosed (Kp ∪ Cube.boundary (Fin i')) := hKpc.union (isClosed_cube_boundary i')
  have hdis : Disjoint (Kp ∪ Cube.boundary (Fin i')) Kq := by
    rw [Set.disjoint_iff]
    rintro u ⟨hu, ⟨y', hy', rfl⟩⟩
    rcases hu with ⟨y, hy, hyy⟩ | hu
    · exact hdisj y y' hy hy' hyy
    · exact hqJ y' hy' hu
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hF hKqc hdis
  set T : Set ℝ := insert 0 ((fun y : I^(Fin (i' + 1)) => ((y (Fin.last i') : I) : ℝ)) '' (f ⁻¹' {q})) with hT
  have hTc : IsCompact T := (hcq.image (by fun_prop)).insert 0
  have hTne : T.Nonempty := ⟨0, Set.mem_insert _ _⟩
  obtain ⟨M, hMT, hM⟩ := hTc.exists_isGreatest hTne
  have hM1 : M < 1 := by
    rcases hMT with h | ⟨y, hy, rfl⟩
    · rw [h]; exact one_pos
    · exact hq1 y hy
  have hM0 : 0 ≤ M := hM (Set.mem_insert _ _)
  set c : ℝ := (1 + M) / 2 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  have hcM : M < c := by rw [hc]; linarith
  refine ⟨⟨fun u => ⟨c * g u, ⟨mul_nonneg hc0 (hg01 u).1, mul_le_one₀ hc1 (hg01 u).1 (hg01 u).2⟩⟩,
    Continuous.subtype_mk (continuous_const.mul g.continuous) _⟩, ?_, ?_, ?_⟩
  · intro u hu
    apply Subtype.ext
    change c * g u = 0
    rw [hg0 (Or.inr hu)]; simp
  · intro y hy
    change ((y (Fin.last i') : I) : ℝ) < c * g (Cube.init y)
    rw [hg1 ⟨y, hy, rfl⟩]
    simp only [Pi.one_apply, mul_one]
    exact (hM (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)).trans_lt hcM
  · intro y hy
    change c * g (Cube.init y) < ((y (Fin.last i') : I) : ℝ)
    rw [hg0 (Or.inl ⟨y, hy, rfl⟩)]
    simpa using hp0 y hy

end

end GraphPush

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
