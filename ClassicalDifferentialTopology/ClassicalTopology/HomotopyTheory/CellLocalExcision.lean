import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.GraphPushHomotopy
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ProperAffineSubspaces
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.PiecewiseLinearCubeInterpolation
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.PiecewiseAffineApproximation

noncomputable section

open Set Topology Metric
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

def PiecewiseAffineApproximation (X : Type*) [TopologicalSpace X] (k i : ℕ) : Prop :=
  ∀ (e : Set X) (_ : IsOpen e) (χ : e ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)
    (f : C(I^(Fin i), X)),
    ∃ (f₁ : C(I^(Fin i), X)) (H : f.HomotopyRel f₁ {x | f x ∉ e}),
      (∀ t x, f x ∈ e → H (t, x) ∈ e) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ (c : Fin i → ℤ) (τ : Fin (Fintype.card (Fin i)) ≃ Fin i),
        ∃ (L : (Fin i → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) (e₀ : EuclideanSpace ℝ (Fin k)),
          ∀ (x : I^(Fin i)) (hx : f₁ x ∈ e), ((N : ℝ) • cubeCoords x) ∈ CubeTriangulation.cubeletSimplex c τ →
            cellNorm e χ (f₁ x) ≤ 1 / 16 → (χ ⟨f₁ x, hx⟩ : EuclideanSpace ℝ (Fin k)) = L (cubeCoords x) + e₀

theorem piecewiseAffineApproximation (X : Type*) [TopologicalSpace X] [T2Space X] (k i : ℕ) : PiecewiseAffineApproximation X k i :=
  fun _ he χ f => exists_homotopyRel_piecewiseAffine he χ f

structure DisjointOpenCellPair (X : Type*) [TopologicalSpace X] (m n : ℕ) where
  firstCell : Set X
  secondCell : Set X
  isOpen_firstCell : IsOpen firstCell
  isOpen_secondCell : IsOpen secondCell
  disjoint_firstCell_secondCell : Disjoint firstCell secondCell
  firstChart : firstCell ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  secondChart : secondCell ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

namespace CellLocalExcision

variable {X : Type*} [TopologicalSpace X] {m n i' : ℕ} (T : DisjointOpenCellPair X m n)
  {B : Set X} {x : X}

lemma mem_relativeGenLoop_of_cellLocal_homotopyRel {e : Set X} (heB : Disjoint e B ∨ e ⊆ B) (hxe : x ∉ e)
    (f : RelativeGenLoop i' X B x) {f₁ : C(I^(Fin (i' + 1)), X)}
    (H : (f : C(I^(Fin (i' + 1)), X)).HomotopyRel f₁ {y | f y ∉ e})
    (hH : ∀ t y, f y ∈ e → H (t, y) ∈ e) (t : I) :
    (⟨fun y => H (t, y), H.continuous.comp (by fun_prop)⟩ : C(I^(Fin (i' + 1)), X)) ∈
      RelativeGenLoop i' X B x := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hfy : f y ∈ B := RelativeGenLoop.apply_mem_of_eq_zero f hy
    change H (t, y) ∈ B
    by_cases hye : f y ∈ e
    · rcases heB with h | h
      · exact absurd hfy (Set.disjoint_left.mp h hye)
      · exact h (hH t y hye)
    · rw [H.eq_fst t (show y ∈ {y | f y ∉ e} from hye)]; exact hfy
  · have hfy : f y = x := f.2.2 y hy
    change H (t, y) = x
    rw [H.eq_fst t (show y ∈ {y | f y ∉ e} by rw [Set.mem_setOf_eq, hfy]; exact hxe)]; exact hfy

def relativeGenLoopAtTime {e : Set X} (heB : Disjoint e B ∨ e ⊆ B) (hxe : x ∉ e)
    (f : RelativeGenLoop i' X B x) {f₁ : C(I^(Fin (i' + 1)), X)}
    (H : (f : C(I^(Fin (i' + 1)), X)).HomotopyRel f₁ {y | f y ∉ e})
    (hH : ∀ t y, f y ∈ e → H (t, y) ∈ e) (t : I) : RelativeGenLoop i' X B x :=
  ⟨_, mem_relativeGenLoop_of_cellLocal_homotopyRel heB hxe f H hH t⟩

lemma relativeGenLoopAtTime_one_coe {e : Set X} (heB : Disjoint e B ∨ e ⊆ B) (hxe : x ∉ e)
    (f : RelativeGenLoop i' X B x) {f₁ : C(I^(Fin (i' + 1)), X)}
    (H : (f : C(I^(Fin (i' + 1)), X)).HomotopyRel f₁ {y | f y ∉ e})
    (hH : ∀ t y, f y ∈ e → H (t, y) ∈ e) :
    ((relativeGenLoopAtTime heB hxe f H hH 1 : RelativeGenLoop i' X B x) : C(I^(Fin (i' + 1)), X)) = f₁ := by
  ext y; exact H.apply_one y

lemma homotopic_relativeGenLoopAtTime_one {e : Set X} (heB : Disjoint e B ∨ e ⊆ B) (hxe : x ∉ e)
    (f : RelativeGenLoop i' X B x) {f₁ : C(I^(Fin (i' + 1)), X)}
    (H : (f : C(I^(Fin (i' + 1)), X)).HomotopyRel f₁ {y | f y ∉ e})
    (hH : ∀ t y, f y ∈ e → H (t, y) ∈ e) :
    RelativeGenLoop.Homotopic f (relativeGenLoopAtTime heB hxe f H hH 1) := by
  let Hh : (f : C(I^(Fin (i' + 1)), X)).Homotopy
      ((relativeGenLoopAtTime heB hxe f H hH 1 : RelativeGenLoop i' X B x) : C(I^(Fin (i' + 1)), X)) :=
    { toFun := H, continuous_toFun := H.continuous, map_zero_left := H.apply_zero,
      map_one_left := fun y => rfl }
  exact ⟨⟨Hh, fun t => mem_relativeGenLoop_of_cellLocal_homotopyRel heB hxe f H hH t⟩⟩

def cubeletCorners (i N : ℕ) : Finset (Fin i → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) N

lemma mem_cubeletCorners_of_mem_cubeletSimplex {i N : ℕ} {c : Fin i → ℤ} {τ : Fin (Fintype.card (Fin i)) ≃ Fin i}
    {y : I^(Fin i)} (hy : ((N : ℝ) • cubeCoords y) ∈ CubeTriangulation.cubeletSimplex c τ) : c ∈ cubeletCorners i N := by
  rw [cubeletCorners, Fintype.mem_piFinset]
  intro l
  rw [Finset.mem_Icc]
  obtain ⟨h1, h2⟩ := hy.1 l
  simp only [Pi.smul_apply, smul_eq_mul, cubeCoords] at h1 h2
  have hy0 : (0 : ℝ) ≤ y l := (y l).2.1
  have hy1 : (y l : ℝ) ≤ 1 := (y l).2.2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  constructor
  · have : (c l : ℝ) ≤ N * 1 := h1.trans (by nlinarith)
    have : ((c l : ℤ) : ℝ) - 1 < N := by linarith
    have : (-1 : ℝ) ≤ c l := by nlinarith [mul_nonneg hN hy0]
    exact_mod_cast this
  · have : (c l : ℝ) ≤ N := h1.trans (by nlinarith)
    exact_mod_cast this

variable [T2Space X]

theorem exists_homotopic_relativeGenLoop_avoiding_points (hPL₁ : PiecewiseAffineApproximation X (m + 1) (i' + 1)) (hPL₂ : PiecewiseAffineApproximation X (n + 1) (i' + 1))
    (hi : i' + 1 ≤ m + n) (hB₁ : Disjoint T.firstCell B) (hB₂ : T.secondCell ⊆ B) (hx₁ : x ∉ T.firstCell) (hx₂ : x ∉ T.secondCell)
    (f : RelativeGenLoop i' X B x) :
    ∃ (p q : X) (hp : p ∉ B) (_ : p ∈ T.firstCell) (_ : q ∈ T.secondCell) (f₁ : RelativeGenLoop i' X B x)
      (f₂ : RelativeGenLoop i' X ({p}ᶜ) x),
      RelativeGenLoop.Homotopic f f₁ ∧
      RelativeGenLoop.Homotopic (GraphPush.toComplLoop f₁ hp) f₂ ∧
      (∀ y, f₂ y ≠ q) ∧ (∀ y, y (Fin.last i') = 0 → f₂ y ≠ p) := by
  classical
  obtain ⟨g₁, H₁, hH₁, N₁, hN₁, hA₁⟩ := hPL₁ T.firstCell T.isOpen_firstCell T.firstChart f
  let f' : RelativeGenLoop i' X B x := relativeGenLoopAtTime (Or.inl hB₁) hx₁ f H₁ hH₁ 1
  have hf'coe : (f' : C(I^(Fin (i' + 1)), X)) = g₁ := relativeGenLoopAtTime_one_coe (Or.inl hB₁) hx₁ f H₁ hH₁
  have hff' : RelativeGenLoop.Homotopic f f' := homotopic_relativeGenLoopAtTime_one (Or.inl hB₁) hx₁ f H₁ hH₁
  obtain ⟨g₂, H₂, hH₂, N₂, hN₂, hA₂⟩ := hPL₂ T.secondCell T.isOpen_secondCell T.secondChart (f' : C(I^(Fin (i' + 1)), X))
  let f₁ : RelativeGenLoop i' X B x := relativeGenLoopAtTime (Or.inr hB₂) hx₂ f' H₂ hH₂ 1
  have hf₁coe : (f₁ : C(I^(Fin (i' + 1)), X)) = g₂ := relativeGenLoopAtTime_one_coe (Or.inr hB₂) hx₂ f' H₂ hH₂
  have hf'f₁ : RelativeGenLoop.Homotopic f' f₁ := homotopic_relativeGenLoopAtTime_one (Or.inr hB₂) hx₂ f' H₂ hH₂
  have hagree : ∀ y, g₂ y ∈ T.firstCell → g₂ y = g₁ y := by
    intro y hy
    by_cases h : g₁ y ∈ T.secondCell
    · have : g₂ y ∈ T.secondCell := by
        have := hH₂ 1 y (by rw [hf'coe]; exact h); rwa [H₂.apply_one] at this
      exact absurd hy (Set.disjoint_right.mp T.disjoint_firstCell_secondCell this)
    · have h1 := H₂.eq_fst 1 (show y ∈ {y | (f' : C(_, X)) y ∉ T.secondCell} by rw [hf'coe]; exact h)
      rw [H₂.apply_one, hf'coe] at h1
      exact h1
  choose L₁ c₁ hLc₁ using hA₁
  choose L₂ c₂ hLc₂ using hA₂
  let ι₁ := ↥(cubeletCorners (i' + 1) N₁) × (Fin (Fintype.card (Fin (i' + 1))) ≃ Fin (i' + 1))
  let ι₂ := ↥(cubeletCorners (i' + 1) N₂) × (Fin (Fintype.card (Fin (i' + 1))) ≃ Fin (i' + 1))
  let A : ι₁ → (Fin (i' + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := fun a =>
    ⟨fun z => L₁ a.1.1 a.2 z + c₁ a.1.1 a.2, L₁ a.1.1 a.2, fun p v => by
      simp only [vadd_eq_add, map_add]; abel⟩
  let A' : ι₂ → (Fin (i' + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun a =>
    ⟨fun z => L₂ a.1.1 a.2 z + c₂ a.1.1 a.2, L₂ a.1.1 a.2, fun p v => by
      simp only [vadd_eq_add, map_add]; abel⟩
  have hO : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 16)) := Metric.isOpen_ball
  have hO' : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 16)) := Metric.isOpen_ball
  obtain ⟨pc, hpc, qc, hqc, hGP⟩ := AffineSubspaceAvoidance.exists_points_fibres_disjoint_castSucc i' m n hi A A'
    hO ⟨0, Metric.mem_ball_self (by norm_num)⟩ hO' ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hpc1 : pc ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := Metric.ball_subset_ball (by norm_num) hpc
  have hqc1 : qc ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := Metric.ball_subset_ball (by norm_num) hqc
  set p : X := (T.firstChart.symm ⟨pc, hpc1⟩ : X) with hpdef
  set q : X := (T.secondChart.symm ⟨qc, hqc1⟩ : X) with hqdef
  have hpe : p ∈ T.firstCell := (T.firstChart.symm _).2
  have hqe : q ∈ T.secondCell := (T.secondChart.symm _).2
  have hpB : p ∉ B := fun h => Set.disjoint_left.mp hB₁ hpe h
  have hχp : ∀ {z : X} (hz : z ∈ T.firstCell), z = p → (T.firstChart ⟨z, hz⟩ : EuclideanSpace ℝ (Fin (m + 1))) = pc := by
    intro z hz hzp; subst hzp
    have : (⟨_, hz⟩ : T.firstCell) = T.firstChart.symm ⟨pc, hpc1⟩ := Subtype.ext rfl
    rw [this, Homeomorph.apply_symm_apply]
  have hχq : ∀ {z : X} (hz : z ∈ T.secondCell), z = q → (T.secondChart ⟨z, hz⟩ : EuclideanSpace ℝ (Fin (n + 1))) = qc := by
    intro z hz hzq; subst hzq
    have : (⟨_, hz⟩ : T.secondCell) = T.secondChart.symm ⟨qc, hqc1⟩ := Subtype.ext rfl
    rw [this, Homeomorph.apply_symm_apply]
  have hval : ∀ y, (f₁ : C(I^(Fin (i' + 1)), X)) y = g₂ y := fun y => by rw [hf₁coe]
  have hdisj : ∀ y y', (f₁ : C(I^(Fin (i' + 1)), X)) y = p → (f₁ : C(I^(Fin (i' + 1)), X)) y' = q →
      Cube.init y ≠ Cube.init y' := by
    intro y y' hy hy' heq
    rw [hval] at hy hy'
    have hg₁y : g₁ y = p := (hagree y (hy ▸ hpe)).symm.trans hy
    have hye : g₁ y ∈ T.firstCell := hg₁y ▸ hpe
    obtain ⟨c, τ, hcell⟩ := CubeTriangulation.exists_mem_cubeletSimplex ((N₁ : ℝ) • cubeCoords y)
    have hcb := mem_cubeletCorners_of_mem_cubeletSimplex hcell
    have hnorm : cellNorm T.firstCell T.firstChart (g₁ y) ≤ 1 / 16 := by
      rw [cellNorm_of_mem hye, hχp hye hg₁y]; exact (mem_ball_zero_iff.mp hpc).le
    have hAy : A ⟨⟨c, hcb⟩, τ⟩ (cubeCoords y) = pc := by
      change L₁ c τ (cubeCoords y) + c₁ c τ = pc
      rw [← hLc₁ c τ y hye hcell hnorm]; exact hχp hye hg₁y
    have hy'e : g₂ y' ∈ T.secondCell := hy' ▸ hqe
    obtain ⟨c', τ', hcell'⟩ := CubeTriangulation.exists_mem_cubeletSimplex ((N₂ : ℝ) • cubeCoords y')
    have hcb' := mem_cubeletCorners_of_mem_cubeletSimplex hcell'
    have hnorm' : cellNorm T.secondCell T.secondChart (g₂ y') ≤ 1 / 16 := by
      rw [cellNorm_of_mem hy'e, hχq hy'e hy']; exact (mem_ball_zero_iff.mp hqc).le
    have hAy' : A' ⟨⟨c', hcb'⟩, τ'⟩ (cubeCoords y') = qc := by
      change L₂ c' τ' (cubeCoords y') + c₂ c' τ' = qc
      rw [← hLc₂ c' τ' y' hy'e hcell' hnorm']; exact hχq hy'e hy'
    apply hGP _ _ (cubeCoords y) (cubeCoords y') hAy hAy'
    funext j
    change ((y (Fin.castSucc j) : I) : ℝ) = ((y' (Fin.castSucc j) : I) : ℝ)
    have := congrFun heq j
    simp only [Cube.init, Fin.init] at this
    rw [this]
  have hx_ne_q : x ≠ q := fun h => hx₂ (h ▸ hqe)
  have hq1 : ∀ y, (f₁ : C(I^(Fin (i' + 1)), X)) y = q → ((y (Fin.last i') : I) : ℝ) < 1 := by
    intro y hy
    rcases lt_or_eq_of_le (y (Fin.last i')).2.2 with h | h
    · exact h
    · exact absurd ((f₁.2.2 y (Or.inl (Subtype.ext h))).symm.trans hy) hx_ne_q
  have hqJ : ∀ y, (f₁ : C(I^(Fin (i' + 1)), X)) y = q → Cube.init y ∉ Cube.boundary (Fin i') := by
    intro y hy hJ
    exact hx_ne_q ((f₁.2.2 y (Or.inr hJ)).symm.trans hy)
  have hp0 : ∀ y, (f₁ : C(I^(Fin (i' + 1)), X)) y = p → (0 : ℝ) < y (Fin.last i') := by
    intro y hy
    rcases lt_or_eq_of_le (y (Fin.last i')).2.1 with h | h
    · exact h
    · exact absurd (hy ▸ RelativeGenLoop.apply_mem_of_eq_zero f₁ (Subtype.ext h.symm)) hpB
  obtain ⟨φ, hφJ, hφq, hφp⟩ :=
    GraphPush.exists_separating_graph (f₁ : C(I^(Fin (i' + 1)), X)) hdisj hq1 hqJ hp0
  refine ⟨p, q, hpB, hpe, hqe, f₁, GraphPush.graphPushedLoop φ f₁ hφJ hφp, hff'.homotopic_trans hf'f₁,
    GraphPush.homotopic_toComplLoop_graphPushedLoop φ f₁ hφJ hφp hpB, ?_, ?_⟩
  · exact GraphPush.graphPushedLoop_apply_ne_q φ f₁ hφJ hφq hφp
  · intro y hy; exact GraphPush.graphPushedLoop_apply_ne_p_of_last_eq_zero φ f₁ hφJ hφp hy

def cubeSidesAndTop (N : ℕ) : Set (I^(Fin (N + 1))) :=
  {y | y (Fin.last N) = 1 ∨ Cube.init y ∈ Cube.boundary (Fin N)}

end CellLocalExcision

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
