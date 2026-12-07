import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ChartwiseCellHomotopy
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.PiecewiseLinearCubeInterpolation
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {k i : ℕ} {e : Set X}

def cubeCoords (x : I^(Fin i)) : Fin i → ℝ := fun l => (x l : ℝ)

lemma continuous_cubeCoords : Continuous (cubeCoords : (I^(Fin i)) → Fin i → ℝ) :=
  continuous_pi fun l => continuous_subtype_val.comp (continuous_apply l)

lemma cubeCoords_nonneg_and_le_one (x : I^(Fin i)) (l : Fin i) : 0 ≤ cubeCoords x l ∧ cubeCoords x l ≤ 1 :=
  ⟨(x l).2.1, (x l).2.2⟩

def projCube (y : Fin i → ℝ) : I^(Fin i) := fun l => Set.projIcc (0 : ℝ) 1 zero_le_one (y l)

lemma abs_cubeCoords_projCube_sub_le (y : Fin i → ℝ) (x : I^(Fin i)) (l : Fin i) :
    |cubeCoords (projCube y) l - cubeCoords x l| ≤ |y l - cubeCoords x l| := by
  have hx : Set.projIcc (0 : ℝ) 1 zero_le_one (cubeCoords x l) = x l := Set.projIcc_val zero_le_one (x l)
  have := Set.abs_projIcc_sub_projIcc zero_le_one (c := y l) (d := cubeCoords x l)
  rw [hx] at this
  exact this

theorem exists_homotopyRel_piecewiseAffine (he : IsOpen e)
    (χ : e ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) (f : C(I^(Fin i), X)) :
    ∃ (f₁ : C(I^(Fin i), X)) (H : f.HomotopyRel f₁ {x | f x ∉ e}),
      (∀ t x, f x ∈ e → H (t, x) ∈ e) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ (c : Fin i → ℤ) (τ : Fin (Fintype.card (Fin i)) ≃ Fin i),
        ∃ (L : (Fin i → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) (e₀ : EuclideanSpace ℝ (Fin k)),
          ∀ (x : I^(Fin i)) (hx : f₁ x ∈ e), ((N : ℝ) • (fun l => (x l : ℝ))) ∈ CubeTriangulation.cubeletSimplex c τ →
            cellNorm e χ (f₁ x) ≤ 1 / 16 →
              (χ ⟨f₁ x, hx⟩ : EuclideanSpace ℝ (Fin k)) = L (fun l => (x l : ℝ)) + e₀ := by
  have hNc : Continuous (cellNorm e χ) := continuous_cellNorm e χ he
  let Φ : (I^(Fin i)) → EuclideanSpace ℝ (Fin k) := fun x => truncatedCellCoord χ (f x)
  have hΦc : Continuous Φ := (continuous_truncatedCellCoord he χ).comp f.continuous
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hΦc) (1 / 16) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNreal : (0 : ℝ) < N := (one_div_pos.mpr hδ).trans hN
  have hNpos : 0 < N := by exact_mod_cast hNreal
  have h1N : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNreal]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  let F : (Fin i → ℤ) → EuclideanSpace ℝ (Fin k) := fun v => Φ (projCube fun l => (v l : ℝ) / N)
  let gK : (I^(Fin i)) → EuclideanSpace ℝ (Fin k) := fun x => CubeTriangulation.piecewiseLinearInterpolant N F (cubeCoords x)
  have hgKc : Continuous gK := (CubeTriangulation.continuous_piecewiseLinearInterpolant N F).comp continuous_cubeCoords
  have hgK : ∀ x, ‖gK x - Φ x‖ ≤ 1 / 16 := by
    intro x
    refine CubeTriangulation.norm_piecewiseLinearInterpolant_sub_le N F (cubeCoords_nonneg_and_le_one x) (Φ x) fun v _ hv => ?_
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hΦδ
    rw [dist_pi_lt_iff hδ]
    intro l
    rw [Subtype.dist_eq, Real.dist_eq]
    calc |(projCube (fun l => (v l : ℝ) / N) l : ℝ) - (x l : ℝ)|
        ≤ |(v l : ℝ) / N - cubeCoords x l| := abs_cubeCoords_projCube_sub_le _ x l
      _ = |cubeCoords x l - v l / N| := abs_sub_comm _ _
      _ < 1 / N := CubeTriangulation.abs_sub_div_lt_of_vertexWeight_ne_zero hNpos hv l
      _ < δ := h1N
  let g : C(I^(Fin i), EuclideanSpace ℝ (Fin k)) :=
    ⟨fun x => radialTruncation (7 / 8) (gK x), (continuous_radialTruncation (by norm_num)).comp hgKc⟩
  let φ : C(I^(Fin i), ℝ) := ⟨fun x => piecewiseLinearCutoff (2 * cellNorm e χ (f x)),
    continuous_piecewiseLinearCutoff.comp (continuous_const.mul (hNc.comp f.continuous))⟩
  let M : CellChartHomotopyData (I^(Fin i)) X k :=
    { map := f, cell := e, chart := χ, weight := φ, weight_nonneg := fun x => piecewiseLinearCutoff_nonneg _,
      weight_le_one := fun x => piecewiseLinearCutoff_le_one _, approximant := g,
      norm_approximant_le := fun x => norm_radialTruncation_le (by norm_num) _ }
  have hφloc : ∀ x, f x ∉ e → ∀ᶠ y in 𝓝 x, φ y = 0 := by
    intro x hx
    have h1 : cellNorm e χ (f x) = 1 := cellNorm_of_not_mem hx
    have hO : IsOpen {y : I^(Fin i) | 1 / 2 < cellNorm e χ (f y)} :=
      isOpen_lt continuous_const (hNc.comp f.continuous)
    filter_upwards [hO.mem_nhds (show 1 / 2 < cellNorm e χ (f x) by rw [h1]; norm_num)] with y hy
    exact piecewiseLinearCutoff_eq_zero (by linarith [show 1 / 2 < cellNorm e χ (f y) from hy])
  refine ⟨_, M.homotopyRel he hφloc, fun t x hx => M.gluedHomotopy_mem_cell t x hx, N, hNpos, fun c τ => ?_⟩
  obtain ⟨L, e₀, hL⟩ := CubeTriangulation.piecewiseLinearInterpolant_affine_on_cubeletSimplex N F c τ
  refine ⟨L, e₀, fun x hx1 hcell hsmall => ?_⟩
  have hclose : ∀ hfx : f x ∈ e, cellNorm e χ (f x) < 1 / 4 →
      g x = gK x ∧ ‖gK x - (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))‖ ≤ 1 / 16 := by
    intro hfx hlt
    have hΦ : Φ x = (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) := truncatedCellCoord_of_cellNorm_le χ hfx hlt.le
    have h1 : ‖gK x - (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))‖ ≤ 1 / 16 := by
      rw [← hΦ]; exact hgK x
    have h2 : ‖(χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))‖ < 1 / 4 := by
      rw [← cellNorm_of_mem hfx]; exact hlt
    have h3 : ‖gK x‖ ≤ 7 / 8 := by
      have := norm_le_norm_add_norm_sub' (gK x) (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))
      linarith
    exact ⟨radialTruncation_of_norm_le (by norm_num) h3, h1⟩
  have hfx : f x ∈ e := by
    by_contra hfx
    have h1 : M.gluedHomotopy (1, x) = f x := M.gluedHomotopy_of_not_mem 1 x hfx
    have h2 : M.gluedHomotopy (1, x) ∈ e := hx1
    rw [h1] at h2
    exact hfx h2
  have key : (⟨_, hx1⟩ : e) = χ.symm (M.interpolatedPoint (1, ⟨x, hfx⟩)) := Subtype.ext (M.gluedHomotopy_of_mem 1 x hfx)
  have hmix : (χ ⟨_, hx1⟩ : EuclideanSpace ℝ (Fin k)) =
      (1 - φ x) • (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) + φ x • g x := by
    rw [key, Homeomorph.apply_symm_apply, CellChartHomotopyData.coe_interpolatedPoint]
    change (1 - ((1 : ℝ) * φ x)) • (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))
      + ((1 : ℝ) * φ x) • g x = _
    rw [one_mul]
  have hsmall' : ‖(1 - φ x) • (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) + φ x • g x‖
      ≤ 1 / 16 := by
    rw [← hmix, ← cellNorm_of_mem hx1]; exact hsmall
  have hφ1 : φ x = 1 := by
    by_contra hne
    have hlt1 : φ x < 1 := lt_of_le_of_ne (piecewiseLinearCutoff_le_one _) hne
    have hbig : 1 / 8 < ‖(χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))‖ := by
      rw [← cellNorm_of_mem hfx]
      have := quarter_lt_of_piecewiseLinearCutoff_lt_one hlt1
      linarith
    have hdiff : ‖(χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) -
        ((1 - φ x) • (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) + φ x • g x)‖ ≤ 1 / 16 := by
      have : (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) -
          ((1 - φ x) • (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) + φ x • g x) =
          φ x • ((χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) - g x) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]
      by_cases h0 : φ x = 0
      · rw [h0, zero_smul, norm_zero]; norm_num
      · have hpos : 0 < φ x := lt_of_le_of_ne (piecewiseLinearCutoff_nonneg _) (Ne.symm h0)
        have hquarter : cellNorm e χ (f x) < 1 / 4 := by
          have := lt_half_of_piecewiseLinearCutoff_pos (s := 2 * cellNorm e χ (f x)) hpos; linarith
        obtain ⟨hg, h16⟩ := hclose hfx hquarter
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hg, norm_sub_rev]
        calc φ x * ‖gK x - (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))‖ ≤ 1 * (1 / 16) :=
              mul_le_mul hlt1.le h16 (norm_nonneg _) zero_le_one
          _ = 1 / 16 := one_mul _
    have htri := norm_le_norm_add_norm_sub' (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k))
      ((1 - φ x) • (χ ⟨f x, hfx⟩ : EuclideanSpace ℝ (Fin k)) + φ x • g x)
    linarith
  have hquarter : cellNorm e χ (f x) < 1 / 4 := by
    have := lt_half_of_piecewiseLinearCutoff_pos (s := 2 * cellNorm e χ (f x))
      (by rw [show piecewiseLinearCutoff _ = φ x from rfl, hφ1]; norm_num)
    linarith
  obtain ⟨hg, -⟩ := hclose hfx hquarter
  rw [hmix, hφ1, sub_self, zero_smul, zero_add, one_smul, hg]
  exact hL (cubeCoords x) hcell

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
