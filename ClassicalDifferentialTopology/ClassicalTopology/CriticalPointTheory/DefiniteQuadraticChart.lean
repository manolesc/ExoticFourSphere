import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.QuadraticNormalFormChart
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.RegularIntervalFlow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped Topology ContDiff Manifold
open Set Filter Metric Function Module

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {d : ℕ}

def sumSq (y : Fin d → ℝ) : ℝ := ∑ i, y i ^ 2

lemma sumSq_nonneg (y : Fin d → ℝ) : 0 ≤ sumSq y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)

@[simp] lemma sumSq_zero : sumSq (0 : Fin d → ℝ) = 0 := by simp [sumSq]

lemma sumSq_smul (c : ℝ) (y : Fin d → ℝ) : sumSq (c • y) = c ^ 2 * sumSq y := by
  simp [sumSq, mul_pow, Finset.mul_sum]

lemma sq_le_sumSq (y : Fin d → ℝ) (i : Fin d) : y i ^ 2 ≤ sumSq y :=
  Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)

lemma continuous_sumSq : Continuous (sumSq : (Fin d → ℝ) → ℝ) := by
  unfold sumSq; fun_prop

lemma norm_le_sqrt_of_sumSq_le {y : Fin d → ℝ} {r : ℝ} (h : sumSq y ≤ r) : ‖y‖ ≤ Real.sqrt r := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg r)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((sq_le_sumSq y i).trans h)

lemma isCompact_setOf_sumSq_le (r : ℝ) : IsCompact {y : Fin d → ℝ | sumSq y ≤ r} :=
  (isCompact_closedBall (0 : Fin d → ℝ) (Real.sqrt r)).of_isClosed_subset
    (isClosed_le continuous_sumSq continuous_const)
    fun _ hy => mem_closedBall_zero_iff.2 (norm_le_sqrt_of_sumSq_le hy)

lemma norm_toLp_sq_eq_sumSq (y : Fin d → ℝ) :
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 = sumSq y := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

lemma sumSq_ofLp (v : EuclideanSpace ℝ (Fin d)) : sumSq (WithLp.ofLp v) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

end

def Set.homeomorphOfInverseOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (g : X → Y) (g' : Y → X) (hg : MapsTo g s t) (hg' : MapsTo g' t s)
    (hl : ∀ x ∈ s, g' (g x) = x) (hr : ∀ y ∈ t, g (g' y) = y) (hgc : ContinuousOn g s)
    (hg'c : ContinuousOn g' t) : s ≃ₜ t where
  toFun x := ⟨g x, hg x.2⟩
  invFun y := ⟨g' y, hg' y.2⟩
  left_inv x := Subtype.ext (hl x x.2)
  right_inv y := Subtype.ext (hr y y.2)
  continuous_toFun := (continuousOn_iff_continuous_restrict.1 hgc).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_restrict.1 hg'c).subtype_mk _

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M]

structure DefiniteQuadraticChart (I : ModelWithCorners ℝ E H) [I.Boundaryless] (f : M → ℝ) (p : M)
    (σ : ℝ) where
  chart : OpenPartialHomeomorph M (Fin (finrank ℝ E) → ℝ)
  mem_chart_source : p ∈ chart.source
  chart_apply_eq_zero : chart p = 0
  mul_sub_eq_sumSq : ∀ x ∈ chart.source, σ * (f x - f p) = sumSq (chart x)
  radius : ℝ
  radius_pos : 0 < radius
  sumSq_le_subset_target : {y | sumSq y ≤ radius} ⊆ chart.target

namespace DefiniteQuadraticChart

variable {f : M → ℝ} {p : M} {σ : ℝ}

variable (C : DefiniteQuadraticChart I f p σ)

def disc (δ : ℝ) : Set M := C.chart.symm '' {y | sumSq y ≤ δ}

def levelSphere (δ : ℝ) : Set M := C.chart.symm '' {y | sumSq y = δ}

variable {δ : ℝ}

lemma levelSphere_subset_disc : C.levelSphere δ ⊆ C.disc δ := image_mono fun _ hy => le_of_eq hy

lemma setOf_sumSq_le_subset_target (hδε : δ ≤ C.radius) : {y | sumSq y ≤ δ} ⊆ C.chart.target :=
  fun _ hy => C.sumSq_le_subset_target (hy.trans hδε)

lemma disc_subset_source (hδε : δ ≤ C.radius) : C.disc δ ⊆ C.chart.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact C.chart.map_target (C.setOf_sumSq_le_subset_target hδε hy)

lemma levelSphere_subset_source (hδε : δ ≤ C.radius) : C.levelSphere δ ⊆ C.chart.source :=
  C.levelSphere_subset_disc.trans (C.disc_subset_source hδε)

theorem mem_disc_iff (hδε : δ ≤ C.radius) {x : M} :
    x ∈ C.disc δ ↔ x ∈ C.chart.source ∧ σ * (f x - f p) ≤ δ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt := C.setOf_sumSq_le_subset_target hδε hy
    refine ⟨C.chart.map_target hyt, ?_⟩
    rwa [C.mul_sub_eq_sumSq _ (C.chart.map_target hyt), C.chart.right_inv hyt]
  · rintro ⟨hx, hle⟩
    refine ⟨C.chart x, ?_, C.chart.left_inv hx⟩
    rwa [mem_setOf_eq, ← C.mul_sub_eq_sumSq x hx]

theorem mem_levelSphere_iff (hδε : δ ≤ C.radius) {x : M} :
    x ∈ C.levelSphere δ ↔ x ∈ C.chart.source ∧ σ * (f x - f p) = δ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt := C.setOf_sumSq_le_subset_target hδε (le_of_eq hy)
    refine ⟨C.chart.map_target hyt, ?_⟩
    rw [C.mul_sub_eq_sumSq _ (C.chart.map_target hyt), C.chart.right_inv hyt]
    exact hy
  · rintro ⟨hx, heq⟩
    refine ⟨C.chart x, ?_, C.chart.left_inv hx⟩
    rw [mem_setOf_eq, ← C.mul_sub_eq_sumSq x hx, heq]

def rescaledChart (δ : ℝ) (x : M) : EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  (Real.sqrt δ)⁻¹ • WithLp.toLp 2 (C.chart x)

def rescaledChartInv (δ : ℝ) (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) : M :=
  C.chart.symm (Real.sqrt δ • WithLp.ofLp v)

lemma norm_rescaledChart_sq (hδ : 0 < δ) (x : M) : ‖C.rescaledChart δ x‖ ^ 2 = sumSq (C.chart x) / δ := by
  rw [rescaledChart, norm_smul, mul_pow, norm_toLp_sq_eq_sumSq, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg δ), inv_pow, Real.sq_sqrt hδ.le, div_eq_inv_mul]

lemma sumSq_sqrt_smul_ofLp (hδ : 0 < δ) (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    sumSq (Real.sqrt δ • WithLp.ofLp v) = δ * ‖v‖ ^ 2 := by
  rw [sumSq_smul, Real.sq_sqrt hδ.le, sumSq_ofLp]

lemma rescaledChartInv_rescaledChart (hδ : 0 < δ) {x : M} (hx : x ∈ C.chart.source) : C.rescaledChartInv δ (C.rescaledChart δ x) = x := by
  rw [rescaledChart, rescaledChartInv, WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hδ).ne', one_smul, C.chart.left_inv hx]

lemma sqrt_smul_ofLp_mem_target (hδ : 0 < δ) (hδε : δ ≤ C.radius)
    {v : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hv : ‖v‖ ≤ 1) :
    Real.sqrt δ • WithLp.ofLp v ∈ C.chart.target := by
  refine C.setOf_sumSq_le_subset_target hδε ?_
  rw [mem_setOf_eq, sumSq_sqrt_smul_ofLp hδ]
  calc δ * ‖v‖ ^ 2 ≤ δ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg v) hv
    _ = δ := mul_one δ

lemma rescaledChart_rescaledChartInv (hδ : 0 < δ) (hδε : δ ≤ C.radius) {v : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hv : ‖v‖ ≤ 1) : C.rescaledChart δ (C.rescaledChartInv δ v) = v := by
  rw [rescaledChart, rescaledChartInv, C.chart.right_inv (C.sqrt_smul_ofLp_mem_target hδ hδε hv), WithLp.toLp_smul,
    WithLp.toLp_ofLp, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hδ).ne', one_smul]

lemma norm_rescaledChart_le_one_iff (hδ : 0 < δ) (x : M) : ‖C.rescaledChart δ x‖ ≤ 1 ↔ sumSq (C.chart x) ≤ δ := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), C.norm_rescaledChart_sq hδ, div_le_one hδ]

lemma norm_rescaledChart_eq_one_iff (hδ : 0 < δ) (x : M) : ‖C.rescaledChart δ x‖ = 1 ↔ sumSq (C.chart x) = δ := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, C.norm_rescaledChart_sq hδ,
    div_eq_one_iff_eq hδ.ne']

lemma continuousOn_rescaledChart : ContinuousOn (C.rescaledChart δ) C.chart.source :=
  ((PiLp.continuous_toLp 2 _).comp_continuousOn C.chart.continuousOn).const_smul (Real.sqrt δ)⁻¹

lemma continuousOn_rescaledChartInv (hδ : 0 < δ) (hδε : δ ≤ C.radius) :
    ContinuousOn (C.rescaledChartInv δ) (closedBall 0 1) :=
  C.chart.continuousOn_symm.comp ((PiLp.continuous_ofLp 2 _).const_smul (Real.sqrt δ)).continuousOn
    fun _ hv => C.sqrt_smul_ofLp_mem_target hδ hδε (mem_closedBall_zero_iff.1 hv)

lemma mem_disc_iff_of_mem_source (hδε : δ ≤ C.radius) {x : M} (hx : x ∈ C.chart.source) :
    x ∈ C.disc δ ↔ sumSq (C.chart x) ≤ δ := by
  rw [C.mem_disc_iff hδε, C.mul_sub_eq_sumSq x hx]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

lemma mem_levelSphere_iff_of_mem_source (hδε : δ ≤ C.radius) {x : M} (hx : x ∈ C.chart.source) :
    x ∈ C.levelSphere δ ↔ sumSq (C.chart x) = δ := by
  rw [C.mem_levelSphere_iff hδε, C.mul_sub_eq_sumSq x hx]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

def discHomeomorphClosedBall (hδ : 0 < δ) (hδε : δ ≤ C.radius) :
    C.disc δ ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1 :=
  Set.homeomorphOfInverseOn (C.rescaledChart δ) (C.rescaledChartInv δ)
    (fun x hx => mem_closedBall_zero_iff.2 <| (C.norm_rescaledChart_le_one_iff hδ x).2 <|
      (C.mem_disc_iff_of_mem_source hδε (C.disc_subset_source hδε hx)).1 hx)
    (fun v hv => by
      have hv' := mem_closedBall_zero_iff.1 hv
      refine ⟨Real.sqrt δ • WithLp.ofLp v, ?_, rfl⟩
      rw [mem_setOf_eq, sumSq_sqrt_smul_ofLp hδ]
      calc δ * ‖v‖ ^ 2 ≤ δ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg v) hv'
        _ = δ := mul_one δ)
    (fun x hx => C.rescaledChartInv_rescaledChart hδ (C.disc_subset_source hδε hx))
    (fun v hv => C.rescaledChart_rescaledChartInv hδ hδε (mem_closedBall_zero_iff.1 hv))
    (C.continuousOn_rescaledChart.mono (C.disc_subset_source hδε))
    (C.continuousOn_rescaledChartInv hδ hδε)

@[simp] lemma discHomeomorphClosedBall_coe (hδ : 0 < δ) (hδε : δ ≤ C.radius) (x : C.disc δ) :
    ((C.discHomeomorphClosedBall hδ hδε x : closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1) :
      EuclideanSpace ℝ (Fin (finrank ℝ E))) = C.rescaledChart δ x := rfl

def levelSphereHomeomorphSphere (hδ : 0 < δ) (hδε : δ ≤ C.radius) :
    C.levelSphere δ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1 :=
  Set.homeomorphOfInverseOn (C.rescaledChart δ) (C.rescaledChartInv δ)
    (fun x hx => mem_sphere_zero_iff_norm.2 <| (C.norm_rescaledChart_eq_one_iff hδ x).2 <|
      (C.mem_levelSphere_iff_of_mem_source hδε (C.levelSphere_subset_source hδε hx)).1 hx)
    (fun v hv => by
      have hv' := mem_sphere_zero_iff_norm.1 hv
      refine ⟨Real.sqrt δ • WithLp.ofLp v, ?_, rfl⟩
      rw [mem_setOf_eq, sumSq_sqrt_smul_ofLp hδ, hv', one_pow, mul_one])
    (fun x hx => C.rescaledChartInv_rescaledChart hδ (C.levelSphere_subset_source hδε hx))
    (fun v hv => C.rescaledChart_rescaledChartInv hδ hδε (mem_sphere_zero_iff_norm.1 hv).le)
    (C.continuousOn_rescaledChart.mono (C.levelSphere_subset_source hδε))
    ((C.continuousOn_rescaledChartInv hδ hδε).mono sphere_subset_closedBall)

@[simp] lemma levelSphereHomeomorphSphere_coe (hδ : 0 < δ) (hδε : δ ≤ C.radius) (x : C.levelSphere δ) :
    ((C.levelSphereHomeomorphSphere hδ hδε x : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1) :
      EuclideanSpace ℝ (Fin (finrank ℝ E))) = C.rescaledChart δ x := rfl

theorem levelSphereHomeomorphSphere_eq_discHomeomorphClosedBall (hδ : 0 < δ) (hδε : δ ≤ C.radius) (x : C.levelSphere δ) :
    ((C.levelSphereHomeomorphSphere hδ hδε x : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1) :
      EuclideanSpace ℝ (Fin (finrank ℝ E))) =
      (C.discHomeomorphClosedBall hδ hδε ⟨x, C.levelSphere_subset_disc x.2⟩ : closedBall _ 1) := rfl

end DefiniteQuadraticChart

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x : M}

theorem isCriticalPoint_of_isMinOn (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (h : IsMinOn f univ x) :
    IsCriticalPoint I f x := by
  rw [isCriticalPoint_iff_fderiv_writtenInChart_self_eq_zero ((hf x).mdifferentiableAt one_ne_zero)]
  refine IsLocalMin.fderiv_eq_zero (IsMinOn.isLocalMin ?_ univ_mem)
  intro u _
  simp only [mem_setOf_eq, writtenInChart, Function.comp_apply, extChartAt_to_inv]
  exact h (mem_univ _)

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
