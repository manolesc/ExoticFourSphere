import MonopoleEquations.NeckMetricEstimates.BubblingHypotheses
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSmoothNear_mul {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y a b using a.mul b

theorem isSmoothNear_add {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y a b using a.add b

theorem isSmoothNear_sub {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y a b using a.sub b

theorem isSmoothNear_comp {F : ℝ → ℝ} {g : E → ℝ} {x : E} (hF : IsSmoothNear F (g x)) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => F (g y)) x := by
  have hc : ContinuousAt g x := hg.self_of_nhds.continuousAt
  filter_upwards [hc.eventually hF, hg] with y h1 h2
  exact h1.comp y h2

theorem isSmoothNear_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (x : E) : IsSmoothNear F x :=
  Filter.Eventually.of_forall fun _ => hF.contDiffAt

theorem isSmoothNear_log {y : ℝ} (hy : 0 < y) : IsSmoothNear Real.log y := by
  filter_upwards [lt_mem_nhds hy] with z hz
  exact Real.contDiffAt_log.2 hz.ne'

theorem isSmoothNear_inv {y : ℝ} (hy : 0 < y) : IsSmoothNear (fun z : ℝ => z⁻¹) y := by
  filter_upwards [lt_mem_nhds hy] with z hz
  exact contDiffAt_inv ℝ hz.ne'

theorem contDiff_smoothStep : ContDiff ℝ ∞ BubbleGluing.smoothStep := Real.smoothTransition.contDiff

theorem isSmoothNear_smoothStep (y : ℝ) : IsSmoothNear BubbleGluing.smoothStep y := isSmoothNear_of_contDiff contDiff_smoothStep y

theorem exists_jetBoundedOn_of_hasUniformDerivBounds {k : ℕ} {S : ι → Set E} {g : ι → E → ℝ} (h : HasUniformDerivBounds k S 1 g) :
    ∃ C, ∀ i, JetBoundedOn k C (S i) (g i) := by
  obtain ⟨h1, C, -, h2⟩ := h
  exact ⟨C, fun i x hx => ⟨h1 i x hx, fun j hj => by simpa using h2 i x hx j hj⟩⟩

theorem hasUniformDerivBounds_congr_eventuallyEq {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → ℝ} (h : HasUniformDerivBounds k S w g)
    (hgg : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' := HasUniformDerivBounds.congr_eventuallyEq h hgg

theorem hasUniformDerivBounds_congr {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → ℝ} (h : HasUniformDerivBounds k S w g)
    (hgg : ∀ i x, g' i x = g i x) : HasUniformDerivBounds k S w g' := by
  have : g' = g := funext fun i => funext fun x => hgg i x
  rw [this]; exact h

theorem hasUniformDerivBounds_mul {k : ℕ} {S : ι → Set E} {f g : ι → E → ℝ} (hf : HasUniformDerivBounds k S 1 f) (hg : HasUniformDerivBounds k S 1 g) :
    HasUniformDerivBounds k S 1 (fun i x => f i x * g i x) := by
  have h := HasUniformDerivBounds.bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg
  simp only [Pi.one_apply, mul_one, ContinuousLinearMap.mul_apply'] at h
  exact h

theorem hasUniformDerivBounds_const {k : ℕ} {S : ι → Set E} (c : ι → ℝ) (C : ℝ) (hc : ∀ i, |c i| ≤ C) :
    HasUniformDerivBounds k S 1 (fun i _ => c i) :=
  HasUniformDerivBounds.const k S 1 c ⟨C, fun i => by simpa using hc i⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_affine (k : ℕ) (S : ι → Set (ℝ × ℝ)) (hS : ∀ i, ∀ t ∈ S i, |t.1| ≤ 2 ∧ |t.2| ≤ 2)
    (α β γ : ι → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ i, |α i| ≤ C ∧ |β i| ≤ C ∧ |γ i| ≤ C)
    (f : ι → ℝ × ℝ → ℝ) (hf : ∀ i t, f i t = α i * t.1 + β i * t.2 + γ i) : HasUniformDerivBounds k S 1 f := by
  have e : f = fun i t => γ i + (α i • ContinuousLinearMap.fst ℝ ℝ ℝ +
      β i • ContinuousLinearMap.snd ℝ ℝ ℝ) t := by
    funext i t; rw [hf]; simp; ring
  rw [e]
  refine HasUniformDerivBounds.affine k S 1 γ _ ⟨5 * C, fun i => ⟨?_, fun t ht => ?_⟩⟩ (fun _ => zero_le_one)
  · simp only [Pi.one_apply, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun t => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
    have h1 : |t.1| ≤ ‖t‖ := by simpa using norm_fst_le t
    have h2 : |t.2| ≤ ‖t‖ := by simpa using norm_snd_le t
    obtain ⟨a1, a2, -⟩ := hC i
    calc |α i * t.1 + β i * t.2| ≤ |α i| * |t.1| + |β i| * |t.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ C * ‖t‖ + C * ‖t‖ := by gcongr
      _ ≤ 5 * C * ‖t‖ := by nlinarith [norm_nonneg t]
  · simp only [Pi.one_apply, mul_one, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
    obtain ⟨a1, a2, a3⟩ := hC i
    obtain ⟨t1, t2⟩ := hS i t ht
    calc |γ i + (α i * t.1 + β i * t.2)| ≤ |γ i| + (|α i| * |t.1| + |β i| * |t.2|) := by
          rw [← abs_mul, ← abs_mul]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ C + (C * 2 + C * 2) := by gcongr
      _ = 5 * C := by ring

theorem hasUniformDerivBounds_comp {k : ℕ} {S : ι → Set E} (K U : Set ℝ) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (F : ℝ → ℝ) (hF : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (g : ι → E → ℝ)
    (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, ∀ x ∈ S i, g i x ∈ K) : HasUniformDerivBounds k S 1 (fun i x => F (g i x)) :=
  UniformDerivBoundsCalculus.hasUniformDerivBounds_comp_of_mem_compact K U hK hU hKU F hF g hg hm

theorem hasUniformDerivBounds_comp_sub {k : ℕ} {S : ι → Set E} {w : ι → ℝ} (K U : Set ℝ) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (F : ℝ → ℝ) (hF : ∀ y ∈ U, ContDiffAt ℝ ∞ F y)
    (g g' : ι → E → ℝ) (hg : HasUniformDerivBounds k S 1 g) (hg' : HasUniformDerivBounds k S 1 g') (hm : ∀ i, ∀ x ∈ S i, g i x ∈ K)
    (hm' : ∀ i, ∀ x ∈ S i, g' i x ∈ K) (hw : HasUniformDerivBounds k S w fun i x => g i x - g' i x) :
    HasUniformDerivBounds k S w (fun i x => F (g i x) - F (g' i x)) := by
  have hc := @Fact.out UniformDerivBoundsClosedUnderComp _; unfold UniformDerivBoundsClosedUnderComp at hc
  exact ((hc (A := ℝ) (B := ℝ) k S w).2.1 K F g g' hK
    (fun y hy => UniformDerivBoundsCalculus.isSmoothNear_of_isOpen F U hU hF y (hKU hy)) hg hm).2 hg' hm' hw

theorem exists_abs_le_of_hasUniformDerivBounds {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → ℝ} (hg : HasUniformDerivBounds k S w g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, |g i x| ≤ C * w i := by
  obtain ⟨C, hC, h⟩ := UniformDerivBoundsCalculus.exists_norm_le_mul_weight (A := ℝ) hg
  exact ⟨C, hC, fun i x hx => by simpa using h i x hx⟩

theorem hasUniformDerivBounds_one_of_le {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → ℝ} (hg : HasUniformDerivBounds k S w g)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, w i ≤ C) : HasUniformDerivBounds k S 1 g :=
  UniformDerivBoundsCalculus.hasUniformDerivBounds_mono_weight hg C hC (fun i => by simpa using h i)

end ProfileJetBounds
end MonopoleEquations
