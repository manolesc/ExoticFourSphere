import MonopoleEquations.NeckMetricEstimates.AdmissibleScaleConditions
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

variable {ι E A' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem hasUniformDerivBounds_congr {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A'} (h : HasUniformDerivBounds k S w g)
    (e : ∀ i x, g' i x = g i x) : HasUniformDerivBounds k S w g' := by
  have : g' = g := funext fun i => funext (e i)
  rwa [this]

theorem hasUniformDerivBounds_congr_ball {k : ℕ} {R : ℝ} {w : ι → ℝ} {g g' : ι → E → A'}
    (h : HasUniformDerivBounds k (fun _ => ball (0 : E) R) w g) (e : ∀ i, ∀ x ∈ ball (0 : E) R, g' i x = g i x) :
    HasUniformDerivBounds k (fun _ => ball (0 : E) R) w g' :=
  h.congr_eventuallyEq fun i x hx => by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using e i y hy

theorem hasUniformDerivBounds_const_mul {k : ℕ} {S : ι → Set E} {g : ι → E → ℝ} (c : ι → ℝ) {C : ℝ} (hc : ∀ i, |c i| ≤ C)
    (h : HasUniformDerivBounds k S 1 g) : HasUniformDerivBounds k S 1 (fun i x => c i * g i x) := by
  have := HasUniformDerivBounds.smul c h
  refine HasUniformDerivBounds.mono 1 k S this le_rfl (fun _ => subset_rfl) ⟨max C 0, le_max_right _ _, fun i _ => ?_⟩
  simp only [Pi.one_apply, mul_one]
  exact (hc i).trans (le_max_left _ _)

theorem hasUniformDerivBounds_const {k : ℕ} {S : ι → Set E} (c : ι → A') {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) :
    HasUniformDerivBounds k S 1 (fun i _ => c i) :=
  HasUniformDerivBounds.const k S 1 c ⟨C, fun i => by simpa using hc i⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_mul {k : ℕ} {S : ι → Set E} {g h : ι → E → ℝ} (hg : HasUniformDerivBounds k S 1 g) (hh : HasUniformDerivBounds k S 1 h) :
    HasUniformDerivBounds k S 1 (fun i x => g i x * h i x) := by
  have := HasUniformDerivBounds.bilinear (ContinuousLinearMap.mul ℝ ℝ) hg hh
  have e : (fun i => (1 : ι → ℝ) i * (1 : ι → ℝ) i) = 1 := by funext i; simp
  rw [e] at this
  simpa using this

theorem hasUniformDerivBounds_smoothStep [Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {g : ι → E → ℝ} (hg : HasUniformDerivBounds k S 1 g) :
    HasUniformDerivBounds k S 1 (fun i x => smoothStep (g i x)) := hasUniformDerivBounds_comp_left hasBoundedIteratedFDeriv_smoothStep k hg

theorem hasUniformDerivBounds_exp {k : ℕ} {S : ι → Set E} {g : ι → E → ℝ} (hg : HasUniformDerivBounds k S 1 g) :
    HasUniformDerivBounds k S 1 (fun i x => Real.exp (g i x)) := (uniformDerivBoundsSpecialFunctions_holds k S 1 1 one_pos).2.1 g hg

theorem hasUniformDerivBounds_log {k : ℕ} {S : ι → Set E} {g : ι → E → ℝ} {c : ℝ} (hc : 0 < c) (hg : HasUniformDerivBounds k S 1 g)
    (hl : ∀ i, ∀ x ∈ S i, c ≤ g i x) : HasUniformDerivBounds k S 1 (fun i x => Real.log (g i x)) :=
  ((uniformDerivBoundsSpecialFunctions_holds k S 1 c hc).1 g hg hl).1

theorem hasUniformDerivBounds_comp {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E}
    (S' : ι → Set A') (F : ι → A' → B) (h : ι → E → A') (hF : HasUniformDerivBounds (k + 1) S' 1 F)
    (hm : ∀ i, MapsTo (h i) (S i) (S' i)) (hh : HasUniformDerivBounds (k + 1) S 1 h) :
    HasUniformDerivBounds (k + 1) S 1 (fun i x => F i (h i x)) :=
  (uniformDerivBoundsClosedUnderComp_holds k S 1).1 S' F h hF hm hh.1 ((HasUniformDerivBounds.succ_iff h).1 hh).2

theorem hasUniformDerivBounds_comp_affine {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E}
    (S' : ι → Set A') (F : ι → A' → B) (c : ι → A') (L : E →L[ℝ] A') (hF : HasUniformDerivBounds (k + 1) S' 1 F)
    (hm : ∀ i, ∀ x ∈ S i, c i + L x ∈ S' i) :
    HasUniformDerivBounds (k + 1) S 1 (fun i x => F i (c i + L x)) := by
  refine (uniformDerivBoundsClosedUnderComp_holds k S 1).1 S' F (fun i x => c i + L x) hF (fun i x hx => hm i x hx)
    (fun i x _ => isSmoothNear_of_contDiff (contDiff_const.add L.contDiff) x) ?_
  have hd : ∀ i, fderiv ℝ (fun x => c i + L x) = fun _ => L := fun i => by
    funext y; rw [fderiv_const_add]; exact L.fderiv
  refine hasUniformDerivBounds_congr (hasUniformDerivBounds_const (k := k) (S := S) (fun _ => L) (C := ‖L‖) (fun _ => le_rfl)) fun i x => ?_
  rw [hd]

end MonopoleEquations.ChartRescaling
