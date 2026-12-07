import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace FrameFunctionCloseness

section
variable {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

def IsCloseBoundedPair (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g g' : ι → E → A) : Prop :=
  HasUniformDerivBounds k S 1 g ∧ HasUniformDerivBounds k S 1 g' ∧ HasUniformDerivBounds k S w (fun i y => g i y - g' i y)

theorem uniformDerivBoundsClosedUnderAlgebra_of_fact [h : Fact UniformDerivBoundsClosedUnderAlgebra] : UniformDerivBoundsClosedUnderAlgebra := h.out

variable [Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ}

theorem hasUniformDerivBounds_mono {g : ι → E → A} {k' : ℕ} {w' : ι → ℝ} (h : HasUniformDerivBounds k S w g) (hk : k' ≤ k)
    (hw : ∀ i, w i ≤ w' i) : HasUniformDerivBounds k' S w' g :=
  (@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A A A _ _ _ _ _ _ _ _ k S w w').2.2.1 g k' S h hk (fun _ => subset_rfl)
    ⟨1, zero_le_one, fun i _ => by simpa using hw i⟩

theorem hasUniformDerivBounds_congr_eventuallyEq {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g) (he : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) :
    HasUniformDerivBounds k S w g' :=
  (@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.1 g g' h he

theorem hasUniformDerivBounds_congr {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g) (he : ∀ i y, g' i y = g i y) :
    HasUniformDerivBounds k S w g' :=
  hasUniformDerivBounds_congr_eventuallyEq h (fun i _ _ => Filter.Eventually.of_forall (he i))

theorem hasUniformDerivBounds_add {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') :
    HasUniformDerivBounds k S w (fun i y => g i y + g' i y) :=
  ((@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.1 g g' h h').1

theorem hasUniformDerivBounds_sub {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') :
    HasUniformDerivBounds k S w (fun i y => g i y - g' i y) :=
  ((@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.1 g g' h h').2

theorem hasUniformDerivBounds_sum {n : ℕ} (g : Fin n → ι → E → A) (hw : ∀ i, 0 ≤ w i) (h : ∀ a, HasUniformDerivBounds k S w (g a)) :
    HasUniformDerivBounds k S w (fun i y => ∑ a, g a i y) :=
  (@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.1 n g hw h

theorem hasUniformDerivBounds_clm_apply {g : ι → E → A} (L : A →L[ℝ] B) (h : HasUniformDerivBounds k S w g) :
    HasUniformDerivBounds k S w (fun i y => L (g i y)) :=
  (@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A B A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.2.1 g L h

theorem hasUniformDerivBounds_bilinear_apply {g : ι → E → A} {h : ι → E → B} {w' : ι → ℝ} (L : A →L[ℝ] B →L[ℝ] D)
    (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w' h) :
    HasUniformDerivBounds k S (fun i => w i * w' i) (fun i y => L (g i y) (h i y)) :=
  (@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A B D _ _ _ _ _ _ _ _ k S w w').2.2.2.2.2.2.2.2.2.2.2.2.1 g h L hg hh

theorem hasUniformDerivBounds_succ_iff_fderiv (g : ι → E → A) :
    HasUniformDerivBounds (k + 1) S w g ↔ HasUniformDerivBounds 0 S w g ∧ HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) :=
  (@uniformDerivBoundsClosedUnderAlgebra_of_fact _ ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g

theorem isCloseBoundedPair_mono {g g' : ι → E → A} {k' : ℕ} (h : IsCloseBoundedPair k S w g g') (hk : k' ≤ k) :
    IsCloseBoundedPair k' S w g g' :=
  ⟨hasUniformDerivBounds_mono h.1 hk (fun _ => le_rfl), hasUniformDerivBounds_mono h.2.1 hk (fun _ => le_rfl),
    hasUniformDerivBounds_mono h.2.2 hk (fun _ => le_rfl)⟩

theorem isCloseBoundedPair_congr {g g' G G' : ι → E → A} (h : IsCloseBoundedPair k S w g g') (h1 : ∀ i y, G i y = g i y)
    (h2 : ∀ i y, G' i y = g' i y) : IsCloseBoundedPair k S w G G' :=
  ⟨hasUniformDerivBounds_congr h.1 h1, hasUniformDerivBounds_congr h.2.1 h2, hasUniformDerivBounds_congr h.2.2 (fun i y => by rw [h1, h2])⟩

theorem isCloseBoundedPair_add {g g' h h' : ι → E → A} (hg : IsCloseBoundedPair k S w g g') (hh : IsCloseBoundedPair k S w h h') :
    IsCloseBoundedPair k S w (fun i y => g i y + h i y) (fun i y => g' i y + h' i y) :=
  ⟨hasUniformDerivBounds_add hg.1 hh.1, hasUniformDerivBounds_add hg.2.1 hh.2.1,
    hasUniformDerivBounds_congr (hasUniformDerivBounds_add hg.2.2 hh.2.2) (fun _ _ => add_sub_add_comm _ _ _ _)⟩

theorem isCloseBoundedPair_sub {g g' h h' : ι → E → A} (hg : IsCloseBoundedPair k S w g g') (hh : IsCloseBoundedPair k S w h h') :
    IsCloseBoundedPair k S w (fun i y => g i y - h i y) (fun i y => g' i y - h' i y) :=
  ⟨hasUniformDerivBounds_sub hg.1 hh.1, hasUniformDerivBounds_sub hg.2.1 hh.2.1,
    hasUniformDerivBounds_congr (hasUniformDerivBounds_sub hg.2.2 hh.2.2) (fun _ _ => sub_sub_sub_comm _ _ _ _)⟩

theorem isCloseBoundedPair_sum {n : ℕ} (hw : ∀ i, 0 ≤ w i) (G G' : Fin n → ι → E → A)
    (h : ∀ a, IsCloseBoundedPair k S w (G a) (G' a)) :
    IsCloseBoundedPair k S w (fun i y => ∑ a, G a i y) (fun i y => ∑ a, G' a i y) :=
  ⟨hasUniformDerivBounds_sum G (fun _ => zero_le_one) (fun a => (h a).1),
    hasUniformDerivBounds_sum G' (fun _ => zero_le_one) (fun a => (h a).2.1),
    hasUniformDerivBounds_congr (hasUniformDerivBounds_sum (fun a i y => G a i y - G' a i y) hw (fun a => (h a).2.2))
      (fun _ _ => by rw [Finset.sum_sub_distrib])⟩

theorem isCloseBoundedPair_clm_apply {g g' : ι → E → A} (L : A →L[ℝ] B) (h : IsCloseBoundedPair k S w g g') :
    IsCloseBoundedPair k S w (fun i y => L (g i y)) (fun i y => L (g' i y)) :=
  ⟨hasUniformDerivBounds_clm_apply L h.1, hasUniformDerivBounds_clm_apply L h.2.1, hasUniformDerivBounds_congr (hasUniformDerivBounds_clm_apply L h.2.2) (fun _ _ => by rw [map_sub])⟩

theorem isCloseBoundedPair_bilinear_apply {g g' : ι → E → A} {h h' : ι → E → B} (L : A →L[ℝ] B →L[ℝ] D)
    (hg : IsCloseBoundedPair k S w g g') (hh : IsCloseBoundedPair k S w h h') :
    IsCloseBoundedPair k S w (fun i y => L (g i y) (h i y)) (fun i y => L (g' i y) (h' i y)) :=
  ⟨hasUniformDerivBounds_mono (hasUniformDerivBounds_bilinear_apply L hg.1 hh.1) le_rfl (fun _ => by simp),
    hasUniformDerivBounds_mono (hasUniformDerivBounds_bilinear_apply L hg.2.1 hh.2.1) le_rfl (fun _ => by simp),
    hasUniformDerivBounds_congr (hasUniformDerivBounds_add (hasUniformDerivBounds_mono (hasUniformDerivBounds_bilinear_apply L hg.2.2 hh.1) le_rfl (fun _ => by simp))
      (hasUniformDerivBounds_mono (hasUniformDerivBounds_bilinear_apply L hg.2.1 hh.2.2) le_rfl (fun _ => by simp)))
      (fun _ _ => by simp only [map_sub, ContinuousLinearMap.sub_apply]; abel)⟩

theorem isCloseBoundedPair_fderiv {g g' : ι → E → A} (h : IsCloseBoundedPair (k + 1) S w g g') :
    IsCloseBoundedPair k S w (fun i => fderiv ℝ (g i)) (fun i => fderiv ℝ (g' i)) := by
  refine ⟨((hasUniformDerivBounds_succ_iff_fderiv g).1 h.1).2, ((hasUniformDerivBounds_succ_iff_fderiv g').1 h.2.1).2, ?_⟩
  refine hasUniformDerivBounds_congr_eventuallyEq ((hasUniformDerivBounds_succ_iff_fderiv _).1 h.2.2).2 (fun i x hx => ?_)
  filter_upwards [h.1.1 i x hx, h.2.1.1 i x hx] with y hy hy'
  exact (fderiv_sub (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))).symm

def singleCLM {n : ℕ} (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (a : Fin n) :
    W →L[ℝ] PiLp 2 (fun _ : Fin n => W) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => W)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin n => W) a

theorem toLp_eq_sum_singleCLM {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (v : Fin n → W) :
    (WithLp.toLp 2 v : PiLp 2 (fun _ : Fin n => W)) = ∑ a, singleCLM W a (v a) := by
  ext b
  simp [singleCLM, Pi.single_apply]

theorem isCloseBoundedPair_toLp {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (hw : ∀ i, 0 ≤ w i)
    (G G' : Fin n → ι → E → W) (h : ∀ a, IsCloseBoundedPair k S w (G a) (G' a)) :
    IsCloseBoundedPair k S w (fun i y => (WithLp.toLp 2 (fun a => G a i y) : PiLp 2 (fun _ : Fin n => W)))
      (fun i y => (WithLp.toLp 2 (fun a => G' a i y) : PiLp 2 (fun _ : Fin n => W))) :=
  isCloseBoundedPair_congr (isCloseBoundedPair_sum hw _ _ (fun a => isCloseBoundedPair_clm_apply (singleCLM W a) (h a))) (fun _ _ => toLp_eq_sum_singleCLM _)
    (fun _ _ => toLp_eq_sum_singleCLM _)

theorem exists_norm_sub_le_of_isCloseBoundedPair {g g' : ι → E → A} (h : IsCloseBoundedPair 0 S w g g') :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, ‖g i x - g' i x‖ ≤ C * w i := by
  obtain ⟨C, hC, hb⟩ := h.2.2.2
  exact ⟨C, hC, fun i x hx => by simpa using hb i x hx 0 le_rfl⟩

end
end FrameFunctionCloseness
end MonopoleEquations
