import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsWeightedCalculus
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace UniformDerivBoundsCalculus

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasUniformDerivBounds_congr_eventuallyEq [Fact UniformDerivBoundsClosedUnderAlgebra] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E}
    {w : ι → ℝ} {g g' : ι → E → A} (hg : HasUniformDerivBounds k S w g) (h : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) :
    HasUniformDerivBounds k S w g' := by
  have ha := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; unfold UniformDerivBoundsClosedUnderAlgebra at ha
  exact (ha (B := A) (D := A) k S w w).2.2.2.1 g g' hg h

theorem hasUniformDerivBounds_of_succ [Fact UniformDerivBoundsClosedUnderAlgebra] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E}
    {w : ι → ℝ} {g : ι → E → A} (hg : HasUniformDerivBounds (k + 1) S w g) : HasUniformDerivBounds k S w g := by
  have ha := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; unfold UniformDerivBoundsClosedUnderAlgebra at ha
  exact (ha (B := A) (D := A) (k + 1) S w w).2.2.1 g k S hg (Nat.le_succ k) (fun _ => subset_rfl)
    ⟨1, zero_le_one, fun i _ => by simp⟩

theorem hasUniformDerivBounds_succ_iff [Fact UniformDerivBoundsClosedUnderAlgebra] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E}
    {w : ι → ℝ} {g : ι → E → A} :
    HasUniformDerivBounds (k + 1) S w g ↔ HasUniformDerivBounds 0 S w g ∧ HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) := by
  have ha := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; unfold UniformDerivBoundsClosedUnderAlgebra at ha
  exact (ha (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g

theorem hasUniformDerivBounds_smul [Fact UniformDerivBoundsClosedUnderAlgebra] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E}
    {w : ι → ℝ} {g : ι → E → A} (c : ι → ℝ) (hg : HasUniformDerivBounds k S w g) :
    HasUniformDerivBounds k S (fun i => |c i| * w i) fun i x => c i • g i x := by
  have ha := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; unfold UniformDerivBoundsClosedUnderAlgebra at ha
  exact (ha (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.1 g c hg

theorem hasUniformDerivBounds_bilinear [Fact UniformDerivBoundsClosedUnderAlgebra] {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D] {k : ℕ} {S : ι → Set E}
    {w w' : ι → ℝ} {g : ι → E → A} {h : ι → E → B} (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g)
    (hh : HasUniformDerivBounds k S w' h) : HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x) := by
  have ha := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; unfold UniformDerivBoundsClosedUnderAlgebra at ha
  exact (ha (A := A) (B := B) (D := D) k S w w').2.2.2.2.2.2.2.2.2.2.2.2.1 g h L hg hh

theorem hasUniformDerivBounds_zero_cexp {S : ι → Set E} (b : ι → ℝ) (h : ι → E → ℂ) (hsm : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x)
    (hre : ∀ i, ∀ x ∈ S i, (h i x).re ≤ b i) :
    HasUniformDerivBounds 0 S (fun i => Real.exp (b i)) fun i x => Complex.exp (h i x) := by
  refine ⟨fun i x hx => (hsm i x hx).mono fun y hy => hy.cexp, 1, zero_le_one, fun i x hx j hj => ?_⟩
  obtain rfl := Nat.le_zero.mp hj
  rw [norm_iteratedFDeriv_zero, Complex.norm_exp, one_mul]
  exact Real.exp_le_exp.mpr (hre i x hx)

theorem hasUniformDerivBounds_succ_cexp_of_le [Fact UniformDerivBoundsClosedUnderAlgebra] {S : ι → Set E} (m : ℕ) (a b : ι → ℝ) (ha0 : ∀ i, 0 ≤ a i) (h : ι → E → ℂ)
    (hsm : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hre : ∀ i, ∀ x ∈ S i, (h i x).re ≤ b i)
    (he : HasUniformDerivBounds m S (fun i => (1 + a i) ^ m * Real.exp (b i)) fun i x => Complex.exp (h i x))
    (hd : HasUniformDerivBounds m S (fun i => 1 + a i) fun i => fderiv ℝ (h i)) :
    HasUniformDerivBounds (m + 1) S (fun i => (1 + a i) ^ (m + 1) * Real.exp (b i)) fun i x => Complex.exp (h i x) := by
  have hb := hasUniformDerivBounds_bilinear (ContinuousLinearMap.lsmul ℝ ℂ) he hd
  refine hasUniformDerivBounds_succ_iff.2 ⟨hasUniformDerivBounds_mono_weight (hasUniformDerivBounds_zero_cexp b h hsm hre) 1 zero_le_one fun i => ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (1 + a i) ^ (m + 1) := one_le_pow₀ (by linarith [ha0 i])
    have h2 := Real.exp_pos (b i)
    nlinarith
  · refine hasUniformDerivBounds_congr_eventuallyEq (hasUniformDerivBounds_mono_weight hb 1 zero_le_one fun i => le_of_eq (by ring)) fun i x hx => ?_
    refine (hsm i x hx).mono fun y hy => ?_
    have hdf : DifferentiableAt ℝ (h i) y := hy.differentiableAt (by simp)
    show fderiv ℝ (fun x => Complex.exp (h i x)) y = _
    rw [hdf.hasFDerivAt.cexp.fderiv]
    simp

theorem hasUniformDerivBounds_cexp [Fact UniformDerivBoundsClosedUnderAlgebra] {S : ι → Set E} (a b : ι → ℝ) (ha0 : ∀ i, 0 ≤ a i) (h : ι → E → ℂ)
    (hsm : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hre : ∀ i, ∀ x ∈ S i, (h i x).re ≤ b i) : ∀ m : ℕ,
    HasUniformDerivBounds m S (fun i => 1 + a i) (fun i => fderiv ℝ (h i)) →
    HasUniformDerivBounds m S (fun i => (1 + a i) ^ m * Real.exp (b i)) fun i x => Complex.exp (h i x)
  | 0, _ => hasUniformDerivBounds_mono_weight (hasUniformDerivBounds_zero_cexp b h hsm hre) 1 zero_le_one fun i => by simp
  | m + 1, hd => hasUniformDerivBounds_succ_cexp_of_le m a b ha0 h hsm hre (hasUniformDerivBounds_cexp a b ha0 h hsm hre m (hasUniformDerivBounds_of_succ hd)) (hasUniformDerivBounds_of_succ hd)

theorem hasUniformDerivBounds_succ_cexp [Fact UniformDerivBoundsClosedUnderAlgebra] {S : ι → Set E} (a b : ι → ℝ) (ha0 : ∀ i, 0 ≤ a i) (h : ι → E → ℂ)
    (hsm : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hre : ∀ i, ∀ x ∈ S i, (h i x).re ≤ b i) (m : ℕ)
    (hd : HasUniformDerivBounds m S (fun i => 1 + a i) (fun i => fderiv ℝ (h i))) :
    HasUniformDerivBounds (m + 1) S (fun i => (1 + a i) ^ (m + 1) * Real.exp (b i)) fun i x => Complex.exp (h i x) :=
  hasUniformDerivBounds_succ_cexp_of_le m a b ha0 h hsm hre (hasUniformDerivBounds_cexp a b ha0 h hsm hre m hd) hd

end UniformDerivBoundsCalculus
end MonopoleEquations
