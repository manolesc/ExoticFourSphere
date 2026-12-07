import MonopoleEquations.CuspNeckDensities.NeckDiscChartHolomorphy
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E}

theorem hasUniformDerivBounds_const [Fact UniformDerivBoundsClosedUnderAlgebra] (c : ι → A) (C : ℝ) (hc : ∀ i, ‖c i‖ ≤ C) : HasUniformDerivBounds k S 1 (fun i _ => c i) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := ℝ) (D := ℝ) k S 1 1).1 c ⟨C, fun i => by simpa using hc i⟩
    (fun _ => zero_le_one)

theorem hasUniformDerivBounds_affine [Fact UniformDerivBoundsClosedUnderAlgebra] (c : ι → A) (L : ι → (E →L[ℝ] A)) (C : ℝ)
    (h : ∀ i, ‖L i‖ ≤ C ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C) : HasUniformDerivBounds k S 1 (fun i x => c i + L i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := ℝ) (D := ℝ) k S 1 1).2.1 c L ⟨C, fun i => by simpa using h i⟩
    (fun _ => zero_le_one)

theorem hasUniformDerivBounds_congr [Fact UniformDerivBoundsClosedUnderAlgebra] {g g' : ι → E → A} (h : HasUniformDerivBounds k S 1 g) (e : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) :
    HasUniformDerivBounds k S 1 g' := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := ℝ) (D := ℝ) k S 1 1).2.2.2.1 g g' h e

theorem hasUniformDerivBounds_reindex [Fact UniformDerivBoundsClosedUnderAlgebra] {κ : Type} {g : ι → E → A} (p : κ → ι) (h : HasUniformDerivBounds k S 1 g) :
    HasUniformDerivBounds k (S ∘ p) 1 (g ∘ p) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := ℝ) (D := ℝ) k S 1 1).2.2.2.2.1 g p h

theorem hasUniformDerivBounds_add [Fact UniformDerivBoundsClosedUnderAlgebra] {g g' : ι → E → A} (h : HasUniformDerivBounds k S 1 g) (h' : HasUniformDerivBounds k S 1 g') :
    HasUniformDerivBounds k S 1 (fun i x => g i x + g' i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact ((H (ι := ι) (E := E) (A := A) (B := ℝ) (D := ℝ) k S 1 1).2.2.2.2.2.2.2.1 g g' h h').1

theorem hasUniformDerivBounds_sub [Fact UniformDerivBoundsClosedUnderAlgebra] {g g' : ι → E → A} (h : HasUniformDerivBounds k S 1 g) (h' : HasUniformDerivBounds k S 1 g') :
    HasUniformDerivBounds k S 1 (fun i x => g i x - g' i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact ((H (ι := ι) (E := E) (A := A) (B := ℝ) (D := ℝ) k S 1 1).2.2.2.2.2.2.2.1 g g' h h').2

theorem hasUniformDerivBounds_continuousLinearMap_comp [Fact UniformDerivBoundsClosedUnderAlgebra] {g : ι → E → A} (L : A →L[ℝ] B) (h : HasUniformDerivBounds k S 1 g) :
    HasUniformDerivBounds k S 1 (fun i x => L (g i x)) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := B) (D := ℝ) k S 1 1).2.2.2.2.2.2.2.2.2.1 g L h

theorem hasUniformDerivBounds_prod [Fact UniformDerivBoundsClosedUnderAlgebra] {g : ι → E → A} {g' : ι → E → B} (h : HasUniformDerivBounds k S 1 g) (h' : HasUniformDerivBounds k S 1 g') :
    HasUniformDerivBounds k S 1 (fun i x => (g i x, g' i x)) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := B) (D := ℝ) k S 1 1).2.2.2.2.2.2.2.2.2.2.2.1 g g' h h'

theorem hasUniformDerivBounds_mul [Fact UniformDerivBoundsClosedUnderAlgebra] {g g' : ι → E → ℝ} (h : HasUniformDerivBounds k S 1 g) (h' : HasUniformDerivBounds k S 1 g') :
    HasUniformDerivBounds k S 1 (fun i x => g i x * g' i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  have := (H (ι := ι) (E := E) (A := ℝ) (B := ℝ) (D := ℝ) k S 1 1).2.2.2.2.2.2.2.2.2.2.2.2.1 g g'
    (ContinuousLinearMap.mul ℝ ℝ) h h'
  have e : (fun i : ι => (1 : ι → ℝ) i * (1 : ι → ℝ) i) = 1 := by funext i; simp
  rw [e] at this
  exact this

theorem hasUniformDerivBounds_fderiv [Fact UniformDerivBoundsClosedUnderAlgebra] {g : ι → E → A} (h : HasUniformDerivBounds (k + 1) S 1 g) : HasUniformDerivBounds k S 1 (fun i => fderiv ℝ (g i)) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (((H (ι := ι) (E := E) (A := A) (B := ℝ) (D := ℝ) k S 1 1).2.2.2.2.2.2.2.2.2.2.2.2.2 g).1 h).2

theorem hasUniformDerivBounds_exp [Fact UniformDerivBoundsSpecialFunctions] {g : ι → E → ℝ} (h : HasUniformDerivBounds k S 1 g) : HasUniformDerivBounds k S 1 (fun i x => Real.exp (g i x)) := by
  have H : UniformDerivBoundsSpecialFunctions := @Fact.out UniformDerivBoundsSpecialFunctions _
  unfold UniformDerivBoundsSpecialFunctions at H
  exact (H (ι := ι) (E := E) k S 1 1 one_pos).2.1 g h

theorem hasUniformDerivBounds_log [Fact UniformDerivBoundsSpecialFunctions] {g : ι → E → ℝ} {c : ℝ} (hc : 0 < c) (h : HasUniformDerivBounds k S 1 g) (hg : ∀ i, ∀ x ∈ S i, c ≤ g i x) :
    HasUniformDerivBounds k S 1 (fun i x => Real.log (g i x)) := by
  have H : UniformDerivBoundsSpecialFunctions := @Fact.out UniformDerivBoundsSpecialFunctions _
  unfold UniformDerivBoundsSpecialFunctions at H
  exact ((H (ι := ι) (E := E) k S 1 c hc).1 g h hg).1

theorem hasUniformDerivBounds_inv [Fact UniformDerivBoundsSpecialFunctions] {g : ι → E → ℝ} {c : ℝ} (hc : 0 < c) (h : HasUniformDerivBounds k S 1 g) (hg : ∀ i, ∀ x ∈ S i, c ≤ g i x) :
    HasUniformDerivBounds k S 1 (fun i x => (g i x)⁻¹) := by
  have H : UniformDerivBoundsSpecialFunctions := @Fact.out UniformDerivBoundsSpecialFunctions _
  unfold UniformDerivBoundsSpecialFunctions at H
  exact ((H (ι := ι) (E := E) k S 1 c hc).1 g h hg).2.1

theorem hasUniformDerivBounds_comp [Fact UniformDerivBoundsClosedUnderComp] {S' : ι → Set A} {F : ι → A → B} {h : ι → E → A} (hF : HasUniformDerivBounds (k + 1) S' 1 F)
    (hm : ∀ i, MapsTo (h i) (S i) (S' i)) (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x)
    (hd : HasUniformDerivBounds k S 1 (fun i => fderiv ℝ (h i))) : HasUniformDerivBounds (k + 1) S 1 (fun i => F i ∘ h i) := by
  have H : UniformDerivBoundsClosedUnderComp := @Fact.out UniformDerivBoundsClosedUnderComp _
  unfold UniformDerivBoundsClosedUnderComp at H
  exact (H (ι := ι) (E := E) (A := A) (B := B) k S 1).1 S' F h hF hm hs hd

theorem hasUniformDerivBounds_comp_of_isCompact [Fact UniformDerivBoundsClosedUnderComp] [FiniteDimensional ℝ A] {K : Set A} {F : A → B} {g : ι → E → A} (hK : IsCompact K)
    (hF : ∀ y ∈ K, IsSmoothNear F y) (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, MapsTo (g i) (S i) K) :
    HasUniformDerivBounds k S 1 (fun i => F ∘ g i) := by
  have H : UniformDerivBoundsClosedUnderComp := @Fact.out UniformDerivBoundsClosedUnderComp _
  unfold UniformDerivBoundsClosedUnderComp at H
  exact ((H (ι := ι) (E := E) (A := A) (B := B) k S 1).2.1 K F g g hK hF hg hm).1
end

end MonopoleEquations.LongNeckCharts
