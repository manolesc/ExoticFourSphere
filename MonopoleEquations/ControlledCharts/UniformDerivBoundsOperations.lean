import MonopoleEquations.ControlledCharts.RealFourSpaceComplexPair
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExpChartDerivBounds
open MonopoleEquations.BubbleGluing

section
variable {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem hasUniformDerivBounds_const [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A)
    (hc : ∃ C, ∀ i, ‖c i‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) : HasUniformDerivBounds k S w fun i _ => c i :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).1 c hc hw

theorem hasUniformDerivBounds_const_add_clm [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (L : ι → (E →L[ℝ] A))
    (hc : ∃ C, ∀ i, ‖L i‖ ≤ C * w i ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) :
    HasUniformDerivBounds k S w fun i x => c i + L i x :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.1 c L hc hw

theorem hasUniformDerivBounds_mono [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k k' : ℕ} {S S' : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A}
    (h : HasUniformDerivBounds k S w g) (hk : k' ≤ k) (hS : ∀ i, S' i ⊆ S i)
    (hw : ∃ C, 0 ≤ C ∧ ∀ i, (S' i).Nonempty → w i ≤ C * w' i) : HasUniformDerivBounds k' S' w' g :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w').2.2.1 g k' S' h hk hS hw

theorem hasUniformDerivBounds_congr [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A}
    (h : HasUniformDerivBounds k S w g) (h' : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.1 g g' h h'

theorem hasUniformDerivBounds_add [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w fun i x => g i x + g' i x :=
  ((hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').1

theorem hasUniformDerivBounds_prodMk [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w h) : HasUniformDerivBounds k S w fun i x => (g i x, h i x) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) (D := B) k S w w).2.2.2.2.2.2.2.2.2.2.2.1 g h hg hh

theorem hasUniformDerivBounds_bilinear [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w' h) :
    HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) (D := D) k S w w').2.2.2.2.2.2.2.2.2.2.2.2.1 g h L hg hh

theorem hasUniformDerivBounds_comp [hU : Fact UniformDerivBoundsClosedUnderComp] [FiniteDimensional ℝ A] (k : ℕ) (S : ι → Set E) (K : Set A) (F : A → B)
    (g : ι → E → A) (hK : IsCompact K) (hF : ∀ y ∈ K, IsSmoothNear F y) (hg : HasUniformDerivBounds k S 1 g)
    (hgm : ∀ i, MapsTo (g i) (S i) K) : HasUniformDerivBounds k S 1 fun i => F ∘ g i :=
  ((hU.out (ι := ι) (E := E) (A := A) (B := B) k S 1).2.1 K F g g hK hF hg hgm).1

theorem hasUniformDerivBounds_comp_sub_comp [hU : Fact UniformDerivBoundsClosedUnderComp] [FiniteDimensional ℝ A] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (K : Set A)
    (F : A → B) (g g' : ι → E → A) (hK : IsCompact K) (hF : ∀ y ∈ K, IsSmoothNear F y) (hg : HasUniformDerivBounds k S 1 g)
    (hgm : ∀ i, MapsTo (g i) (S i) K) (hg' : HasUniformDerivBounds k S 1 g') (hgm' : ∀ i, MapsTo (g' i) (S i) K)
    (hd : HasUniformDerivBounds k S w fun i x => g i x - g' i x) : HasUniformDerivBounds k S w fun i x => F (g i x) - F (g' i x) :=
  ((hU.out (ι := ι) (E := E) (A := A) (B := B) k S w).2.1 K F g g' hK hF hg hgm).2 hg' hgm' hd

theorem hasUniformDerivBounds_cexp [hU : Fact UniformDerivBoundsSpecialFunctions] (k : ℕ) (S : ι → Set E) (a b : ι → ℝ) (h : ι → E → ℂ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hd : HasUniformDerivBounds k S (fun i => 1 + a i) (fun i => fderiv ℝ (h i)))
    (hre : ∀ i, ∀ x ∈ S i, (h i x).re ≤ b i) :
    HasUniformDerivBounds k S (fun i => (1 + a i) ^ k * Real.exp (b i)) fun i x => Complex.exp (h i x) :=
  (hU.out (ι := ι) (E := E) k S 1 1 one_pos).2.2.2.2.2.2 a b h ha hs hd hre
end

end MonopoleEquations.ExpChartDerivBounds
