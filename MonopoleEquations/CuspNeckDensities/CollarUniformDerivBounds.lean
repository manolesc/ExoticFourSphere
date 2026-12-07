import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem hasUniformDerivBounds_const (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (hc : ∃ C, ∀ i, ‖c i‖ ≤ C * w i)
    (hw : ∀ i, 0 ≤ w i) : HasUniformDerivBounds k S w fun i (_ : E) => c i :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).1 c hc hw
theorem hasUniformDerivBounds_affine (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (L : ι → (E →L[ℝ] A))
    (h : ∃ C, ∀ i, ‖L i‖ ≤ C * w i ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) :
    HasUniformDerivBounds k S w fun i x => c i + L i x :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.1 c L h hw
theorem hasUniformDerivBounds_mono {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (w' : ι → ℝ) (k' : ℕ)
    (h : HasUniformDerivBounds k S w g) (hk : k' ≤ k) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, w i ≤ C * w' i) : HasUniformDerivBounds k' S w' g :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w').2.2.1 g k' S h hk (fun _ => le_rfl)
    ⟨C, hC, fun i _ => hw i⟩
theorem hasUniformDerivBounds_congr {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (g' : ι → E → A)
    (h : HasUniformDerivBounds k S w g) (he : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.1 g g' h he
theorem hasUniformDerivBounds_reindex {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} {κ : Type} (p : κ → ι)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k (S ∘ p) (w ∘ p) (g ∘ p) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.1 g p h
theorem hasUniformDerivBounds_add {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) :=
  ((hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').1
theorem hasUniformDerivBounds_sub {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x - g' i x) :=
  ((hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').2
theorem hasUniformDerivBounds_clm_comp {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (L : A →L[ℝ] B)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S w fun i x => L (g i x) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) (D := B) k S w w).2.2.2.2.2.2.2.2.2.1 g L h
theorem hasUniformDerivBounds_smul {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (c : ι → ℝ)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S (fun i => |c i| * w i) fun i x => c i • g i x :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.1 g c h
theorem hasUniformDerivBounds_prod_mk {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w h) : HasUniformDerivBounds k S w fun i x => (g i x, h i x) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) (D := B) k S w w).2.2.2.2.2.2.2.2.2.2.2.1 g h hg hh
theorem hasUniformDerivBounds_bilinear {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w' h) :
    HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) (D := D) k S w w').2.2.2.2.2.2.2.2.2.2.2.2.1 g h L hg hh
theorem hasUniformDerivBounds_fderiv {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (h : HasUniformDerivBounds (k + 1) S w g) :
    HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) :=
  (((hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g).mp h).2
theorem exists_norm_le_of_hasUniformDerivBounds {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (h : HasUniformDerivBounds k S w g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, ‖g i x‖ ≤ C * w i := by
  obtain ⟨C, hC, hb⟩ := h.2
  exact ⟨C, hC, fun i x hx => by simpa [norm_iteratedFDeriv_zero] using hb i x hx 0 (Nat.zero_le _)⟩
end

section
variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
theorem hasUniformDerivBounds_comp [hC : Fact UniformDerivBoundsClosedUnderComp] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} (S' : ι → Set A)
    (F : ι → A → B) (h : ι → E → A) (hF : HasUniformDerivBounds (k + 1) S' w F) (hm : ∀ i, MapsTo (h i) (S i) (S' i))
    (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hd : HasUniformDerivBounds k S 1 fun i => fderiv ℝ (h i)) :
    HasUniformDerivBounds (k + 1) S w fun i => F i ∘ h i :=
  (hC.out (ι := ι) (E := E) (A := A) (B := B) k S w).1 S' F h hF hm hs hd
end

section
variable [hC : Fact UniformDerivBoundsClosedUnderComp] {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem hasUniformDerivBounds_comp_of_isCompact {k : ℕ} {S : ι → Set E} (K : Set ℝ) (F : ℝ → ℝ) (hK : IsCompact K)
    (hF : ∀ y ∈ K, IsSmoothNear F y) (g : ι → E → ℝ) (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, ∀ x ∈ S i, g i x ∈ K) :
    HasUniformDerivBounds k S 1 fun i x => F (g i x) :=
  ((hC.out (ι := ι) (E := E) (A := ℝ) (B := ℝ) k S 1).2.1 K F g g hK hF hg (fun i x hx => hm i x hx)).1
end

section
variable [hF : Fact UniformDerivBoundsSpecialFunctions] {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem hasUniformDerivBounds_log {k : ℕ} {S : ι → Set E} (c : ℝ) (hc : 0 < c) (g : ι → E → ℝ) (hg : HasUniformDerivBounds k S 1 g)
    (hl : ∀ i, ∀ x ∈ S i, c ≤ g i x) : HasUniformDerivBounds k S 1 fun i x => Real.log (g i x) :=
  ((hF.out (ι := ι) (E := E) k S 1 c hc).1 g hg hl).1
theorem hasUniformDerivBounds_inv {k : ℕ} {S : ι → Set E} (c : ℝ) (hc : 0 < c) (g : ι → E → ℝ) (hg : HasUniformDerivBounds k S 1 g)
    (hl : ∀ i, ∀ x ∈ S i, c ≤ g i x) : HasUniformDerivBounds k S 1 fun i x => (g i x)⁻¹ :=
  ((hF.out (ι := ι) (E := E) k S 1 c hc).1 g hg hl).2.1
theorem hasUniformDerivBounds_exp {k : ℕ} {S : ι → Set E} (g : ι → E → ℝ) (hg : HasUniformDerivBounds k S 1 g) :
    HasUniformDerivBounds k S 1 fun i x => Real.exp (g i x) :=
  (hF.out (ι := ι) (E := E) k S 1 1 one_pos).2.1 g hg
end

end MonopoleEquations.NeckCollarCharts
