import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.EquationCoefficientMaps
open WeightedPuncturedPlane

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem rapidEquivariantSubmodule_ext {σ : W →L[ℝ] W} {u v : rapidEquivariantSubmodule σ} (h : ∀ z ∈ originComplement, u.1 z = v.1 z) : u = v := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · subst hz
    rw [u.2.2.1, v.2.2.1]
  · exact h z hz

theorem rapidEquivariantSubmodule_apply_eq_apply_neg {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) (z : ℂ) : u.1 z = σ (u.1 (-z)) := u.2.2.2 z

theorem rapidEquivariantSubmodule_isRapidlyDecaying {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : IsRapidlyDecaying u.1 := u.2.1

theorem rapidEquivariantSubmodule_differentiableAt {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ u.1 z :=
  (((rapidEquivariantSubmodule_isRapidlyDecaying u 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp))

theorem exists_rapidEquivariantSubmodule_eqOn [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} (f : ℂ → W) (hf : IsRapidlyDecaying f)
    (he : ∀ z ∈ originComplement, f z = σ (f (-z))) : ∃ u : rapidEquivariantSubmodule σ, ∀ z ∈ originComplement, u.1 z = f z := by
  classical
  let g : ℂ → W := fun z => if z = 0 then 0 else f z
  have hg : g ∈ rapidEquivariantSubmodule σ := by
    refine ⟨fun p => ?_, by simp [g], fun z => ?_⟩
    · exact ((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.1 p f g (hf p) (fun z hz => by
        have : z ≠ 0 := hz
        simp [g, this])
    · by_cases hz : z = 0
      · subst hz; simp [g]
      · have h1 : -z ≠ 0 := neg_ne_zero.mpr hz
        simp only [g, if_neg hz, if_neg h1]
        exact he z hz
  exact ⟨⟨g, hg⟩, fun z hz => by
    have : z ≠ 0 := hz
    simp [g, this]⟩

theorem exists_linearMap_rapidEquivariantSubmodule_eqOn {S : Type} [AddCommGroup S] [Module ℝ S] {σ : W →L[ℝ] W} (F : S → ℂ → W)
    (hex : ∀ a, ∃ u : rapidEquivariantSubmodule σ, ∀ z ∈ originComplement, u.1 z = F a z)
    (h1 : ∀ a a', ∀ z ∈ originComplement, F (a + a') z = F a z + F a' z)
    (h2 : ∀ (c : ℝ) a, ∀ z ∈ originComplement, F (c • a) z = c • F a z) :
    ∃ L : S →ₗ[ℝ] rapidEquivariantSubmodule σ, ∀ a, ∀ z ∈ originComplement, (L a).1 z = F a z := by
  choose u hu using hex
  refine ⟨⟨⟨u, fun a a' => rapidEquivariantSubmodule_ext fun z hz => ?_⟩, fun c a => rapidEquivariantSubmodule_ext fun z hz => ?_⟩, hu⟩
  · show (u (a + a')).1 z = (u a).1 z + (u a').1 z
    rw [hu _ z hz, hu _ z hz, hu _ z hz, h1 a a' z hz]
  · show (u (c • a)).1 z = c • (u a).1 z
    rw [hu _ z hz, hu _ z hz, h2 c a z hz]

theorem exists_bilinearMap_rapidEquivariantSubmodule_eqOn {S₁ S₂ : Type} [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₂] [Module ℝ S₂]
    {σ : W →L[ℝ] W} (F : S₁ → S₂ → ℂ → W)
    (hex : ∀ a b, ∃ u : rapidEquivariantSubmodule σ, ∀ z ∈ originComplement, u.1 z = F a b z)
    (h1 : ∀ a a' b, ∀ z ∈ originComplement, F (a + a') b z = F a b z + F a' b z)
    (h2 : ∀ (c : ℝ) a b, ∀ z ∈ originComplement, F (c • a) b z = c • F a b z)
    (h3 : ∀ a b b', ∀ z ∈ originComplement, F a (b + b') z = F a b z + F a b' z)
    (h4 : ∀ (c : ℝ) a b, ∀ z ∈ originComplement, F a (c • b) z = c • F a b z) :
    ∃ Q : S₁ →ₗ[ℝ] S₂ →ₗ[ℝ] rapidEquivariantSubmodule σ, ∀ a b, ∀ z ∈ originComplement, (Q a b).1 z = F a b z := by
  choose u hu using hex
  refine ⟨LinearMap.mk₂ ℝ u (fun a a' b => rapidEquivariantSubmodule_ext fun z hz => ?_) (fun c a b => rapidEquivariantSubmodule_ext fun z hz => ?_)
    (fun a b b' => rapidEquivariantSubmodule_ext fun z hz => ?_) (fun c a b => rapidEquivariantSubmodule_ext fun z hz => ?_), fun a b z hz => ?_⟩
  · show (u (a + a') b).1 z = (u a b).1 z + (u a' b).1 z
    rw [hu _ _ z hz, hu _ _ z hz, hu _ _ z hz, h1 a a' b z hz]
  · show (u (c • a) b).1 z = c • (u a b).1 z
    rw [hu _ _ z hz, hu _ _ z hz, h2 c a b z hz]
  · show (u a (b + b')).1 z = (u a b).1 z + (u a b').1 z
    rw [hu _ _ z hz, hu _ _ z hz, hu _ _ z hz, h3 a b b' z hz]
  · show (u a (c • b)).1 z = c • (u a b).1 z
    rw [hu _ _ z hz, hu _ _ z hz, h4 c a b z hz]
  · exact hu a b z hz
end

theorem exists_continuousBilinearMap_eq {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (Φ : A → B → C) (h1 : ∀ a a' b, Φ (a + a') b = Φ a b + Φ a' b) (h2 : ∀ (c : ℝ) a b, Φ (c • a) b = c • Φ a b)
    (h3 : ∀ a b b', Φ a (b + b') = Φ a b + Φ a b') (h4 : ∀ (c : ℝ) a b, Φ a (c • b) = c • Φ a b) :
    ∃ L : A →L[ℝ] B →L[ℝ] C, ∀ a b, L a b = Φ a b := by
  let M : A →ₗ[ℝ] B →ₗ[ℝ] C := LinearMap.mk₂ ℝ Φ h1 h2 h3 h4
  refine ⟨LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (B →ₗ[ℝ] C) ≃ₗ[ℝ] (B →L[ℝ] C)).toLinearMap ∘ₗ M), fun a b => ?_⟩
  simp [M]

theorem isRapidlyDecaying_apply_of_isScaledDerivBounded [Fact ScaledDerivBoundedCalculus] {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (L : A →L[ℝ] W →L[ℝ] W') {F : ℂ → A} (hF : IsScaledDerivBounded 0 F) {u : ℂ → W} (hu : IsRapidlyDecaying u) :
    IsRapidlyDecaying fun z => L (F z) (u z) := fun p => by
  have := ((Fact.out : ScaledDerivBoundedCalculus) A W W').2.2.2.2.2.1 L 0 p F u hF (hu p)
  rwa [zero_add] at this

theorem exists_rapidEquivariantSubmodule_eqOn_apply [Fact ScaledDerivBoundedCalculus] {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (L : A →L[ℝ] W →L[ℝ] W') {F : ℂ → A} (hF : IsScaledDerivBounded 0 F)
    (he : ∀ z ∈ originComplement, ∀ v, L (F z) (σ v) = σ' (L (F (-z)) v)) (u : rapidEquivariantSubmodule σ) :
    ∃ v : rapidEquivariantSubmodule σ', ∀ z ∈ originComplement, v.1 z = L (F z) (u.1 z) :=
  exists_rapidEquivariantSubmodule_eqOn _ (isRapidlyDecaying_apply_of_isScaledDerivBounded L hF (rapidEquivariantSubmodule_isRapidlyDecaying u)) fun z hz => by
    rw [rapidEquivariantSubmodule_apply_eq_apply_neg u z, he z hz]

end MonopoleEquations.EquationCoefficientMaps
