import MonopoleEquations.BundlePairOrientation.QuaternionNormalization
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionUnitSectionSquareRoot

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {κ : TransitionCocycle 𝒜 ℍ}

theorem map_one_of_isUnitConjugation (hκ : κ.IsUnitConjugation) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    κ a b x 1 = 1 := by
  obtain ⟨p, hp, hpk⟩ := hκ.2 a b x hx
  rw [hpk, mul_one, mul_star_eq_one_of_norm_eq_one hp]

theorem map_mul_of_isUnitConjugation (hκ : κ.IsUnitConjugation) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (y z : ℍ) :
    κ a b x (y * z) = κ a b x y * κ a b x z := by
  obtain ⟨p, hp, hpk⟩ := hκ.2 a b x hx
  simp only [hpk, mul_assoc]
  rw [← mul_assoc (star p) p, star_mul_eq_one_of_norm_eq_one hp, one_mul]

theorem map_star_of_isUnitConjugation (hκ : κ.IsUnitConjugation) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (y : ℍ) :
    κ a b x (star y) = star (κ a b x y) := by
  obtain ⟨p, _, hpk⟩ := hκ.2 a b x hx
  simp only [hpk, star_mul, star_star, mul_assoc]

theorem norm_map_of_isUnitConjugation (hκ : κ.IsUnitConjugation) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (y : ℍ) :
    ‖κ a b x y‖ = ‖y‖ := hκ.1.norm_apply_eq a b x hx y

theorem map_normalize_of_isUnitConjugation (hκ : κ.IsUnitConjugation) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (y : ℍ) :
    κ a b x (normalize y) = normalize (κ a b x y) := by
  simp only [normalize, map_smul, norm_map_of_isUnitConjugation hκ hx]

theorem isSection_one (hκ : κ.IsUnitConjugation) : κ.IsSection fun _ _ => (1 : ℍ) :=
  fun _ _ _ hx => (map_one_of_isUnitConjugation hκ hx).symm

theorem isSection_mul (hκ : κ.IsUnitConjugation) {u v : 𝒜.LocalFamily ℍ} (hu : κ.IsSection u) (hv : κ.IsSection v) :
    κ.IsSection fun a x => u a x * v a x := by
  intro a b x hx
  dsimp only
  rw [hu a b x hx, hv a b x hx, map_mul_of_isUnitConjugation hκ hx]

theorem isSection_star (hκ : κ.IsUnitConjugation) {u : 𝒜.LocalFamily ℍ} (hu : κ.IsSection u) :
    κ.IsSection fun a x => star (u a x) := by
  intro a b x hx
  dsimp only
  rw [hu a b x hx, map_star_of_isUnitConjugation hκ hx]

theorem isSection_add {u v : 𝒜.LocalFamily ℍ} (hu : κ.IsSection u) (hv : κ.IsSection v) :
    κ.IsSection fun a x => u a x + v a x := by
  intro a b x hx
  dsimp only
  rw [hu a b x hx, hv a b x hx, map_add]

theorem isSection_smul {f : 𝒜.LocalFamily ℝ} {u : 𝒜.LocalFamily ℍ} (hf : 𝒜.IsCompatible f) (hu : κ.IsSection u) :
    κ.IsSection fun a x => f a x • u a x := by
  intro a b x hx
  dsimp only
  rw [hu a b x hx, hf a b x hx, map_smul]

theorem isSection_normalize (hκ : κ.IsUnitConjugation) {u : 𝒜.LocalFamily ℍ} (hu : κ.IsSection u) :
    κ.IsSection fun a x => normalize (u a x) := by
  intro a b x hx
  dsimp only
  rw [hu a b x hx, map_normalize_of_isUnitConjugation hκ hx]

theorem isCompatible_norm_of_isSection (hκ : κ.IsUnitConjugation) {u : 𝒜.LocalFamily ℍ} (hu : κ.IsSection u) :
    𝒜.IsCompatible fun a x => ‖u a x‖ := by
  intro a b x hx
  dsimp only
  rw [hu a b x hx, norm_map_of_isUnitConjugation hκ hx]

theorem isSmooth_mul {u v : 𝒜.LocalFamily ℍ} (hu : 𝒜.IsSmooth u) (hv : 𝒜.IsSmooth v) : 𝒜.IsSmooth fun a x => u a x * v a x :=
  fun a => (hu a).mul (hv a)

def quaternionConjCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c y => by ext <;> simp }

theorem isSmooth_star {u : 𝒜.LocalFamily ℍ} (hu : 𝒜.IsSmooth u) : 𝒜.IsSmooth fun a x => star (u a x) :=
  fun a => quaternionConjCLM.contDiff.comp_contDiffOn (hu a)

theorem isSmooth_add {u v : 𝒜.LocalFamily ℍ} (hu : 𝒜.IsSmooth u) (hv : 𝒜.IsSmooth v) : 𝒜.IsSmooth fun a x => u a x + v a x :=
  fun a => (hu a).add (hv a)

theorem isSmooth_smul {f : 𝒜.LocalFamily ℝ} {u : 𝒜.LocalFamily ℍ} (hf : 𝒜.IsSmooth f) (hu : 𝒜.IsSmooth u) :
    𝒜.IsSmooth fun a x => f a x • u a x :=
  fun a => (hf a).smul (hu a)

theorem isSmooth_const (c : ℍ) : 𝒜.IsSmooth fun _ _ => c := fun _ => contDiffOn_const

theorem isSmooth_norm {u : 𝒜.LocalFamily ℍ} (hu : 𝒜.IsSmooth u) (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u a x ≠ 0) :
    𝒜.IsSmooth fun a x => ‖u a x‖ :=
  fun a => (hu a).norm ℝ (h0 a)

theorem isSmooth_normalize {u : 𝒜.LocalFamily ℍ} (hu : 𝒜.IsSmooth u) (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u a x ≠ 0) :
    𝒜.IsSmooth fun a x => normalize (u a x) := by
  intro a
  have h1 : ContDiffOn ℝ ∞ (fun x => ‖u a x‖⁻¹) (𝒜.chartTarget a) :=
    ((hu a).norm ℝ (h0 a)).inv fun x hx => norm_ne_zero_iff.mpr (h0 a x hx)
  exact h1.smul (hu a)

theorem isUnitSection_normalize_add_norm_and_mul_self (hκ : κ.IsUnitConjugation) {u : 𝒜.LocalFamily ℍ} (hu : κ.IsSmoothSection u)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, IsNotNonpositiveReal (u a x)) :
    κ.IsUnitSection (fun a x => normalize (u a x + ‖u a x‖ • (1 : ℍ))) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, normalize (u a x + ‖u a x‖ • (1 : ℍ)) * normalize (u a x + ‖u a x‖ • (1 : ℍ)) =
      normalize (u a x) := by
  have h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u a x ≠ 0 := fun a x hx => ne_zero_of_isNotNonpositiveReal (h a x hx)
  refine ⟨⟨⟨isSmooth_normalize (isSmooth_add hu.1 (isSmooth_smul (isSmooth_norm hu.1 h0) (isSmooth_const 1)))
      (fun a x hx => add_norm_ne_zero_of_isNotNonpositiveReal (h a x hx)),
    isSection_normalize hκ (isSection_add hu.2 (isSection_smul (isCompatible_norm_of_isSection hκ hu.2) (isSection_one hκ)))⟩,
    fun a x hx => norm_normalize (add_norm_ne_zero_of_isNotNonpositiveReal (h a x hx))⟩,
    fun a x hx => normalize_add_norm_mul_self _ (add_norm_ne_zero_of_isNotNonpositiveReal (h a x hx))⟩

end QuaternionUnitSectionSquareRoot
end MonopoleEquations
