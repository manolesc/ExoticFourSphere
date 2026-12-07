import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
open scoped Quaternion ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace BundleRestriction
variable {r s s' : ℕ} (σ : Fin s' → Fin s)

def mergeAmbientAlongRestriction (h' : GaugeAmbientAlgebra r s') (h : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s := (h'.1, Function.extend σ h'.2 h.2)
def mergeSpinGaugeAlongRestriction (k' : SpinGaugeMonoid r s') (k : SpinGaugeMonoid r s) : SpinGaugeMonoid r s := (k'.1, k'.2.1, mergeAmbientAlongRestriction σ k'.2.2 k.2.2)

theorem extend_mul {α : Type} [Mul α] (f₁ f₂ : Fin s' → α) (g₁ g₂ : Fin s → α) :
    Function.extend σ (f₁ * f₂) (g₁ * g₂) = Function.extend σ f₁ g₁ * Function.extend σ f₂ g₂ := by
  funext c; simp only [Function.extend_def, Pi.mul_apply]; split_ifs <;> rfl
theorem extend_star {α : Type} [Star α] (f : Fin s' → α) (g : Fin s → α) :
    Function.extend σ (star f) (star g) = star (Function.extend σ f g) := by
  funext c; simp only [Function.extend_def, Pi.star_apply]; split_ifs <;> rfl
theorem extend_one {α : Type} [One α] : Function.extend σ (1 : Fin s' → α) (1 : Fin s → α) = 1 := by
  funext c; simp only [Function.extend_def, Pi.one_apply]; split_ifs <;> rfl
theorem extend_comp_self (hσ : Function.Injective σ) {α : Type} (f : Fin s → α) :
    Function.extend σ (f ∘ σ) f = f := by
  funext c
  by_cases h : ∃ a, σ a = c
  · obtain ⟨_, rfl⟩ := h; exact hσ.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ h
theorem extend_comp (hσ : Function.Injective σ) {α : Type} (f : Fin s' → α) (g : Fin s → α) :
    Function.extend σ f g ∘ σ = f := funext fun a => hσ.extend_apply _ _ _

variable {σ}
theorem gaugeAmbientAlgebra_restrict_mul (g h : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.restrict σ (g * h) = GaugeAmbientAlgebra.restrict σ g * GaugeAmbientAlgebra.restrict σ h := rfl
theorem gaugeAmbientAlgebra_restrict_star (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.restrict σ (star g) = star (GaugeAmbientAlgebra.restrict σ g) := rfl
theorem gaugeAmbientAlgebra_restrict_one : GaugeAmbientAlgebra.restrict σ (1 : GaugeAmbientAlgebra r s) = 1 := rfl
theorem spinGaugeMonoid_restrict_mul (g h : SpinGaugeMonoid r s) : SpinGaugeMonoid.restrict σ (g * h) = SpinGaugeMonoid.restrict σ g * SpinGaugeMonoid.restrict σ h := rfl
theorem spinGaugeMonoid_restrict_star (g : SpinGaugeMonoid r s) : SpinGaugeMonoid.restrict σ (star g) = star (SpinGaugeMonoid.restrict σ g) := rfl
theorem spinGaugeMonoid_restrict_one : SpinGaugeMonoid.restrict σ (1 : SpinGaugeMonoid r s) = 1 := rfl

theorem mergeAmbientAlongRestriction_mul (g₁' g₂' : GaugeAmbientAlgebra r s') (g₁ g₂ : GaugeAmbientAlgebra r s) :
    mergeAmbientAlongRestriction σ (g₁' * g₂') (g₁ * g₂) = mergeAmbientAlongRestriction σ g₁' g₁ * mergeAmbientAlongRestriction σ g₂' g₂ := by
  simp only [mergeAmbientAlongRestriction, Prod.fst_mul, Prod.snd_mul, extend_mul]; rfl
theorem mergeAmbientAlongRestriction_star (g' : GaugeAmbientAlgebra r s') (g : GaugeAmbientAlgebra r s) : mergeAmbientAlongRestriction σ (star g') (star g) = star (mergeAmbientAlongRestriction σ g' g) := by
  simp only [mergeAmbientAlongRestriction, Prod.fst_star, Prod.snd_star, extend_star]; rfl
theorem mergeAmbientAlongRestriction_one : mergeAmbientAlongRestriction σ (1 : GaugeAmbientAlgebra r s') (1 : GaugeAmbientAlgebra r s) = 1 := by
  simp only [mergeAmbientAlongRestriction, Prod.fst_one, Prod.snd_one, extend_one]; rfl
theorem mergeSpinGaugeAlongRestriction_mul (g₁' g₂' : SpinGaugeMonoid r s') (g₁ g₂ : SpinGaugeMonoid r s) :
    mergeSpinGaugeAlongRestriction σ (g₁' * g₂') (g₁ * g₂) = mergeSpinGaugeAlongRestriction σ g₁' g₁ * mergeSpinGaugeAlongRestriction σ g₂' g₂ := by
  simp only [mergeSpinGaugeAlongRestriction, Prod.fst_mul, Prod.snd_mul, mergeAmbientAlongRestriction_mul]; rfl
theorem mergeSpinGaugeAlongRestriction_star (g' : SpinGaugeMonoid r s') (g : SpinGaugeMonoid r s) : mergeSpinGaugeAlongRestriction σ (star g') (star g) = star (mergeSpinGaugeAlongRestriction σ g' g) := by
  simp only [mergeSpinGaugeAlongRestriction, Prod.fst_star, Prod.snd_star, mergeAmbientAlongRestriction_star]; rfl
theorem mergeSpinGaugeAlongRestriction_one : mergeSpinGaugeAlongRestriction σ (1 : SpinGaugeMonoid r s') (1 : SpinGaugeMonoid r s) = 1 := by
  simp only [mergeSpinGaugeAlongRestriction, Prod.fst_one, Prod.snd_one, mergeAmbientAlongRestriction_one]; rfl

theorem restrict_mergeAmbientAlongRestriction (hσ : Function.Injective σ) (g' : GaugeAmbientAlgebra r s') (g : GaugeAmbientAlgebra r s) :
    GaugeAmbientAlgebra.restrict σ (mergeAmbientAlongRestriction σ g' g) = g' := by
  simp only [GaugeAmbientAlgebra.restrict, mergeAmbientAlongRestriction, extend_comp σ hσ]
theorem restrict_mergeSpinGaugeAlongRestriction (hσ : Function.Injective σ) (g' : SpinGaugeMonoid r s') (g : SpinGaugeMonoid r s) :
    SpinGaugeMonoid.restrict σ (mergeSpinGaugeAlongRestriction σ g' g) = g' := by
  simp only [SpinGaugeMonoid.restrict, mergeSpinGaugeAlongRestriction, restrict_mergeAmbientAlongRestriction hσ]
theorem mergeAmbientAlongRestriction_restrict_self (hσ : Function.Injective σ) (g : GaugeAmbientAlgebra r s) : mergeAmbientAlongRestriction σ (GaugeAmbientAlgebra.restrict σ g) g = g := by
  simp only [GaugeAmbientAlgebra.restrict, mergeAmbientAlongRestriction, extend_comp_self σ hσ]
theorem mergeSpinGaugeAlongRestriction_restrict_self (hσ : Function.Injective σ) (g : SpinGaugeMonoid r s) : mergeSpinGaugeAlongRestriction σ (SpinGaugeMonoid.restrict σ g) g = g := by
  simp only [SpinGaugeMonoid.restrict, mergeSpinGaugeAlongRestriction, mergeAmbientAlongRestriction_restrict_self hσ]
theorem mergeAmbientAlongRestriction_snd_of_not_mem_range {g' : GaugeAmbientAlgebra r s'} {g : GaugeAmbientAlgebra r s} {c : Fin s} (hc : c ∉ Set.range σ) :
    (mergeAmbientAlongRestriction σ g' g).2 c = g.2 c := Function.extend_apply' _ _ _ (by simpa using hc)

theorem map_mem_unitary {M N : Type} [Monoid M] [StarMul M] [Monoid N] [StarMul N] (f : M → N)
    (hm : ∀ a b, f (a * b) = f a * f b) (hs : ∀ a, f (star a) = star (f a)) (h1 : f 1 = 1)
    {a : M} (ha : a ∈ unitary M) : f a ∈ unitary N := by
  rw [Unitary.mem_iff] at ha ⊢
  rw [← hs, ← hm, ← hm, ha.1, ha.2, h1]; exact ⟨rfl, rfl⟩
theorem binary_map_mem_unitary {M M' N : Type} [Monoid M] [StarMul M] [Monoid M'] [StarMul M'] [Monoid N]
    [StarMul N] (f : M → M' → N)
    (hm : ∀ a b a' b', f (a * b) (a' * b') = f a a' * f b b')
    (hs : ∀ a a', f (star a) (star a') = star (f a a')) (h1 : f 1 1 = 1)
    {a : M} {a' : M'} (ha : a ∈ unitary M) (ha' : a' ∈ unitary M') : f a a' ∈ unitary N := by
  rw [Unitary.mem_iff] at ha ha' ⊢
  rw [← hs, ← hm, ← hm, ha.1, ha.2, ha'.1, ha'.2, h1]; exact ⟨rfl, rfl⟩

theorem spinGaugeMonoid_restrict_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : SpinGaugeMonoid.restrict σ k ∈ unitary (SpinGaugeMonoid r s') :=
  map_mem_unitary _ spinGaugeMonoid_restrict_mul spinGaugeMonoid_restrict_star spinGaugeMonoid_restrict_one hk
theorem gaugeAmbientAlgebra_restrict_mem_unitary {k : GaugeAmbientAlgebra r s} (hk : k ∈ unitary (GaugeAmbientAlgebra r s)) : GaugeAmbientAlgebra.restrict σ k ∈ unitary (GaugeAmbientAlgebra r s') :=
  map_mem_unitary _ gaugeAmbientAlgebra_restrict_mul gaugeAmbientAlgebra_restrict_star gaugeAmbientAlgebra_restrict_one hk
theorem mergeSpinGaugeAlongRestriction_mem_unitary {k' : SpinGaugeMonoid r s'} {k : SpinGaugeMonoid r s} (hk' : k' ∈ unitary (SpinGaugeMonoid r s'))
    (hk : k ∈ unitary (SpinGaugeMonoid r s)) : mergeSpinGaugeAlongRestriction σ k' k ∈ unitary (SpinGaugeMonoid r s) :=
  binary_map_mem_unitary _ mergeSpinGaugeAlongRestriction_mul mergeSpinGaugeAlongRestriction_star mergeSpinGaugeAlongRestriction_one hk' hk
theorem mergeAmbientAlongRestriction_mem_unitary {k' : GaugeAmbientAlgebra r s'} {k : GaugeAmbientAlgebra r s} (hk' : k' ∈ unitary (GaugeAmbientAlgebra r s'))
    (hk : k ∈ unitary (GaugeAmbientAlgebra r s)) : mergeAmbientAlongRestriction σ k' k ∈ unitary (GaugeAmbientAlgebra r s) :=
  binary_map_mem_unitary _ mergeAmbientAlongRestriction_mul mergeAmbientAlongRestriction_star mergeAmbientAlongRestriction_one hk' hk

theorem contDiff_gaugeAmbientAlgebra_restrict : ContDiff ℝ ∞ (GaugeAmbientAlgebra.restrict σ : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s') := by
  unfold GaugeAmbientAlgebra.restrict
  refine contDiff_fst.prodMk (contDiff_pi.2 fun i => ?_)
  exact (contDiff_apply ℝ ℂ (σ i)).comp contDiff_snd
theorem contDiff_spinGaugeMonoid_restrict : ContDiff ℝ ∞ (SpinGaugeMonoid.restrict σ : SpinGaugeMonoid r s → SpinGaugeMonoid r s') := by
  unfold SpinGaugeMonoid.restrict
  exact contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_gaugeAmbientAlgebra_restrict.comp contDiff_snd.snd))
theorem contDiff_mergeAmbientAlongRestriction : ContDiff ℝ ∞ (fun p : GaugeAmbientAlgebra r s' × GaugeAmbientAlgebra r s => mergeAmbientAlongRestriction σ p.1 p.2) := by
  unfold mergeAmbientAlongRestriction
  refine contDiff_fst.fst.prodMk (contDiff_pi.2 fun c => ?_)
  by_cases h : ∃ a, σ a = c
  · simp only [Function.extend_def, h, dite_true]
    exact (contDiff_apply ℝ ℂ _).comp contDiff_fst.snd
  · simp only [Function.extend_def, h, dite_false]
    exact (contDiff_apply ℝ ℂ c).comp contDiff_snd.snd
theorem contDiff_mergeSpinGaugeAlongRestriction : ContDiff ℝ ∞ (fun p : SpinGaugeMonoid r s' × SpinGaugeMonoid r s => mergeSpinGaugeAlongRestriction σ p.1 p.2) := by
  unfold mergeSpinGaugeAlongRestriction
  exact contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
    (contDiff_mergeAmbientAlongRestriction.comp (contDiff_fst.snd.snd.prodMk contDiff_snd.snd.snd)))

end BundleRestriction
end MonopoleEquations
