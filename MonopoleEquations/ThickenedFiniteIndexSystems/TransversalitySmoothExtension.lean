import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.TransversalityCompletedLevels
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace CompletedThickeningTransversality
open InnerProductScale
variable {SX S : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus] [Fact InclusionProperties]

lemma isSmoothExtension_smoothExtension_and_inclusion {σX : InnerProductScale SX} {σ : InnerProductScale S} {F : ℝ → SX → S} (hF : σX.ExtendsSmoothly σ F) {m : ℕ}
    (hm : 8 ≤ m) : σX.IsSmoothExtension σ m F (σX.smoothExtension σ m F) ∧
      ∀ t y, σ.inclusion (m + 1) m (σX.smoothExtension σ (m + 1) F t y) = σX.smoothExtension σ m F t (σX.inclusion (m + 1) m y) := by
  have h := ((Fact.out : SmoothLiftCalculus) SX σX S σ S σ S σ).1 F hF m hm
  exact ⟨h.1, h.2.2⟩

lemma differentiable_smoothExtension {σX : InnerProductScale SX} {σ : InnerProductScale S} {F : ℝ → SX → S} (hF : σX.ExtendsSmoothly σ F) {m : ℕ}
    (hm : 8 ≤ m) (t : ℝ) : Differentiable ℝ (σX.smoothExtension σ m F t) := by
  have h := ((isSmoothExtension_smoothExtension_and_inclusion hF hm).1.1).differentiable (by simp)
  exact h.comp (differentiable_const t |>.prodMk differentiable_id)

lemma smoothExtension_toCompletedLevel {σX : InnerProductScale SX} {σ : InnerProductScale S} {F : ℝ → SX → S} (hF : σX.ExtendsSmoothly σ F) {m : ℕ}
    (hm : 8 ≤ m) (t : ℝ) (u : SX) : σX.smoothExtension σ m F t (σX.toCompletedLevel m u) = σ.toCompletedLevel m (F t u) :=
  (isSmoothExtension_smoothExtension_and_inclusion hF hm).1.2 t u

lemma exists_hasDerivAt_of_extendsSmoothly {σX : InnerProductScale SX} {σ : InnerProductScale S} (hg : σ.IsAdmissible) {F : ℝ → SX → S}
    (hF : σX.ExtendsSmoothly σ F) (t : ℝ) (u v : SX) :
    ∃ y : S, HasDerivAt (fun s : ℝ => σ.toCompletedLevel 0 (F t (u + s • v))) (σ.toCompletedLevel 0 y) 0 := by
  let D : ∀ m, σ.CompletedLevel m := fun m => fderiv ℝ (σX.smoothExtension σ m F t) (σX.toCompletedLevel m u) (σX.toCompletedLevel m v)
  have hcomp : ∀ m, 8 ≤ m → σ.inclusion (m + 1) m (D (m + 1)) = D m := by
    intro m hm
    have hd1 := differentiable_smoothExtension hF (le_trans hm (Nat.le_succ m)) t (σX.toCompletedLevel (m + 1) u)
    have hd0 := differentiable_smoothExtension hF hm t (σX.inclusion (m + 1) m (σX.toCompletedLevel (m + 1) u))
    have e : (fun y => σ.inclusion (m + 1) m (σX.smoothExtension σ (m + 1) F t y)) =
        fun y => σX.smoothExtension σ m F t (σX.inclusion (m + 1) m y) := funext ((isSmoothExtension_smoothExtension_and_inclusion hF hm).2 t)
    have hA := (σ.inclusion (m + 1) m).hasFDerivAt.comp (σX.toCompletedLevel (m + 1) u) hd1.hasFDerivAt
    have hB := hd0.hasFDerivAt.comp (σX.toCompletedLevel (m + 1) u) (σX.inclusion (m + 1) m).hasFDerivAt
    have hA' : HasFDerivAt (fun y => σX.smoothExtension σ m F t (σX.inclusion (m + 1) m y))
        ((σ.inclusion (m + 1) m).comp (fderiv ℝ (σX.smoothExtension σ (m + 1) F t) (σX.toCompletedLevel (m + 1) u)))
        (σX.toCompletedLevel (m + 1) u) := by
      rw [← e]; exact hA
    have := congrArg (fun L => L (σX.toCompletedLevel (m + 1) v)) (hA'.unique hB)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [inclusion_toCompletedLevel σX (Nat.le_succ m), inclusion_toCompletedLevel σX (Nat.le_succ m)] at this
    exact this
  have hchain : ∀ m, 8 ≤ m → σ.inclusion m 8 (D m) = D 8 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [inclusion_self]; rfl
    | succ m hm ih =>
      rw [← inclusion_comp_inclusion σ hm (Nat.le_succ m), ContinuousLinearMap.comp_apply, hcomp m hm, ih]
  obtain ⟨s, hs⟩ := ((Fact.out : InclusionProperties) S σ).2.2.1 hg.hasInjectiveInclusion hg.isCompleteAllLevels 8 (D 8)
    (fun m hm => ⟨D m, hchain m hm⟩)
  refine ⟨s, ?_⟩
  have hfun : (fun s : ℝ => σ.toCompletedLevel 0 (F t (u + s • v))) =
      fun s : ℝ => σ.inclusion 8 0 (σX.smoothExtension σ 8 F t (σX.toCompletedLevel 8 u + s • σX.toCompletedLevel 8 v)) := by
    funext r
    rw [← map_smul, ← map_add, smoothExtension_toCompletedLevel hF le_rfl, inclusion_toCompletedLevel σ (Nat.zero_le 8)]
  rw [hfun]
  have hl := (differentiable_smoothExtension hF le_rfl t (σX.toCompletedLevel 8 u)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_add_smul (σX.toCompletedLevel 8 u) (σX.toCompletedLevel 8 v) 0) (by simp)
  have := (σ.inclusion 8 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have key : σ.inclusion 8 0 (D 8) = σ.toCompletedLevel 0 s := by rw [← hs, inclusion_toCompletedLevel σ (Nat.zero_le 8)]
  rw [← key]
  exact this

lemma exists_hasDirectionalDerivAtLevelZero_sub_sum {σX : InnerProductScale SX} {σ : InnerProductScale S} (hg : σ.IsAdmissible) {N : ℕ} (G : Fin N → ℝ → SX → S)
    (hG : ∀ i, σX.ExtendsSmoothly σ (G i)) (t : ℝ) (a : S) (L : SX →ₗ[ℝ] S) (c : Fin N → ℝ) (u v : SX) :
    ∃ y', σ.HasDirectionalDerivAtLevelZero (fun w => a + L w - ∑ i, c i • G i t w) u v y' := by
  have h := fun i => exists_hasDerivAt_of_extendsSmoothly hg (hG i) t u v
  choose y hy using h
  refine ⟨L v - ∑ i, c i • y i, ?_⟩
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero
  have hfun : (fun s : ℝ => σ.toCompletedLevel 0 (a + L (u + s • v) - ∑ i, c i • G i t (u + s • v))) =
      fun s : ℝ => (σ.toCompletedLevel 0 (a + L u) + s • σ.toCompletedLevel 0 (L v)) -
        ∑ i, c i • σ.toCompletedLevel 0 (G i t (u + s • v)) := by
    funext s
    simp only [map_add, map_sub, map_sum, map_smul]
    abel
  rw [hfun]
  have := (hasDerivAt_add_smul (σ.toCompletedLevel 0 (a + L u)) (σ.toCompletedLevel 0 (L v)) 0).sub
    (HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => c i • σ.toCompletedLevel 0 (G i t (u + s • v)))
      fun i _ => (hy i).const_smul (c i))
  have e : σ.toCompletedLevel 0 (L v - ∑ i, c i • y i) = σ.toCompletedLevel 0 (L v) - ∑ i, c i • σ.toCompletedLevel 0 (y i) := by
    simp only [map_sub, map_sum, map_smul]
  rw [e]
  exact this

end CompletedThickeningTransversality
end MonopoleEquations
