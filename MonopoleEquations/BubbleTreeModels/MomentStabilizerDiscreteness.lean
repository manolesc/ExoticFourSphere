import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
import MonopoleEquations.BubbleTreeModels.ClampedIntegralMoments
import MonopoleEquations.BubbleTreeModels.UnitaryExponentialAction
import MonopoleEquations.BubbleTreeModels.InfinitesimalMomentStabilizer
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentStabilizerDiscreteness
open MonopoleEquations

theorem continuous_moments {r L : ℕ} (J : ℕ) : Continuous (FrameSamples.moments (r := r) (L := L) J) := by
  unfold FrameSamples.moments
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => continuous_finsetProd _ fun i _ => ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

section
variable {r L : ℕ} {N : Set (FrameSamples r L)} {Θ : Type} [MeasurableSpace Θ] {μ : Measure Θ}
  {w : Θ → ℝ} {X : Θ → FrameSamples r L}

theorem integrable_smul_moments (hN : IsCompact N) (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (hXN : ∀ θ, w θ ≠ 0 → X θ ∈ N) (J : ℕ) :
    Integrable (fun θ => w θ • FrameSamples.moments J (X θ)) μ := by
  obtain ⟨C, hC⟩ := hN.exists_bound_of_continuousOn (continuous_moments (r := r) (L := L) J).continuousOn
  refine Integrable.mono' (hw.norm.mul_const C)
    (hw.aestronglyMeasurable.smul ((continuous_moments J).comp_aestronglyMeasurable hX))
    (Eventually.of_forall fun θ => ?_)
  by_cases h : w θ = 0
  · simp [h]
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _ (hXN θ h)) (norm_nonneg _)

theorem act_integral_smul_moments_apply (hMR : ExistsMomentRepresentation) (hN : IsCompact N) (hw : Integrable w μ)
    (hX : AEStronglyMeasurable X μ) (hXN : ∀ θ, w θ ≠ 0 → X θ ∈ N) (g : StandardInnerSpaceEnd r) (J : ℕ)
    (i : Σ j : Fin (J + 1), (Fin j → Fin r × Fin L)) :
    MomentSpaceUpToOrder.act g (∫ θ, w θ • FrameSamples.moments J (X θ) ∂μ) i = ∫ θ, w θ * ∏ k, FrameSamples.act g (X θ) (i.2 k) ∂μ := by
  obtain ⟨R, hR, hRe⟩ := hMR r L J
  have hint := integrable_smul_moments hN hw hX hXN J
  have h1 := ((EuclideanSpace.proj i : MomentSpaceUpToOrder r L J →L[ℝ] ℝ).comp (MomentSpaceUpToOrder.act g)).integral_comp_comm hint
  have h2 : ∀ v : MomentSpaceUpToOrder r L J, (EuclideanSpace.proj i : MomentSpaceUpToOrder r L J →L[ℝ] ℝ) v = v i := fun v => by simp
  rw [← h2, ← ContinuousLinearMap.comp_apply, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [ContinuousLinearMap.comp_apply, map_smul, h2]
  rw [← hR, ← hRe]
  simp [FrameSamples.moments]

theorem integral_smul_moments_apply (hN : IsCompact N) (hw : Integrable w μ)
    (hX : AEStronglyMeasurable X μ) (hXN : ∀ θ, w θ ≠ 0 → X θ ∈ N) (J : ℕ)
    (i : Σ j : Fin (J + 1), (Fin j → Fin r × Fin L)) :
    (∫ θ, w θ • FrameSamples.moments J (X θ) ∂μ) i = ∫ θ, w θ * ∏ k, X θ (i.2 k) ∂μ := by
  have hint := integrable_smul_moments hN hw hX hXN J
  have h1 := (EuclideanSpace.proj i : MomentSpaceUpToOrder r L J →L[ℝ] ℝ).integral_comp_comm hint
  have h2 : ∀ v : MomentSpaceUpToOrder r L J, (EuclideanSpace.proj i : MomentSpaceUpToOrder r L J →L[ℝ] ℝ) v = v i := fun v => by simp
  rw [← h2, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp [FrameSamples.moments]

def momentStabilizerSubalgebra (μ : Measure Θ) (w : Θ → ℝ) (X : Θ → FrameSamples r L) (J : ℕ) : Submodule ℝ (StandardInnerSpaceEnd r) :=
  LinearMap.ker (((ContinuousLinearMap.apply ℝ (MomentSpaceUpToOrder r L J) (∫ θ, w θ • FrameSamples.moments J (X θ) ∂μ)).comp
    (fderiv ℝ (fun g : StandardInnerSpaceEnd r => (MomentSpaceUpToOrder.act g : MomentSpaceUpToOrder r L J →L[ℝ] MomentSpaceUpToOrder r L J)) 1)).toLinearMap)

theorem mem_momentStabilizerSubalgebra_iff (hMR : ExistsMomentRepresentation) (hN : IsCompact N) (hw : Integrable w μ)
    (hX : AEStronglyMeasurable X μ) (hXN : ∀ θ, w θ ≠ 0 → X θ ∈ N) (J : ℕ) (ξ : StandardInnerSpaceEnd r) :
    ξ ∈ momentStabilizerSubalgebra μ w X J ↔ ∀ (t : ℝ) (j : ℕ), j ≤ J → ∀ I : Fin j → Fin r × Fin L,
      ∫ θ, w θ * ∏ k, FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ) (I k) ∂μ = ∫ θ, w θ * ∏ k, X θ (I k) ∂μ := by
  obtain ⟨R, hR, -⟩ := hMR r L J
  have hRf : R.toFun = fun g => MomentSpaceUpToOrder.act g := funext hR
  have e0 : ξ ∈ momentStabilizerSubalgebra μ w X J ↔ fderiv ℝ R.toFun 1 ξ (∫ θ, w θ • FrameSamples.moments J (X θ) ∂μ) = 0 := by
    rw [hRf]; simp [momentStabilizerSubalgebra]
  rw [e0]
  constructor
  · intro h t j hj I
    have h2 := toFun_exp_smul_apply_eq_of_fderiv_eq_zero R h t
    rw [hR] at h2
    have h3 := congrArg (fun m : MomentSpaceUpToOrder r L J => m ⟨⟨j, by omega⟩, I⟩) h2
    simp only at h3
    rwa [act_integral_smul_moments_apply hMR hN hw hX hXN, integral_smul_moments_apply hN hw hX hXN] at h3
  · intro h
    refine fderiv_toFun_apply_eq_zero_of_exp_smul_fixed R fun t => ?_
    rw [hR]
    ext i
    rw [act_integral_smul_moments_apply hMR hN hw hX hXN, integral_smul_moments_apply hN hw hX hXN]
    exact h t i.1 (by omega) i.2

theorem momentStabilizerSubalgebra_antitone (hMR : ExistsMomentRepresentation) (hN : IsCompact N) (hw : Integrable w μ)
    (hX : AEStronglyMeasurable X μ) (hXN : ∀ θ, w θ ≠ 0 → X θ ∈ N) {J J' : ℕ} (hJ : J ≤ J') :
    momentStabilizerSubalgebra μ w X J' ≤ momentStabilizerSubalgebra μ w X J := by
  intro ξ hξ
  rw [mem_momentStabilizerSubalgebra_iff hMR hN hw hX hXN] at hξ ⊢
  exact fun t j hj I => hξ t j (hj.trans hJ) I

end

theorem momentsHaveDiscreteStabilizer_of_existsMomentRepresentation (hMR : ExistsMomentRepresentation) : MomentsHaveDiscreteStabilizer := by
  intro r L N Θ _ μ w X hN hA hw hw0 hpos hX hXN
  classical
  have hex : ∃ n, ∃ J, Module.finrank ℝ (momentStabilizerSubalgebra μ w X J) = n := ⟨_, 0, rfl⟩
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  have hmin : ∀ J', Module.finrank ℝ (momentStabilizerSubalgebra μ w X J) ≤ Module.finrank ℝ (momentStabilizerSubalgebra μ w X J') :=
    fun J' => hJ ▸ Nat.find_min' hex ⟨J', rfl⟩
  refine ⟨J, fun R hR ξ hξ hD => ?_⟩
  have hRf : R.toFun = fun g => MomentSpaceUpToOrder.act g := funext hR
  have hmem : ξ ∈ momentStabilizerSubalgebra μ w X J := by
    rw [hRf] at hD; simpa [momentStabilizerSubalgebra] using hD
  have hall : ∀ j, ξ ∈ momentStabilizerSubalgebra μ w X (max J j) := by
    intro j
    have hle := momentStabilizerSubalgebra_antitone hMR hN hw hX hXN (le_max_left J j)
    have heq := Submodule.eq_of_le_of_finrank_le hle (hmin _)
    rw [heq]; exact hmem
  refine eq_zero_of_moments_act_exp_smul_eq hN hA hw hw0 hpos hX hXN hξ fun t j I => ?_
  exact (mem_momentStabilizerSubalgebra_iff hMR hN hw hX hXN _ ξ).mp (hall j) t j (le_max_right J j) I

end MonopoleEquations.MomentStabilizerDiscreteness

namespace MonopoleEquations

theorem momentsHaveDiscreteStabilizer [Fact ExistsMomentRepresentation] : MomentsHaveDiscreteStabilizer := MomentStabilizerDiscreteness.momentsHaveDiscreteStabilizer_of_existsMomentRepresentation (Fact.out : ExistsMomentRepresentation)

instance instFactMomentsHaveDiscreteStabilizerOfExistsMomentRepresentation [Fact ExistsMomentRepresentation] : Fact MomentsHaveDiscreteStabilizer := ⟨momentsHaveDiscreteStabilizer⟩

end MonopoleEquations
