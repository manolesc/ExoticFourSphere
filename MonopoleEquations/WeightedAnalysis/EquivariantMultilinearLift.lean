import MonopoleEquations.WeightedAnalysis.MultilinearLiftCoordinates
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace EquivariantMultilinearLift
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def MultilinearLiftsInDegree (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)) (w₀ : rapidEquivariantSubmodule σ) (d : ℕ) : Prop :=
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (σ' : W' →L[ℝ] W') (s' : InnerProductScale (rapidEquivariantSubmodule σ')), IsStandardScale s' →
  ∀ (β : ℂ → ContinuousMultilinearMap ℝ (fun _ : Fin d => W) W') (R : ℝ), ContDiffOn ℝ ∞ β originComplement →
    (∀ z ∈ originComplement, R < slowWeight z → β z = 0) → (∀ z ∈ originComplement, ∀ v : Fin d → W, β z (fun i => σ (v i)) = σ' (β (-z) v)) →
    ∃ N : rapidEquivariantSubmodule σ → rapidEquivariantSubmodule σ', (∀ u, ∀ z ∈ originComplement, (N u).1 z = β z fun _ => w₀.1 z + u.1 z) ∧
      s.ExtendsSmoothly s' fun _ => N

theorem multilinearLiftsInDegree_zero [Fact ScaledDerivBoundedCalculus] [Fact StandardScaleOperatorBounds] [Fact SmoothLiftCalculus] (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ))
    (w₀ : rapidEquivariantSubmodule σ) : MultilinearLiftsInDegree σ s w₀ 0 := by
  intro W' _ _ _ σ' s' hs' β R hβ hR heq
  set c : ℂ → W' := fun z => β z (fun _ => 0) with hc
  have hcs : ContDiffOn ℝ ∞ c originComplement :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => W) W' (fun _ => 0)).contDiff.comp_contDiffOn hβ
  obtain ⟨-, -, -, -, -, -, -, hcpt, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) W' W' W'
  have hrap : IsRapidlyDecaying c := hcpt c R hcs fun z hz hzR => by simp [hc, hR z hz hzR]
  have hceq : ∀ z ∈ originComplement, c z = σ' (c (-z)) := fun z hz => by
    have := heq z hz (fun _ => 0)
    simp only [map_zero] at this
    exact this
  obtain ⟨-, hex, -⟩ := (Fact.out : StandardScaleOperatorBounds) W' σ' s' hs' W' σ' s' hs'
  obtain ⟨c₀, hc₀⟩ := hex c hrap hceq
  obtain ⟨-, -, hconst, -⟩ := (Fact.out : SmoothLiftCalculus) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ') s' (rapidEquivariantSubmodule σ') s' (rapidEquivariantSubmodule σ') s'
  refine ⟨fun _ => c₀, fun u z hz => ?_, hconst (fun _ => c₀) fun k => contDiff_const⟩
  rw [hc₀ hz]
  exact congrArg (β z) (Subsingleton.elim _ _)

theorem multilinearLiftsInDegree_succ [Fact ScaledDerivBoundedCalculus] [Fact ExistsStandardScale] [Fact StandardScaleBilinearBounds] [Fact SmoothLiftCalculus] (σ : W →L[ℝ] W)
    (s : InnerProductScale (rapidEquivariantSubmodule σ)) (hs : IsStandardScale s) (hσ : ∀ w, σ (σ w) = w) (w₀ : rapidEquivariantSubmodule σ) (d : ℕ)
    (ih : MultilinearLiftsInDegree σ s w₀ d) : MultilinearLiftsInDegree σ s w₀ (d + 1) := by
  intro W' _ _ _ σ' s' hs' β R hβ hR heq
  set n := Module.finrank ℝ W
  set b : OrthonormalBasis (Fin n) ℝ W := stdOrthonormalBasis ℝ W
  set σ'' : CoeffSpace n W' →L[ℝ] CoeffSpace n W' := coeffInvolution b σ σ'
  obtain ⟨s'', hs''⟩ := (Fact.out : ExistsStandardScale) (CoeffSpace n W') σ''
  obtain ⟨NG, hNG, hlG⟩ := ih (CoeffSpace n W') σ'' s'' hs'' (fun z => curryLeftCoords b (β z)) R (contDiffOn_curryLeftCoords b hβ)
    (fun z hz hzR => by
      show curryLeftCoords b (β z) = 0
      rw [hR z hz hzR]; ext v i; simp [curryLeftCoords_apply]) (fun z hz v => curryLeftCoords_comp_eq_coeffInvolution b σ σ' hσ _ _ (heq z hz) v)
  obtain ⟨hTc, hTm, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) (W →L[ℝ] CoeffSpace n W' →L[ℝ] W') W' W'
  have hT : IsScaledDerivBounded 7 (fun _ : ℂ => (coordContraction b : W →L[ℝ] CoeffSpace n W' →L[ℝ] W')) := hTm 0 7 _ (by norm_num) (hTc _)
  obtain ⟨hQex, hQalg⟩ := (Fact.out : StandardScaleBilinearBounds) W σ s hs (CoeffSpace n W') σ'' s'' hs'' W' σ' s' hs'
    (fun _ => coordContraction b)
  obtain ⟨Q, hQ⟩ := hQex 7 hT fun z _ v w => coordContraction_apply_coeffInvolution b σ σ' hσ v w
  have halg := hQalg Q hQ hT
  obtain ⟨-, hid, hconst, hadd, -, hbil⟩ := (Fact.out : SmoothLiftCalculus) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ'') s'' (rapidEquivariantSubmodule σ') s'
  have hF : s.ExtendsSmoothly s (fun _ u => w₀ + u) :=
    hadd (fun _ _ => w₀) (fun _ u => u) (hconst (fun _ => w₀) fun k => contDiff_const) hid
  refine ⟨fun u => Q (w₀ + u) (NG u), fun u z hz => ?_, hbil _ (fun _ => NG) Q hF hlG halg⟩
  rw [hQ _ _ z hz, hNG u z hz, coordContraction_apply]
  simp only [Submodule.coe_add, Pi.add_apply, curryLeftCoords_apply]
  rw [← apply_cons_eq_sum_inner_smul b (β z)]
  congr 1
  funext k
  refine Fin.cases rfl (fun _ => rfl) k

theorem multilinearLiftsInDegree_of_isStandardScale [Fact ScaledDerivBoundedCalculus] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact SmoothLiftCalculus] (σ : W →L[ℝ] W)
    (s : InnerProductScale (rapidEquivariantSubmodule σ)) (hs : IsStandardScale s) (hσ : ∀ w, σ (σ w) = w) (w₀ : rapidEquivariantSubmodule σ) (d : ℕ) : MultilinearLiftsInDegree σ s w₀ d := by
  induction d with
  | zero => exact multilinearLiftsInDegree_zero σ s w₀
  | succ d ih => exact multilinearLiftsInDegree_succ σ s hs hσ w₀ d ih

end EquivariantMultilinearLift

open WeightedPuncturedPlane in
theorem multilinearMapLifts [Fact ScaledDerivBoundedCalculus] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact SmoothLiftCalculus] : MultilinearMapLifts := by
  intro W _ _ _ W' _ _ _ σ σ' s s' hs hs' hσ _ d β R hβ hR heq w₀
  exact EquivariantMultilinearLift.multilinearLiftsInDegree_of_isStandardScale σ s hs hσ w₀ d W' σ' s' hs' β R hβ hR heq

instance instFactMultilinearMapLifts
    [Fact ScaledDerivBoundedCalculus] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact SmoothLiftCalculus] : Fact MultilinearMapLifts :=
  ⟨multilinearMapLifts⟩

end MonopoleEquations
