import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormLocalFlow

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {d : ℕ} (lam : ℕ)

def linearFlowCLM (s : ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => (Real.exp (normalFormSign lam i * s)) • ContinuousLinearMap.proj i

@[simp] lemma linearFlowCLM_apply (s : ℝ) (y : Fin d → ℝ) : linearFlowCLM lam s y = normalFormFlow lam s y := by
  ext i; simp [linearFlowCLM, normalFormFlow]

lemma hasFDerivAt_normalFormFlow (s : ℝ) (y : Fin d → ℝ) : HasFDerivAt (normalFormFlow lam s) (linearFlowCLM lam s) y := by
  have : (normalFormFlow lam s : (Fin d → ℝ) → (Fin d → ℝ)) = linearFlowCLM lam s := by ext y i; simp
  rw [this]; exact (linearFlowCLM lam s).hasFDerivAt

def stableSubmodule : Submodule ℝ (Fin d → ℝ) where
  carrier := {y | MemStableSubspace lam y}
  add_mem' := fun {a b} ha hb i hi => by simp [Pi.add_apply, ha i hi, hb i hi]
  zero_mem' := fun i _ => rfl
  smul_mem' := fun c {y} hy i hi => by simp [Pi.smul_apply, hy i hi]

def unstableSubmodule : Submodule ℝ (Fin d → ℝ) where
  carrier := {y | MemUnstableSubspace lam y}
  add_mem' := fun {a b} ha hb i hi => by simp [Pi.add_apply, ha i hi, hb i hi]
  zero_mem' := fun i _ => rfl
  smul_mem' := fun c {y} hy i hi => by simp [Pi.smul_apply, hy i hi]

@[simp] lemma mem_stableSubmodule {y : Fin d → ℝ} : y ∈ stableSubmodule (d := d) lam ↔ MemStableSubspace lam y := Iff.rfl
@[simp] lemma mem_unstableSubmodule {y : Fin d → ℝ} : y ∈ unstableSubmodule (d := d) lam ↔ MemUnstableSubspace lam y := Iff.rfl

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData.AdaptedChart

variable {S : GradientSlabData I M} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam)

theorem eventually_flow_eq_normalFormFlow {x : M} (hx : x ∈ Ψ.chart.source) {t₁ t₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo t₁ t₂) {s : ℝ} (hs : s ∈ Ioo t₁ t₂)
    (hin : ∀ σ ∈ Ioo t₁ t₂, normalFormFlow lam σ (Ψ.chart x) ∈ Ψ.chart.target) :
    ∀ᶠ x' in 𝓝 x, S.cutoffFlow s x' = Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x')) := by
  set t₁' := (t₁ + min 0 s) / 2 with ht₁'
  set t₂' := (t₂ + max 0 s) / 2 with ht₂'
  have h1 : t₁ < t₁' := by rw [ht₁']; have := lt_min h0.1 hs.1; linarith
  have h2 : t₂' < t₂ := by rw [ht₂']; have := max_lt h0.2 hs.2; linarith
  have h1' : t₁' < min 0 s := by rw [ht₁']; have := lt_min h0.1 hs.1; linarith
  have h2' : max 0 s < t₂' := by rw [ht₂']; have := max_lt h0.2 hs.2; linarith
  have hP : ∀ σ ∈ Icc t₁' t₂', ∀ᶠ z : M × ℝ in 𝓝 (x, σ), z.1 ∈ Ψ.chart.source ∧ normalFormFlow lam z.2 (Ψ.chart z.1) ∈ Ψ.chart.target := by
    intro σ hσ
    have hσ' : σ ∈ Ioo t₁ t₂ := ⟨h1.trans_le hσ.1, hσ.2.trans_lt h2⟩
    have hc : ContinuousAt (fun z : M × ℝ => normalFormFlow lam z.2 (Ψ.chart z.1)) (x, σ) := by
      have hΨ : ContinuousAt (fun z : M × ℝ => Ψ.chart z.1) (x, σ) :=
        (Ψ.chart.continuousAt hx).comp continuousAt_fst
      have hlin : Continuous (fun q : ℝ × (Fin (Module.finrank ℝ E) → ℝ) => normalFormFlow lam q.1 q.2) := by
        refine continuous_pi fun i => ?_
        simp only [normalFormFlow]
        exact ((continuous_const.mul continuous_fst).rexp).mul ((continuous_apply i).comp continuous_snd)
      exact hlin.continuousAt.comp (continuousAt_snd.prodMk hΨ)
    filter_upwards [(continuousAt_fst (p := (x, σ))).preimage_mem_nhds (Ψ.chart.open_source.mem_nhds hx),
      hc.preimage_mem_nhds (Ψ.chart.open_target.mem_nhds (hin σ hσ'))] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun x' σ => x' ∈ Ψ.chart.source ∧ normalFormFlow lam σ (Ψ.chart x') ∈ Ψ.chart.target) hP
  filter_upwards [hev] with x' hx'
  have hsrc : x' ∈ Ψ.chart.source := (hx' t₁' ⟨le_rfl, (h1'.trans_le (min_le_left _ _)).le.trans (le_max_left _ _ |>.trans h2'.le)⟩).1
  exact Ψ.flow_eq_symm_normalFormFlow hsrc (t₁ := t₁') (t₂ := t₂') ⟨h1'.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt h2'⟩
    (fun σ hσ => (hx' σ (Ioo_subset_Icc_self hσ)).2) ⟨h1'.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt h2'⟩

theorem mfderiv_flow {x : M} (hx : x ∈ Ψ.chart.source) {t₁ t₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo t₁ t₂) {s : ℝ} (hs : s ∈ Ioo t₁ t₂)
    (hin : ∀ σ ∈ Ioo t₁ t₂, normalFormFlow lam σ (Ψ.chart x) ∈ Ψ.chart.target) :
    mfderiv I I (S.cutoffFlow s) x = (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x))).comp
      ((linearFlowCLM lam s).comp (mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) Ψ.chart x)) := by
  rw [Filter.EventuallyEq.mfderiv_eq
    (show S.cutoffFlow s =ᶠ[𝓝 x] (fun x' => Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x'))) from Ψ.eventually_flow_eq_normalFormFlow hx h0 hs hin)]
  have hΨ : HasMFDerivAt I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) Ψ.chart x
      (mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) Ψ.chart x) := (Ψ.mdifferentiableAt_chart hx).hasMFDerivAt
  have hlin : HasMFDerivAt 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ))
      (normalFormFlow lam s) (Ψ.chart x) (linearFlowCLM lam s) :=
    (hasFDerivAt_normalFormFlow lam s (Ψ.chart x)).hasMFDerivAt
  have hsymm : HasMFDerivAt 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x))
      (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x))) :=
    (Ψ.mdifferentiable.mdifferentiableAt_symm (hin s hs)).hasMFDerivAt
  exact (hsymm.comp x (hlin.comp x hΨ)).mfderiv

def contractingSubspace (x : M) : Submodule ℝ (TangentSpace I x) :=
  (stableSubmodule (d := Module.finrank ℝ E) lam).map
    (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (Ψ.chart x)).toLinearMap

def expandingSubspace (x : M) : Submodule ℝ (TangentSpace I x) :=
  (unstableSubmodule (d := Module.finrank ℝ E) lam).map
    (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (Ψ.chart x)).toLinearMap

end GradientSlabData.AdaptedChart

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
