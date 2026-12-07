import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Filter Function

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem isOpen_setOf_surjective : IsOpen {L : E →L[𝕜] F | Function.Surjective L} := by
  have : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  rw [isOpen_iff_mem_nhds]
  intro L₀ hL₀
  obtain ⟨R, hR⟩ := (L₀ : E →ₗ[𝕜] F).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL₀)
  let Rc : F →L[𝕜] E := LinearMap.toContinuousLinearMap R
  have hcomp : L₀.comp Rc = 1 := by
    ext y; exact congrArg (fun f : F →ₗ[𝕜] F => f y) hR
  have hcont : Continuous fun L : E →L[𝕜] F => L.comp Rc := (ContinuousLinearMap.compL 𝕜 F E F).flip Rc |>.continuous
  have hopen : IsOpen {T : F →L[𝕜] F | IsUnit T} := Units.isOpen
  have hmem : {L : E →L[𝕜] F | IsUnit (L.comp Rc)} ∈ 𝓝 L₀ :=
    (hopen.preimage hcont).mem_nhds (by simp [hcomp])
  refine mem_of_superset hmem fun L hL => ?_
  have hsurj : Function.Surjective (L.comp Rc) := by
    obtain ⟨u, hu⟩ := hL
    rw [← hu]
    exact (ContinuousLinearEquiv.unitsEquiv 𝕜 F u).surjective
  exact Function.Surjective.of_comp hsurj

end ContinuousLinearMap

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EV : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] {HV : Type*} [TopologicalSpace HV]
  {I : ModelWithCorners ℝ EV HV}
  {V : Type*} [TopologicalSpace V] [ChartedSpace HV V] [IsManifold I 1 V]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [FiniteDimensional ℝ EV] in
theorem surjective_mfderiv_iff_comp_extChartAt {g : B → V} {b : B} {x₀ : V} (hg : MDifferentiableAt 𝓘(ℝ, B) I g b)
    (hb : g b ∈ (extChartAt I x₀).source) :
    Function.Surjective (mfderiv 𝓘(ℝ, B) I g b) ↔ Function.Surjective (fderiv ℝ (extChartAt I x₀ ∘ g) b) := by
  have hb' : g b ∈ (chartAt HV x₀).source := by rwa [← extChartAt_source I]
  have hκ := mdifferentiableAt_extChartAt (I := I) hb'
  rw [← mfderiv_eq_fderiv, mfderiv_comp b hκ hg]
  obtain ⟨e, he⟩ := (isInvertible_mfderiv_extChartAt (I := I) hb)
  rw [← he]
  exact (Equiv.comp_surjective _ e.toEquiv).symm

theorem isOpen_setOf_surjective_mfderiv_right {Φ : M × B → V} (hΦ : ContMDiff (J.prod 𝓘(ℝ, B)) I 1 Φ) :
    IsOpen {p : M × B | Function.Surjective (mfderiv 𝓘(ℝ, B) I (fun b => Φ (p.1, b)) p.2)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, b₀⟩ h0
  set κ := extChartAt I (Φ (x₀, b₀)) with hκ
  set e := extChartAt J x₀ with he
  have hdiff : ∀ x b, MDifferentiableAt 𝓘(ℝ, B) I (fun b' => Φ (x, b')) b := fun x b =>
    ((hΦ (x, b)).mdifferentiableAt one_ne_zero).comp b (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  set H : EM × B → EV := fun q => κ (Φ ((e.symm q.1), q.2)) with hH
  have hHdiff : ContDiffAt ℝ 1 H (e x₀, b₀) := by
    have h1 := (contMDiffAt_iff.1 (hΦ (x₀, b₀))).2
    rw [extChartAt_prod, ModelWithCorners.range_prod] at h1
    have hr : range J ×ˢ range (𝓘(ℝ, B)) = univ := by
      rw [ModelWithCorners.Boundaryless.range_eq_univ, ModelWithCorners.Boundaryless.range_eq_univ, univ_prod_univ]
    rw [hr, contDiffWithinAt_univ] at h1
    convert h1 using 1
    · funext q
      simp [hH, hκ, he, PartialEquiv.prod_symm]
    · simp [he]
  have hcont : ContinuousAt (fun q : EM × B => (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ EM B)) (e x₀, b₀) :=
    ((ContinuousLinearMap.compL ℝ B (EM × B) EV).flip (ContinuousLinearMap.inr ℝ EM B)).continuous.continuousAt.comp
      (hHdiff.continuousAt_fderiv one_ne_zero)
  have hev : ∀ᶠ q in 𝓝 (e x₀, b₀), ContDiffAt ℝ 1 H q := hHdiff.eventually (by simp)
  have hpartial : ∀ q : EM × B, ContDiffAt ℝ 1 H q →
      fderiv ℝ (fun b => H (q.1, b)) q.2 = (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ EM B) := fun q hq => by
    have := (hq.differentiableAt one_ne_zero).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    exact this.fderiv
  have hsurj0 : Function.Surjective ((fderiv ℝ H (e x₀, b₀)).comp (ContinuousLinearMap.inr ℝ EM B)) := by
    rw [← hpartial _ hHdiff]
    have hx₀ : (fun b => H (e x₀, b)) = κ ∘ fun b => Φ (x₀, b) := by
      funext b; simp [hH, he]
    rw [hx₀]
    exact (surjective_mfderiv_iff_comp_extChartAt (hdiff x₀ b₀) (by simp)).1 h0
  have hN : {q : EM × B | Function.Surjective ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ EM B))} ∈ 𝓝 (e x₀, b₀) :=
    hcont.preimage_mem_nhds (ContinuousLinearMap.isOpen_setOf_surjective.mem_nhds hsurj0)
  have hpull : ContinuousAt (fun p : M × B => (e p.1, p.2)) (x₀, b₀) :=
    ((continuousAt_extChartAt (I := J) x₀).comp continuousAt_fst).prodMk continuousAt_snd
  have hsrc : ∀ᶠ p : M × B in 𝓝 (x₀, b₀), p.1 ∈ e.source := by
    have : e.source ∈ 𝓝 x₀ := extChartAt_source_mem_nhds (I := J) x₀
    exact (continuousAt_fst (p := (x₀, b₀))).eventually_mem this
  have htgt : ∀ᶠ p : M × B in 𝓝 (x₀, b₀), Φ p ∈ κ.source := by
    have : κ.source ∈ 𝓝 (Φ (x₀, b₀)) := extChartAt_source_mem_nhds (I := I) _
    exact (hΦ.continuous.continuousAt).eventually_mem this
  filter_upwards [hpull.eventually hN, hpull.eventually hev, hsrc, htgt] with p hp hq hps hpt
  rw [surjective_mfderiv_iff_comp_extChartAt (hdiff p.1 p.2) hpt]
  have hslice' : κ ∘ (fun b => Φ (p.1, b)) = fun b => H (e p.1, b) := by
    funext b; simp only [hH, Function.comp_apply, e.left_inv hps]
  rw [hslice', hpartial _ hq]
  exact hp

variable [CompactSpace M]

theorem exists_ball_surjective_mfderiv_right {Φ : M × B → V} (hΦ : ContMDiff (J.prod 𝓘(ℝ, B)) I 1 Φ)
    (h0 : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, B) I (fun b => Φ (x, b)) 0)) :
    ∃ ε > 0, ∀ x, ∀ b ∈ Metric.ball (0 : B) ε, Function.Surjective (mfderiv 𝓘(ℝ, B) I (fun b' => Φ (x, b')) b) := by
  set S := {p : M × B | Function.Surjective (mfderiv 𝓘(ℝ, B) I (fun b => Φ (p.1, b)) p.2)}
  have hS : IsOpen S := isOpen_setOf_surjective_mfderiv_right hΦ
  have hsub : (univ : Set M) ×ˢ ({0} : Set B) ⊆ S := by
    rintro ⟨x, b⟩ ⟨-, hb⟩; rw [mem_singleton_iff] at hb; subst hb; exact h0 x
  obtain ⟨u, w, hu, hw, huniv, h0w, huw⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hS hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hw 0 (h0w (mem_singleton 0))
  exact ⟨ε, hε, fun x b hb => (huw (mk_mem_prod (huniv (mem_univ x)) (hball hb)) : (x, b) ∈ S)⟩

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
