import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.BasisSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace KernelComplementBasis
open ContinuousLinearMap

variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

lemma continuousAt_prod {W E F G : Type} [TopologicalSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : W → E →L[ℝ] F} {g : W → E →L[ℝ] G} {w0 : W} (hf : ContinuousAt f w0)
    (hg : ContinuousAt g w0) : ContinuousAt (fun w => (f w).prod (g w)) w0 := by
  have : (fun w => (f w).prod (g w)) = fun w => (ContinuousLinearMap.inl ℝ F G) ∘L f w +
      (ContinuousLinearMap.inr ℝ F G) ∘L g w := by
    funext w; ext x <;> simp
  rw [this]
  exact (continuousAt_const.clm_comp hf).add (continuousAt_const.clm_comp hg)

lemma continuousAt_inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] F} (h : A.IsInvertible) :
    ContinuousAt ContinuousLinearMap.inverse A := by
  obtain ⟨e, rfl⟩ := h
  exact (contDiffAt_map_inverse (n := 0) e).continuousAt

variable {W : Type} [TopologicalSpace W] {r : ℕ}
  [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom]

lemma eventually_surjective_and_basisSign_eq (Mf : W → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (Tf : W → X →L[ℝ] Y × L') (Df : W → X →L[ℝ] Y)
    (δf : W → X →L[ℝ] L') (df : W → L →L[ℝ] X) (vf : W → RealCoordinateSpace r →L[ℝ] X) (w0 : W)
    (hT : ∀ w, Tf w = (Df w).prod (δf w))
    (cM : ContinuousAt Mf w0) (cT : ContinuousAt Tf w0) (cδ : ContinuousAt δf w0)
    (cd : ContinuousAt df w0) (cv : ContinuousAt vf w0)
    (hlap0 : (δf w0 ∘L df w0).IsInvertible) (hM0 : (Mf w0).IsInvertible)
    (hc0 : IsFiniteRankLimit ((Tf w0).prod 0 - Mf w0)) (hv0 : KernelComplementBasis.IsKernelComplementBasis (Df w0) (df w0) (vf w0)) :
    ∀ᶠ w in 𝓝 w0, (δf w ∘L df w).IsInvertible → (Mf w).IsInvertible →
      IsFiniteRankLimit ((Tf w).prod 0 - Mf w) → KernelComplementBasis.IsKernelComplementBasis (Df w) (df w) (vf w) →
      Function.Surjective (Df w) ∧ basisSign (Mf w) (Tf w) (df w) (vf w) = basisSign (Mf w0) (Tf w0) (df w0) (vf w0) := by
  obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap0 hv0
  let qf : W → X →L[ℝ] X := fun w => kerProjection (δf w) (df w)
  have cq : ContinuousAt qf w0 := by
    have c1 : ContinuousAt (fun w => δf w ∘L df w) w0 := cδ.clm_comp cd
    have c2 : ContinuousAt (fun w => (δf w ∘L df w).inverse) w0 :=
      ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := fun w => δf w ∘L df w)
        (continuousAt_inverse hlap0) c1
    exact continuousAt_const.sub (cd.clm_comp (c2.clm_comp cδ))
  let Af : W → RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r := fun w => P ∘L qf w ∘L vf w
  have cA : ContinuousAt Af w0 := continuousAt_const.clm_comp (cq.clm_comp cv)
  have hA0 : Af w0 = 1 := by
    ext1 a
    simp only [Af, qf, comp_apply, kerProjection_apply, map_sub, hP.apply_basis_eq, hP.apply_orbit_eq_zero, sub_zero]
    rfl
  have hPq : P ∘L qf w0 = P := by
    ext1 x
    simp only [qf, comp_apply, kerProjection_apply, map_sub, hP.apply_orbit_eq_zero, sub_zero]
  let Pf : W → X →L[ℝ] RealCoordinateSpace r := fun w => Ring.inverse (Af w) ∘L P ∘L qf w
  have cP : ContinuousAt Pf w0 := by
    have c3 : ContinuousAt (fun w => Ring.inverse (Af w)) w0 := by
      have := NormedRing.inverse_continuousAt (1 : (RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r)ˣ)
      rw [Units.val_one, ← hA0] at this
      exact this.comp cA
    exact c3.clm_comp (continuousAt_const.clm_comp cq)
  have hP0 : Pf w0 = P := by
    simp only [Pf, hA0, Ring.inverse_one]
    rw [hPq]; ext1 x; simp
  have cU : ContinuousAt (fun w => (Mf w, (Tf w).prod (Pf w))) w0 :=
    cM.prodMk (continuousAt_prod cT cP)
  have hU0 : ((Tf w0).prod P).IsInvertible := by
    rw [hT] at hc0 ⊢; exact isInvertible_prod_of_isAdmissibleProjection hlap0 hM0 hc0 hv0 hP
  have hev := ((Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)).2.2 (Mf w0) ((Tf w0).prod P) hM0 hU0
    (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc0 P) |>.1
  rw [← hP0] at hev
  have h1 := cU.eventually hev
  have hunit : ∀ᶠ w in 𝓝 w0, IsUnit (Af w) := by
    have : IsUnit (Af w0) := by rw [hA0]; exact isUnit_one
    exact cA.eventually (Units.isOpen.mem_nhds this)
  filter_upwards [h1, hunit] with w hw hu
  intro hlap hM hc hv
  have hV : IsAdmissibleProjection (df w) (vf w) (Pf w) := by
    constructor
    · ext1 a
      have := congrArg (fun f : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r => f a) (Ring.inverse_mul_cancel _ hu)
      simpa [Pf, Af] using this
    · ext1 ξ
      simp [Pf, qf, kerProjection_apply_map_eq_zero hlap]
  have hc' := hc
  rw [hT w] at hc'
  have hinv := isInvertible_prod_of_isAdmissibleProjection hlap hM hc' hv hV
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := hinv.surjective ((y, 0), 0)
    refine ⟨z, ?_⟩
    have := congrArg (fun p => p.1.1) hz
    simpa using this
  · have e1 := basisSign_eq_relativeSign_prod hlap hM hc' hv hV
    rw [← hT w] at e1
    rw [e1, hw (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc _), hP0]
    have hc0' := hc0
    rw [hT w0] at hc0'
    have e0 := basisSign_eq_relativeSign_prod hlap0 hM0 hc0' hv0 hP
    rw [← hT w0] at e0
    exact e0.symm
