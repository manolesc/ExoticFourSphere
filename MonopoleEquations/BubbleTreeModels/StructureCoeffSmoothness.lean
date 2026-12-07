import MonopoleEquations.BubbleTreeModels.DerivativeDistBounds
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A Θ : Type} [PseudoMetricSpace A] {U : Set A} {G : A → Θ → Prop}

theorem exists_linearDistBound_on_of_contDiffOn_of_isCompact {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Φ : E → W} {O S : Set E} (hO : IsOpen O) (hΦ : ContDiffOn ℝ 1 Φ O)
    (hS : IsCompact S) (hSO : S ⊆ O) : ∃ K, LipschitzOnWith K Φ S := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS fun x hx => ?_
  obtain ⟨K, t, ht, hK⟩ := (hΦ.contDiffAt (hO.mem_nhds (hSO hx))).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

theorem BoundedWithLinearDistBoundWhere.comp_contDiffOn {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : A → Θ → E} {Φ : E → W} {O S : Set E} (hf : BoundedWithLinearDistBoundWhere U G f) (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ 1 Φ O) (hS : IsCompact S) (hSO : S ⊆ O) (hm : ∀ θ, ∀ x ∈ U, G x θ → f x θ ∈ S) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => Φ (f x θ)) := by
  obtain ⟨K, hK⟩ := exists_linearDistBound_on_of_contDiffOn_of_isCompact hO hΦ hS hSO
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hΦ.continuousOn.mono hSO)
  exact BoundedWithLinearDistBoundWhere.comp_of_linearDistBound_on hf hK hM hm

theorem BoundedWithLinearDistBoundWhere.comp_prod_contDiffOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : ℝ × RealFourSpace → W} {O Q : Set RealFourSpace}
    (hO : IsOpen O) (hΦ : ContDiffOn ℝ 1 Φ (univ ×ˢ O)) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    {τ : A → Θ → ℝ} {y : A → Θ → RealFourSpace} (hτ : BoundedWithLinearDistBoundWhere U G τ) (hy : BoundedWithLinearDistBoundWhere U G y)
    (hm : ∀ θ, ∀ x ∈ U, G x θ → y x θ ∈ Q) : BoundedWithLinearDistBoundWhere U G (fun x θ => Φ (τ x θ, y x θ)) := by
  obtain ⟨M, hM0, hM⟩ := hτ.exists_norm_le
  refine BoundedWithLinearDistBoundWhere.comp_contDiffOn (S := Icc (-M) M ×ˢ Q) (hτ.prodMk hy) (isOpen_univ.prod hO) hΦ (isCompact_Icc.prod hQ)
    (prod_mono (subset_univ _) hQO) fun θ x hx q => ⟨?_, hm θ x hx q⟩
  have := hM θ x hx q
  rw [Real.norm_eq_abs] at this
  exact abs_le.1 this

section
variable {E : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {O : Set RealFourSpace} (hO : IsOpen O) (hE : ContDiffOn ℝ ∞ E (univ ×ˢ O))
  (hinv : ∀ p ∈ univ ×ˢ O, (E p).IsInvertible)
include hO hE

theorem hasFDerivAt_partial_right {p : ℝ × RealFourSpace} (hp : p ∈ univ ×ˢ O) :
    HasFDerivAt (fun u => E (p.1, u)) (fderiv ℝ E p ∘L ContinuousLinearMap.inr ℝ ℝ RealFourSpace) p.2 := by
  have hd : DifferentiableAt ℝ E p :=
    (hE.contDiffAt ((isOpen_univ.prod hO).mem_nhds hp)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)

theorem contDiffOn_fderiv_partial_right : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => fderiv ℝ (fun u => E (p.1, u)) p.2) (univ ×ˢ O) := by
  have h1 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ E p ∘L ContinuousLinearMap.inr ℝ ℝ RealFourSpace) (univ ×ˢ O) :=
    (hE.fderiv_of_isOpen (isOpen_univ.prod hO) (m := ∞) (by simp)).clm_comp contDiffOn_const
  exact h1.congr fun p hp => (hasFDerivAt_partial_right hO hE hp).fderiv

omit hO in
include hinv in
theorem contDiffOn_inverse : ContDiffOn ℝ ∞ (fun p => (E p).inverse) (univ ×ˢ O) := by
  intro p hp
  obtain ⟨M, hM⟩ := hinv p hp
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (E p) := hM ▸ contDiffAt_map_inverse M
  exact h1.comp_contDiffWithinAt p (hE p hp)

def frameStructureFunction (E' : RealFourSpace →L[ℝ] RealFourSpace) (D : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) (CO : RealFourSpace →L[ℝ] RealFourSpace) (i j k : Fin 4) : ℝ :=
  CO (D (E' (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) -
    D (E' (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)) k

omit hO hE in
theorem fderiv_basisVector_apply (e : Frame) {u : RealFourSpace} (hd : DifferentiableAt ℝ e u) (i : Fin 4) (v : RealFourSpace) :
    fderiv ℝ (e.basisVector i) u v = fderiv ℝ e u v (EuclideanSpace.single i 1) := by
  have : e.basisVector i = fun y => (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) (e y) := rfl
  have h2 := ((ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)).hasFDerivAt.comp u hd.hasFDerivAt)
  rw [this, show (fun y => (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) (e y)) = (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) ∘ e from rfl, h2.fderiv]
  rfl

theorem structureCoeff_eq_frameStructureFunction {p : ℝ × RealFourSpace} (hp : p ∈ univ ×ˢ O) (i j k : Fin 4) :
    Frame.structureCoeff (fun u => E (p.1, u)) i j k p.2 =
      frameStructureFunction (E p) (fderiv ℝ (fun u => E (p.1, u)) p.2) (E p).inverse i j k := by
  have hd := (hasFDerivAt_partial_right hO hE hp).differentiableAt
  simp only [Frame.structureCoeff, Frame.coframe, frameStructureFunction, VectorField.lieBracket, fderiv_basisVector_apply _ hd]
  rfl

include hinv in
theorem contDiffOn_structureCoeff (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => Frame.structureCoeff (fun u => E (p.1, u)) i j k p.2) (univ ×ˢ O) := by
  have hD := contDiffOn_fderiv_partial_right hO hE
  have hC := contDiffOn_inverse hE hinv
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace =>
      frameStructureFunction (E p) (fderiv ℝ (fun u => E (p.1, u)) p.2) (E p).inverse i j k) (univ ×ˢ O) := by
    unfold frameStructureFunction
    have a : ∀ i', ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => E p (EuclideanSpace.single i' 1)) (univ ×ˢ O) :=
      fun i' => hE.clm_apply contDiffOn_const
    exact (contDiffOn_piLp_iff.1 (hC.clm_apply ((((hD.clm_apply (a i)).clm_apply contDiffOn_const)).sub
      ((hD.clm_apply (a j)).clm_apply contDiffOn_const)))) k
  exact h.congr fun p hp => structureCoeff_eq_frameStructureFunction hO hE hp i j k

include hinv in
theorem contDiffOn_volumeDensity : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => Frame.volumeDensity (fun u => E (p.1, u)) p.2) (univ ×ˢ O) := by
  have hne : ∀ p ∈ univ ×ˢ O, (E p).det ≠ 0 := fun p hp => by
    obtain ⟨M, hM⟩ := hinv p hp
    rw [← hM]
    exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
  have hd : ContDiffOn ℝ ∞ (fun p => (E p).det) (univ ×ˢ O) := by
    have e : (fun p => (E p).det) = fun p => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, E p (EuclideanSpace.single i 1) (σ i) := by
      funext p; exact FrameVectorFieldBracket.det_eq_sum_perm (fun _ => E p) p.2
    rw [e]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    exact contDiffOn_prod fun i _ => (contDiffOn_piLp_iff.mp (hE.clm_apply contDiffOn_const)) (σ i)
  exact (hd.abs fun p hp => hne p hp).inv fun p hp => (abs_pos.mpr (hne p hp)).ne'
end

end MonopoleEquations.WeightDistControl
