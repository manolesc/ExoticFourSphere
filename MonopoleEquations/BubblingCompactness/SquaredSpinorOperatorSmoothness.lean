import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace SpinorFieldWeight

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem differentiableAt_of_contDiffOn (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem contDiffOn_basisVector (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_directionalDeriv (he : e.IsSmoothOn U) (i : Fin 4) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)

theorem contDiffOn_coframe (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := fun x hx =>
  ((he.isInvertible x hx).contDiffAt_map_inverse.comp x
    (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx))).contDiffWithinAt

theorem contDiffOn_structureCoeff (he : e.IsSmoothOn U) (i j k : Fin 4) : ContDiffOn ℝ ∞ (e.structureCoeff i j k) U := by
  have hl : ContDiffOn ℝ ∞ (fun x => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) U := by
    have : (fun x => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) =
        fun x => e.directionalDeriv i (e.basisVector j) x - e.directionalDeriv j (e.basisVector i) x := by
      funext x; simp [VectorField.lieBracket, Frame.directionalDeriv]
    rw [this]
    exact (contDiffOn_directionalDeriv he i (contDiffOn_basisVector he j)).sub (contDiffOn_directionalDeriv he j (contDiffOn_basisVector he i))
  have h2 := (contDiffOn_coframe he).clm_apply hl
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn h2

theorem contDiffOn_connectionCoeff (he : e.IsSmoothOn U) (i j k : Fin 4) : ContDiffOn ℝ ∞ (e.connectionCoeff i j k) U :=
  (((contDiffOn_structureCoeff he i j k).sub (contDiffOn_structureCoeff he i k j)).sub (contDiffOn_structureCoeff he j k i)).div_const _

theorem contDiffOn_selfDualConnectionForm (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => e.selfDualConnectionForm x i) U :=
  ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((contDiffOn_connectionCoeff he i j k).div_const _).smul contDiffOn_const

theorem contDiffOn_antiSelfDualConnectionForm (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => e.antiSelfDualConnectionForm x i) U :=
  (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((contDiffOn_connectionCoeff he i j k).div_const _).smul contDiffOn_const).neg

theorem contDiffOn_covariantDerivAlong_of_contDiffOn (he : e.IsSmoothOn U) {Γ : Connection W} (hΓ : ContDiffOn ℝ ∞ Γ U) (i : Fin 4)
    {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (covariantDerivAlong e Γ i u) U :=
  (contDiffOn_directionalDeriv he i hu).add ((contDiffOn_pi.1 hΓ i).clm_apply hu)

theorem directionalDeriv_add (i : Fin 4) {f g : RealFourSpace → W} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : e.directionalDeriv i (fun y => f y + g y) x = e.directionalDeriv i f x + e.directionalDeriv i g x := by
  simp [Frame.directionalDeriv, fderiv_fun_add hf hg]

theorem directionalDeriv_sum {κ : Type} (S : Finset κ) (i : Fin 4) {f : κ → RealFourSpace → W}
    (hf : ∀ a ∈ S, DifferentiableAt ℝ (f a) x) :
    e.directionalDeriv i (fun y => ∑ a ∈ S, f a y) x = ∑ a ∈ S, e.directionalDeriv i (f a) x := by
  simp [Frame.directionalDeriv, fderiv_fun_sum hf]

theorem directionalDeriv_continuousLinearMap_comp {B B' : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup B']
    [NormedSpace ℝ B'] (i : Fin 4) (L : B →L[ℝ] B') {f : RealFourSpace → B} (hf : DifferentiableAt ℝ f x) :
    e.directionalDeriv i (fun y => L (f y)) x = L (e.directionalDeriv i f x) := by
  have h := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [Frame.directionalDeriv]
  rw [show (fun y => L (f y)) = L ∘ f from rfl, h]
  rfl

theorem covariantDerivAlong_add {Γ : Connection W} (i : Fin 4) {f g : RealFourSpace → W} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    covariantDerivAlong e Γ i (fun y => f y + g y) x = covariantDerivAlong e Γ i f x + covariantDerivAlong e Γ i g x := by
  simp only [covariantDerivAlong, directionalDeriv_add i hf hg, map_add]; abel

theorem covariantDerivAlong_sum_of_differentiableAt {Γ : Connection W} {κ : Type} (S : Finset κ) (i : Fin 4) {f : κ → RealFourSpace → W}
    (hf : ∀ a ∈ S, DifferentiableAt ℝ (f a) x) :
    covariantDerivAlong e Γ i (fun y => ∑ a ∈ S, f a y) x = ∑ a ∈ S, covariantDerivAlong e Γ i (f a) x := by
  simp only [covariantDerivAlong, directionalDeriv_sum S i hf, map_sum, Finset.sum_add_distrib]

theorem covariantDerivAlong_map_of_comm {Γ : Connection W} (i : Fin 4) (L : W →L[ℝ] W) (hL : L ∘L Γ x i = Γ x i ∘L L)
    {f : RealFourSpace → W} (hf : DifferentiableAt ℝ f x) :
    covariantDerivAlong e Γ i (fun y => L (f y)) x = L (covariantDerivAlong e Γ i f x) := by
  have h2 : Γ x i (L (f x)) = L (Γ x i (f x)) := by
    have := congrArg (fun M => M (f x)) hL; simpa using this.symm
  simp only [covariantDerivAlong, directionalDeriv_continuousLinearMap_comp i L hf, map_add, h2]
end

end SpinorFieldWeight
end MonopoleEquations
