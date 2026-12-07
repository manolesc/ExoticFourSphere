import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthJetIdentity

variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem contDiffOn_basisVector (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_directionalDeriv (he : e.IsSmoothOn U) (i : Fin 4) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)

theorem differentiableAt_of_contDiffOn_of_isOpen (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem directionalDeriv_congr_of_eventuallyEq {f g : RealFourSpace → A} (i : Fin 4) (h : f =ᶠ[𝓝 x] g) : e.directionalDeriv i f x = e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv, h.fderiv_eq]

theorem directionalDeriv_sub {f g : RealFourSpace → A} (i : Fin 4) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : e.directionalDeriv i (fun y => f y - g y) x = e.directionalDeriv i f x - e.directionalDeriv i g x := by
  simp [Frame.directionalDeriv, fderiv_fun_sub hf hg]

theorem directionalDeriv_add {f g : RealFourSpace → A} (i : Fin 4) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : e.directionalDeriv i (fun y => f y + g y) x = e.directionalDeriv i f x + e.directionalDeriv i g x := by
  simp [Frame.directionalDeriv, fderiv_fun_add hf hg]

theorem directionalDeriv_sum {f : Fin 4 → RealFourSpace → A} (i : Fin 4) (hf : ∀ m, DifferentiableAt ℝ (f m) x) :
    e.directionalDeriv i (fun y => ∑ m, f m y) x = ∑ m, e.directionalDeriv i (f m) x := by
  simp [Frame.directionalDeriv, fderiv_fun_sum (fun m _ => hf m)]

theorem directionalDeriv_smul {c : RealFourSpace → ℝ} {f : RealFourSpace → A} (i : Fin 4) (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) :
    e.directionalDeriv i (fun y => c y • f y) x = c x • e.directionalDeriv i f x + e.directionalDeriv i c x • f x := by
  simp [Frame.directionalDeriv, fderiv_fun_smul hc hf]

theorem directionalDeriv_bilinear {A' A'' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup A'']
    [NormedSpace ℝ A''] (B : A →L[ℝ] A' →L[ℝ] A'') {f : RealFourSpace → A} {g : RealFourSpace → A'} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    e.directionalDeriv i (fun y => B (f y) (g y)) x = B (e.directionalDeriv i f x) (g x) + B (f x) (e.directionalDeriv i g x) := by
  simp [Frame.directionalDeriv, B.fderiv_of_bilinear hf hg, add_comm]

theorem sum_smul_sum_smul_eq_sum_mul_smul (a : Fin 4 → ℝ) (b : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → A) :
    ∑ m, a m • ∑ l, b m l • v l = ∑ l, (∑ m, a m * b m l) • v l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm
end

theorem contDiffOn_coframe (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := by
  intro y hy
  obtain ⟨E, hE⟩ := he.isInvertible y hy
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e y) := hE ▸ contDiffAt_map_inverse E
  exact h1.comp_contDiffWithinAt y (he.contDiffOn y hy)

theorem vectorFieldBracket_basisVector_eq_sub (i j : Fin 4) : VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) =
    fun y => e.directionalDeriv i (e.basisVector j) y - e.directionalDeriv j (e.basisVector i) y := by
  funext y; simp [VectorField.lieBracket_eq, Frame.directionalDeriv]

theorem contDiffOn_structureCoeff (he : e.IsSmoothOn U) (i j k : Fin 4) : ContDiffOn ℝ ∞ (e.structureCoeff i j k) U := by
  have h1 : ContDiffOn ℝ ∞ (fun y => e.coframe y (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) y)) U := by
    rw [vectorFieldBracket_basisVector_eq_sub]
    exact (contDiffOn_coframe he).clm_apply ((contDiffOn_directionalDeriv he i (contDiffOn_basisVector he j)).sub (contDiffOn_directionalDeriv he j (contDiffOn_basisVector he i)))
  exact (piLpProj ℝ k).contDiff.comp_contDiffOn h1

theorem directionalDeriv_sub_directionalDeriv_eq_sum [Fact CovariantDerivCommutatorIdentities] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (he : e.IsSmoothOn U) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) (i j : Fin 4) :
    e.directionalDeriv i (e.directionalDeriv j u) x - e.directionalDeriv j (e.directionalDeriv i u) x = ∑ k, e.structureCoeff i j k x • e.directionalDeriv k u x := by
  have h := ((Fact.out : CovariantDerivCommutatorIdentities) W e U 0 u he contDiffOn_const hu).2.1 x hx i j
  have hc : ∀ k (v : RealFourSpace → W), covariantDerivAlong e (0 : Connection W) k v = e.directionalDeriv k v := fun k v => by
    funext y; simp [covariantDerivAlong]
  have h0 : curvature e (0 : Connection W) x i j = 0 := by simp [curvature, Frame.directionalDeriv]
  simp only [hc, h0] at h
  simpa using h

theorem sum_structureCoeff_directionalDeriv_eq_iterated_commutator [Fact CovariantDerivCommutatorIdentities] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (he : e.IsSmoothOn U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (i j k : Fin 4) :
    ∑ m, e.structureCoeff i j m x • ∑ l, e.structureCoeff m k l x • e.directionalDeriv l f x - ∑ m, e.directionalDeriv k (e.structureCoeff i j m) x • e.directionalDeriv m f x =
      (e.directionalDeriv i (e.directionalDeriv j (e.directionalDeriv k f)) x - e.directionalDeriv j (e.directionalDeriv i (e.directionalDeriv k f)) x) -
        (e.directionalDeriv k (e.directionalDeriv i (e.directionalDeriv j f)) x - e.directionalDeriv k (e.directionalDeriv j (e.directionalDeriv i f)) x) := by
  have hU := he.isOpen
  have sm1 : ∀ p, ContDiffOn ℝ ∞ (e.directionalDeriv p f) U := fun p => contDiffOn_directionalDeriv he p hf
  have hsm₂ : ∀ p q, ContDiffOn ℝ ∞ (e.directionalDeriv p (e.directionalDeriv q f)) U := fun p q => contDiffOn_directionalDeriv he p (sm1 q)
  have h1 := directionalDeriv_sub_directionalDeriv_eq_sum he (sm1 k) hx i j
  have h2 : e.directionalDeriv k (fun y => e.directionalDeriv i (e.directionalDeriv j f) y - e.directionalDeriv j (e.directionalDeriv i f) y) x =
      e.directionalDeriv k (e.directionalDeriv i (e.directionalDeriv j f)) x - e.directionalDeriv k (e.directionalDeriv j (e.directionalDeriv i f)) x :=
    directionalDeriv_sub k (differentiableAt_of_contDiffOn_of_isOpen hU (hsm₂ i j) hx) (differentiableAt_of_contDiffOn_of_isOpen hU (hsm₂ j i) hx)
  have h3 : (fun y => e.directionalDeriv i (e.directionalDeriv j f) y - e.directionalDeriv j (e.directionalDeriv i f) y) =ᶠ[𝓝 x]
      (fun y => ∑ m, e.structureCoeff i j m y • e.directionalDeriv m f y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => directionalDeriv_sub_directionalDeriv_eq_sum he hf hy i j
  have h4 : e.directionalDeriv k (fun y => ∑ m, e.structureCoeff i j m y • e.directionalDeriv m f y) x =
      ∑ m, (e.structureCoeff i j m x • e.directionalDeriv k (e.directionalDeriv m f) x + e.directionalDeriv k (e.structureCoeff i j m) x • e.directionalDeriv m f x) := by
    rw [directionalDeriv_sum (f := fun m y => e.structureCoeff i j m y • e.directionalDeriv m f y) k
      (fun m => (differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_structureCoeff he i j m) hx).smul (differentiableAt_of_contDiffOn_of_isOpen hU (sm1 m) hx))]
    exact Finset.sum_congr rfl fun m _ => directionalDeriv_smul k (differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_structureCoeff he i j m) hx) (differentiableAt_of_contDiffOn_of_isOpen hU (sm1 m) hx)
  have h5 : ∀ m, e.directionalDeriv m (e.directionalDeriv k f) x - e.directionalDeriv k (e.directionalDeriv m f) x = ∑ l, e.structureCoeff m k l x • e.directionalDeriv l f x :=
    fun m => directionalDeriv_sub_directionalDeriv_eq_sum he hf hx m k
  rw [h1, ← h2, directionalDeriv_congr_of_eventuallyEq k h3, h4]
  simp_rw [← h5]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

theorem cyclic_directionalDeriv_structureCoeff_eq_sum [Fact CovariantDerivCommutatorIdentities] (he : e.IsSmoothOn U) (hx : x ∈ U) (i j k l : Fin 4) :
    e.directionalDeriv k (e.structureCoeff i j l) x + e.directionalDeriv i (e.structureCoeff j k l) x + e.directionalDeriv j (e.structureCoeff k i l) x =
      ∑ m, (e.structureCoeff i j m x * e.structureCoeff m k l x + e.structureCoeff j k m x * e.structureCoeff m i l x + e.structureCoeff k i m x * e.structureCoeff m j l x) := by
  have hf : ContDiffOn ℝ ∞ (fun y : RealFourSpace => y) U := contDiffOn_id
  have hX : ∀ p, e.directionalDeriv p (fun y : RealFourSpace => y) x = e x (EuclideanSpace.single p 1) := fun p => by
    simp [Frame.directionalDeriv, Frame.basisVector]
  have h1 := sum_structureCoeff_directionalDeriv_eq_iterated_commutator he hf hx i j k
  have h2 := sum_structureCoeff_directionalDeriv_eq_iterated_commutator he hf hx j k i
  have h3 := sum_structureCoeff_directionalDeriv_eq_iterated_commutator he hf hx k i j
  have h0 : (∑ m, e.structureCoeff i j m x • ∑ l, e.structureCoeff m k l x • e.directionalDeriv l (fun y : RealFourSpace => y) x -
      ∑ m, e.directionalDeriv k (e.structureCoeff i j m) x • e.directionalDeriv m (fun y : RealFourSpace => y) x) +
      (∑ m, e.structureCoeff j k m x • ∑ l, e.structureCoeff m i l x • e.directionalDeriv l (fun y : RealFourSpace => y) x -
      ∑ m, e.directionalDeriv i (e.structureCoeff j k m) x • e.directionalDeriv m (fun y : RealFourSpace => y) x) +
      (∑ m, e.structureCoeff k i m x • ∑ l, e.structureCoeff m j l x • e.directionalDeriv l (fun y : RealFourSpace => y) x -
      ∑ m, e.directionalDeriv j (e.structureCoeff k i m) x • e.directionalDeriv m (fun y : RealFourSpace => y) x) = 0 := by
    rw [h1, h2, h3]; abel
  simp only [hX, sum_smul_sum_smul_eq_sum_mul_smul] at h0
  set coef : Fin 4 → ℝ := fun l => ∑ m, (e.structureCoeff i j m x * e.structureCoeff m k l x + e.structureCoeff j k m x * e.structureCoeff m i l x +
    e.structureCoeff k i m x * e.structureCoeff m j l x) - (e.directionalDeriv k (e.structureCoeff i j l) x + e.directionalDeriv i (e.structureCoeff j k l) x + e.directionalDeriv j (e.structureCoeff k i l) x)
    with hcoef
  have hw : ∑ l, coef l • e x (EuclideanSpace.single l 1) = 0 := by
    rw [← h0]
    simp only [hcoef, sub_smul, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  obtain ⟨E, hE⟩ := he.isInvertible x hx
  have hinj : Function.Injective (e x) := by rw [← hE]; exact E.injective
  have hv : (∑ l, coef l • EuclideanSpace.single l (1 : ℝ) : RealFourSpace) = 0 :=
    hinj (by simpa [map_sum, map_smul] using hw)
  have hl : coef l = 0 := by
    have := congrArg (fun v : RealFourSpace => v l) hv
    simpa [Pi.single_apply] using this
  simp only [hcoef] at hl
  linarith

end FieldStrengthJetIdentity
end MonopoleEquations
