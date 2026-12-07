import MonopoleEquations.CollarDepthCharts.DeckFoldRelationBasic
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.DeckTranslationRelation
open MonopoleEquations.BubbleGluing

lemma apply_add_int_mul_eq_add_int_mul (f : ℝ → ℂ) (P : ℝ) (c : ℂ) (h : ∀ s, f (s + P) = f s + c) (j : ℤ) (s : ℝ) :
    f (s + j * P) = f s + j * c := by
  have hn : ∀ n : ℕ, ∀ s, f (s + n * P) = f s + n * c := by
    intro n; induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [show s + ((n + 1 : ℕ) : ℝ) * P = (s + n * P) + P by push_cast; ring, h, ih]; push_cast; ring
  rcases j with n | n
  · simpa using hn n s
  · have := hn (n + 1) (s + (Int.negSucc n : ℝ) * P)
    rw [show s + (Int.negSucc n : ℝ) * P + ((n + 1 : ℕ) : ℝ) * P = s by
      rw [Int.cast_negSucc]; push_cast; ring] at this
    rw [this, Int.cast_negSucc]; push_cast; ring

def complexPairLinearMap : (ℂ × ℂ) →ₗ[ℝ] RealFourSpace where
  toFun := complexPairToRealFourSpace
  map_add' a b := by ext i; fin_cases i <;> simp [complexPairToRealFourSpace]
  map_smul' r a := by ext i; fin_cases i <;> simp [complexPairToRealFourSpace]

def toRealFourSpaceCLM : (ℂ × ℂ) →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap complexPairLinearMap

lemma toRealFourSpaceCLM_apply (p : ℂ × ℂ) : toRealFourSpaceCLM p = complexPairToRealFourSpace p := rfl

lemma complexPairToRealFourSpace_injective : Function.Injective complexPairToRealFourSpace := fun a b h => by
  rw [← realFourSpaceToComplexPair_complexPairToRealFourSpace a, ← realFourSpaceToComplexPair_complexPairToRealFourSpace b, h]

abbrev coordProj (i : Fin 4) : RealFourSpace →L[ℝ] ℝ := EuclideanSpace.proj i

variable {g : GluingData} (X : ExtendedCollar g)

lemma realFourSpaceToComplexPair_collarChart (y : RealFourSpace) : realFourSpaceToComplexPair (X.collarChart y) = ((X.heightFunction (y 2) : ℂ) + (y 3 : ℂ) * I, X.collarMap (y 1, y 0)) :=
  realFourSpaceToComplexPair_complexPairToRealFourSpace _

lemma contDiffAt_collarMap {θ n : ℝ} (hn : |n| < 11) : ContDiffAt ℝ ∞ X.collarMap (θ, n) :=
  contMDiffAt_iff_contDiffAt.1 (X.isLocalDiffeomorphAt_collarMap θ n hn).contMDiffAt

lemma collarChart_eq : X.collarChart = fun y : RealFourSpace => toRealFourSpaceCLM ((X.heightFunction (y 2) : ℂ) + (y 3 : ℂ) * I, X.collarMap (y 1, y 0)) := rfl

lemma contDiffAt_collarChart (hH : ContDiff ℝ ∞ X.heightFunction) {y : RealFourSpace} (hy : |y 0| < 11) : ContDiffAt ℝ ∞ X.collarChart y := by
  have h1 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => ((X.heightFunction (y 2) : ℂ) + (y 3 : ℂ) * I)) y := by
    have a : ContDiff ℝ ∞ (fun y : RealFourSpace => X.heightFunction (y 2)) := hH.comp (coordProj 2).contDiff
    have b : ContDiff ℝ ∞ (fun y : RealFourSpace => y 3) := (coordProj 3).contDiff
    exact ((ofRealCLM.contDiff.comp a).add ((ofRealCLM.contDiff.comp b).mul contDiff_const)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => X.collarMap (y 1, y 0)) y := by
    have q : ContDiff ℝ ∞ (fun y : RealFourSpace => (y 1, y 0)) := (coordProj 1).contDiff.prodMk (coordProj 0).contDiff
    exact (contDiffAt_collarMap X hy).comp y q.contDiffAt
  rw [collarChart_eq]
  exact toRealFourSpaceCLM.contDiff.contDiffAt.comp y (h1.prodMk h2)

lemma eventually_abs_apply_zero_lt_eleven {y : RealFourSpace} (hy : |y 0| < 11) : ∀ᶠ y' in 𝓝 y, |y' 0| < 11 :=
  ((coordProj 0).continuous.abs.continuousAt).eventually_lt continuousAt_const hy

lemma isSmoothNear_collarChart (hH : ContDiff ℝ ∞ X.heightFunction) {y : RealFourSpace} (hy : |y 0| < 11) : IsSmoothNear X.collarChart y :=
  (eventually_abs_apply_zero_lt_eleven hy).mono fun _ h => contDiffAt_collarChart X hH h

lemma hasFDerivAt_collarChart (hH : ContDiff ℝ ∞ X.heightFunction) {y : RealFourSpace} (hy : |y 0| < 11) :
    HasFDerivAt X.collarChart (toRealFourSpaceCLM ∘L ((ofRealCLM ∘L (deriv X.heightFunction (y 2) • coordProj 2) + (coordProj 3).smulRight I).prod
      (fderiv ℝ X.collarMap (y 1, y 0) ∘L (coordProj 1).prod (coordProj 0)))) y := by
  have ha : HasFDerivAt (fun y : RealFourSpace => X.heightFunction (y 2)) (deriv X.heightFunction (y 2) • coordProj 2) y :=
    ((hH.differentiable (by simp)) (y 2)).hasDerivAt.comp_hasFDerivAt y (coordProj 2).hasFDerivAt
  have e1 : (fun y : RealFourSpace => ((X.heightFunction (y 2) : ℂ) + (y 3 : ℂ) * I)) =
      fun y => ofRealCLM (X.heightFunction (y 2)) + (coordProj 3).smulRight I y := by
    funext y; simp [Complex.real_smul]
  have h1 : HasFDerivAt (fun y : RealFourSpace => ((X.heightFunction (y 2) : ℂ) + (y 3 : ℂ) * I))
      (ofRealCLM ∘L (deriv X.heightFunction (y 2) • coordProj 2) + (coordProj 3).smulRight I) y := by
    rw [e1]; exact (ofRealCLM.hasFDerivAt.comp y ha).add ((coordProj 3).smulRight I).hasFDerivAt
  have h2 : HasFDerivAt (fun y : RealFourSpace => X.collarMap (y 1, y 0)) (fderiv ℝ X.collarMap (y 1, y 0) ∘L (coordProj 1).prod (coordProj 0)) y :=
    ((contDiffAt_collarMap X hy).differentiableAt (by simp)).hasFDerivAt.comp y ((coordProj 1).prod (coordProj 0)).hasFDerivAt
  rw [collarChart_eq]
  exact toRealFourSpaceCLM.hasFDerivAt.comp y (h1.prodMk h2)

lemma fderiv_collarChart_isInvertible (hH : ContDiff ℝ ∞ X.heightFunction) (hHp : ∀ h, 0 < deriv X.heightFunction h) {y : RealFourSpace} (hy : |y 0| < 11) :
    (fderiv ℝ X.collarChart y).IsInvertible := by
  rw [(hasFDerivAt_collarChart X hH hy).fderiv]
  set F := toRealFourSpaceCLM ∘L ((ofRealCLM ∘L (deriv X.heightFunction (y 2) • coordProj 2) + (coordProj 3).smulRight I).prod
      (fderiv ℝ X.collarMap (y 1, y 0) ∘L (coordProj 1).prod (coordProj 0))) with hF
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv' : toRealFourSpaceCLM (((ofRealCLM ∘L (deriv X.heightFunction (y 2) • coordProj 2) + (coordProj 3).smulRight I).prod
      (fderiv ℝ X.collarMap (y 1, y 0) ∘L (coordProj 1).prod (coordProj 0))) v) = toRealFourSpaceCLM 0 := by rw [map_zero]; exact hv
    have h0 := complexPairToRealFourSpace_injective hv'
    simp only [ContinuousLinearMap.prod_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    obtain ⟨ha, hb⟩ := h0
    have hre := congrArg Complex.re ha
    have him := congrArg Complex.im ha
    simp at hre him
    set e := (X.isLocalDiffeomorphAt_collarMap (y 1) (y 0) hy).mfderivToContinuousLinearEquiv (by simp)
    have he : ∀ w : ℝ × ℝ, e w = fderiv ℝ X.collarMap (y 1, y 0) w := fun w => by
      rw [← mfderiv_eq_fderiv]; rfl
    have hb' : e (v 1, v 0) = e 0 := by
      rw [map_zero, he]; simp at hb; exact hb
    have h10 : ((v 1, v 0) : ℝ × ℝ) = 0 := e.injective hb'
    simp only [Prod.mk_eq_zero] at h10
    have h2 : v 2 = 0 := hre.resolve_left (hHp _).ne'
    ext i; fin_cases i
    · exact h10.2
    · exact h10.1
    · exact h2
    · exact him
  exact ⟨(LinearEquiv.ofInjectiveEndo (F : RealFourSpace →ₗ[ℝ] RealFourSpace) hinj).toContinuousLinearEquiv, by ext; rfl⟩

lemma collarMap_add_int_mul_two_pi {θ n : ℝ} (hn : |n| < 11) (a : ℤ) :
    X.collarMap (θ + a * (2 * π), n) = X.collarMap (θ, n) + g.torusLattice (-a) (2 * a) := by
  have := apply_add_int_mul_eq_add_int_mul (fun t => X.collarMap (t, n)) (2 * π) (g.torusLattice (-1) 2) (fun s => X.collarMap_add_two_pi s n hn) a θ
  rw [this]; simp only [GluingData.torusLattice]; push_cast; ring

lemma isDeckRelated_collarChart_angleShift {y : RealFourSpace} (hy : |y 0| < 11) (a b : ℤ) :
    IsDeckRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y)) := by
  refine isDeckRelated_iff.2 ⟨-a, 2 * a, b, ?_, ?_⟩ <;> rw [realFourSpaceToComplexPair_collarChart, realFourSpaceToComplexPair_collarChart] <;> simp [TubeModelGeometry.angleShift]
  · ring
  · exact collarMap_add_int_mul_two_pi X hy a

lemma isFoldRelated_collarChart_negPlaneInvolution {y : RealFourSpace} (hy : |y 0| < 11) : IsFoldRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.negPlaneInvolution y)) := by
  refine ⟨?_, ?_⟩ <;> rw [realFourSpaceToComplexPair_collarChart, realFourSpaceToComplexPair_collarChart]
  · apply Complex.ext <;> simp [TubeModelGeometry.negPlaneInvolution, X.heightFunction_neg]
  · simpa [TubeModelGeometry.negPlaneInvolution] using X.isReflection_collarMap_neg (y 1) (y 0) hy

lemma exists_angleShift_of_isDeckOrFoldRelated_collarChart (hHi : Function.Injective X.heightFunction) {y y' : RealFourSpace} (hy : |y 0| < 11) (hy' : |y' 0| < 11)
    (h : IsDeckOrFoldRelated g (X.collarChart y) (X.collarChart y')) : ∃ a b : ℤ, y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y ∨
      y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution y) := by
  rcases isDeckOrFoldRelated_iff.1 h with h | ⟨j, k, m, h1, h2⟩
  · obtain ⟨j, k, m, h1, h2⟩ := isDeckRelated_iff.1 h
    rw [realFourSpaceToComplexPair_collarChart, realFourSpaceToComplexPair_collarChart] at h1 h2
    obtain ⟨e0, m', e1⟩ := X.eq_of_collarMap_eq_add_torusLattice _ _ _ _ j k hy hy' h2
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp at hre him
    have e2 := hHi hre
    refine ⟨m', m, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [TubeModelGeometry.angleShift, e0, e1, e2, him]
  · rw [realFourSpaceToComplexPair_collarChart, realFourSpaceToComplexPair_collarChart] at h1 h2
    have hr := isReflection_unique h2 (X.isReflection_collarMap_neg (y 1) (y 0) hy)
    have hy0 : |-y 0| < 11 := by rwa [abs_neg]
    obtain ⟨e0, m', e1⟩ := X.eq_of_collarMap_eq_add_torusLattice _ _ _ _ j k hy0 hy' (sub_eq_iff_eq_add.1 hr)
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp at hre him
    have e2 : y' 2 = -y 2 := hHi (by rw [hre, X.heightFunction_neg])
    refine ⟨m', m, Or.inr ?_⟩
    ext i; fin_cases i <;> simp [TubeModelGeometry.angleShift, TubeModelGeometry.negPlaneInvolution, e0, e1, e2, him]

end MonopoleEquations.DeckTranslationRelation
