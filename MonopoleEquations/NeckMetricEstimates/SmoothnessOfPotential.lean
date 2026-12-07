import MonopoleEquations.NeckMetricEstimates.FrameFunctionBeyondBaseDepth
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair]

def complexPairToRealFourCLM : (ℂ × ℂ) →L[ℝ] RealFourSpace :=
  piLpCLM ![Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ, Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ,
    Complex.reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ, Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ]

theorem complexPairToRealFourCLM_apply (z : ℂ × ℂ) : complexPairToRealFourCLM z = complexPairToRealFourSpace z := by
  ext i; fin_cases i <;> simp [complexPairToRealFourCLM, complexPairToRealFourSpace]

theorem ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : ofComplexCoords l m v = complexPairToRealFourSpace (l v, m v) := by
  ext i; fin_cases i <;> simp [ofComplexCoords, complexPairToRealFourSpace]

theorem contDiffAt_ofComplexCoords {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m : E → (RealFourSpace →L[ℝ] ℂ)} {x : E}
    (hl : ContDiffAt ℝ ∞ l x) (hm : ContDiffAt ℝ ∞ m x) : ContDiffAt ℝ ∞ (fun y => ofComplexCoords (l y) (m y)) x := by
  have e : ∀ y, ofComplexCoords (l y) (m y) = (complexPairToRealFourCLM ∘L ContinuousLinearMap.inl ℝ ℂ ℂ) ∘L l y +
      (complexPairToRealFourCLM ∘L ContinuousLinearMap.inr ℝ ℂ ℂ) ∘L m y := by
    intro y; ext1 v; ext i; fin_cases i <;> simp [ofComplexCoords_apply, complexPairToRealFourCLM_apply, complexPairToRealFourSpace]
  simp_rw [e]
  exact (contDiffAt_const.clm_comp hl).add (contDiffAt_const.clm_comp hm)

theorem contDiffAt_complexSymmProduct {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → (RealFourSpace →L[ℝ] ℝ)} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) : ContDiffAt ℝ ∞ (fun y => complexSymmProduct (a y) (b y)) x := by
  obtain ⟨L, hL⟩ := complexSecondDerivCalculus_holds.exists_bilinear_complexSymmProduct
  have e : (fun y => complexSymmProduct (a y) (b y)) = fun y => L (a y) (b y) := funext fun y => (hL _ _).symm
  rw [e]
  exact (contDiffAt_const.clm_apply ha).clm_apply hb

theorem contDiff_snd_realFourSpaceToComplexPair : ContDiff ℝ ∞ (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) := by
  have : (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) = fun y => secondComplexCoord y := funext fun y => (secondComplexCoord_apply _).symm
  rw [this]; exact secondComplexCoord.contDiff

theorem contDiff_height : ContDiff ℝ ∞ (fun y : RealFourSpace => BubblingData.height y) := by
  have : (fun y : RealFourSpace => BubblingData.height y) = fun y => -(piLpProj ℝ (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) y := by
    funext y; simp [BubblingData.height]
  rw [this]; exact (piLpProj ℝ (0 : Fin 4)).contDiff.neg

theorem infty_add_one_le_infty : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp

section
variable {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hH : K.StandingHypotheses D CB) {y : RealFourSpace} (hz : (realFourSpaceToComplexPair y).2 ∈ K.gluing.cuspComplement)
include hH hz

theorem contDiffAt_baseDepth : ContDiffAt ℝ ∞ K.baseDepth y := by
  have hB := baseGeometry_of_standingHypotheses hH
  exact (hB.contDiffOn_depth_contDiff_length_coeff.1.contDiffAt (hB.isOpen_cuspComplement.mem_nhds hz)).comp y contDiff_snd_realFourSpaceToComplexPair.contDiffAt

theorem contDiffAt_shiftedHeight : ContDiffAt ℝ ∞ K.shiftedHeight y :=
  contDiff_height.contDiffAt.add ((contDiffAt_baseDepth hH hz).div_const 2)

end

abbrev TwoParameterSpace : Type := (ℝ × ℝ) × RealFourSpace

theorem contDiff_fst_fst : ContDiff ℝ ∞ (fun Z : TwoParameterSpace => Z.1.1) := contDiff_fst.comp contDiff_fst
theorem contDiff_fst_snd : ContDiff ℝ ∞ (fun Z : TwoParameterSpace => Z.1.2) := contDiff_snd.comp contDiff_fst

section
variable {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hH : K.StandingHypotheses D CB) [Fact ProfileJetBounds] {Z0 : TwoParameterSpace}
  (hz : (realFourSpaceToComplexPair Z0.2).2 ∈ K.gluing.cuspComplement) (hR : K.IsAdmissibleHeightDepth Z0.1.1 (BubblingData.height Z0.2) (K.baseDepth Z0.2))
include hH hz hR

theorem contDiffAt_baseDepth_snd : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.baseDepth Z.2) Z0 :=
  (contDiffAt_baseDepth hH hz).comp Z0 contDiffAt_snd

theorem contDiffAt_widthAt : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.widthAt Z.1.1 Z.2) Z0 := by
  have h := ((Fact.out : ProfileJetBounds).1 K hH.1 _ _ _ hR).2.1.self_of_nhds
  have h3 := h.comp Z0 (contDiff_fst_fst.contDiffAt.prodMk (contDiffAt_baseDepth_snd hH hz hR))
  exact h3

theorem widthAt_pos : 0 < K.widthAt Z0.1.1 Z0.2 := by
  have := hR.1; have := hR.2.1; have := hR.2.2.2
  show 0 < K.widthOfDepth _ _
  linarith

theorem contDiffAt_potentialPerturbation : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.potentialPerturbation Z.1.1 (BubblingData.height Z.2, K.baseDepth Z.2)) Z0 := by
  have h := ((Fact.out : ProfileJetBounds).1 K hH.1 _ _ _ hR).1.self_of_nhds
  exact h.comp Z0 (contDiff_fst_fst.contDiffAt.prodMk ((contDiff_height.comp contDiff_snd).contDiffAt.prodMk (contDiffAt_baseDepth_snd hH hz hR)))

theorem contDiffAt_logDensity : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => (K.baseData.baseData Z.1.2).logDensity (realFourSpaceToComplexPair Z.2).2) Z0 := by
  have hB := baseGeometry_of_standingHypotheses hH
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (K.baseData.baseData q.1).logDensity q.2) (Z0.1.2, (realFourSpaceToComplexPair Z0.2).2) :=
    hB.contDiffOn_density.contDiffAt ((isOpen_univ.prod hB.isOpen_cuspComplement).mem_nhds (Set.mk_mem_prod (mem_univ _) hz))
  exact h.comp Z0 (contDiff_fst_snd.contDiffAt.prodMk (contDiff_snd_realFourSpaceToComplexPair.comp contDiff_snd).contDiffAt)

theorem contDiffAt_potential : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.potential Z.1.1 Z.1.2 Z.2) Z0 :=
  (contDiffAt_logDensity hH hz hR).add (contDiffAt_potentialPerturbation hH hz hR)

theorem contDiffAt_phaseDifferential : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => (K.baseData.baseData Z.1.2).phaseDifferential (realFourSpaceToComplexPair Z.2).2) Z0 := by
  have hB := baseGeometry_of_standingHypotheses hH
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (K.baseData.baseData q.1).phaseDifferential q.2) (Z0.1.2, (realFourSpaceToComplexPair Z0.2).2) :=
    hB.contDiffOn_connectionForm.contDiffAt ((isOpen_univ.prod hB.isOpen_cuspComplement).mem_nhds (Set.mk_mem_prod (mem_univ _) hz))
  exact h.comp Z0 (contDiff_fst_snd.contDiffAt.prodMk (contDiff_snd_realFourSpaceToComplexPair.comp contDiff_snd).contDiffAt)

theorem contDiffAt_fderiv_baseDataCoord : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => fderiv ℝ (K.baseData.baseData Z.1.2).coord (realFourSpaceToComplexPair Z.2).2) Z0 := by
  have hB := baseGeometry_of_standingHypotheses hH
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (K.baseData.baseData q.1).coord q.2) (Z0.1.2, (realFourSpaceToComplexPair Z0.2).2) :=
    hB.contDiffOn_coord.contDiffAt ((isOpen_univ.prod hB.isOpen_cuspComplement).mem_nhds (Set.mk_mem_prod (mem_univ _) hz))
  have h3 := h.comp (Z0, (realFourSpaceToComplexPair Z0.2).2) ((contDiff_fst_snd.comp contDiff_fst).contDiffAt.prodMk
    (contDiffAt_snd (p := ((Z0, (realFourSpaceToComplexPair Z0.2).2) : TwoParameterSpace × ℂ))))
  have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (Z : TwoParameterSpace) (w : ℂ) => (K.baseData.baseData Z.1.2).coord w)
      (Z0, (realFourSpaceToComplexPair Z0.2).2) := h3
  exact h2.fderiv (contDiff_snd_realFourSpaceToComplexPair.comp contDiff_snd).contDiffAt infty_add_one_le_infty

theorem contDiffAt_coframe : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.coframe Z.1.2 Z.2) Z0 :=
  contDiffAt_ofComplexCoords (contDiffAt_const.add ((contDiffAt_phaseDifferential hH hz hR).clm_comp contDiffAt_const))
    ((contDiffAt_fderiv_baseDataCoord hH hz hR).clm_comp contDiffAt_const)

end

end MonopoleEquations.SmoothParameterDependence
