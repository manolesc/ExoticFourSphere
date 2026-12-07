import MonopoleEquations.GeometricFamilyAssembly.BranchedCoverCoordinates
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BranchedCoverQuotientCharts
open BubbleGluing

lemma scaledLogNorm_exp (g : GluingData) (a : ℂ) : g.scaledLogNorm (Complex.exp a) = a.re / g.heightUnit := by
  simp [GluingData.scaledLogNorm, logNorm, Complex.norm_exp]

section
variable {g : GluingData} {C : FixedCurveCollar g} {Y : Type} [TopologicalSpace Y] [ChartedSpace RealFourSpace Y] [ClosedFourManifold Y]
  (M : QuotientModel g C Y)

lemma extendedCoverMap_expChart_eq_iff_isDeckRelated (hPi : ExtendedCoverMapProperties) (hg : g.IsAdmissible) {x x' : RealFourSpace} (hx : expChart x ∈ g.extendedCoverDomain) (hx' : expChart x' ∈ g.extendedCoverDomain) :
    M.extendedCoverMap (expChart x) = M.extendedCoverMap (expChart x') ↔ IsDeckRelated g x x' := by
  rw [((hPi g hg C Y M).2.2.2.1 _ hx _ hx').1]
  simp only [expChart, IsDeckRelated]
  constructor
  · rintro ⟨h1, j, k, h2⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨j, k, m, Prod.ext hm h2⟩
  · rintro ⟨j, k, m, h⟩
    rw [h]
    refine ⟨?_, j, k, rfl⟩
    simp only
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, rfl⟩

lemma involution_extendedCoverMap_eq_iff_exists_fold_deck (hPi : ExtendedCoverMapProperties) (hZ : ExtendedCoverCoordsPropertiesHold) (hg : g.IsAdmissible) {x x' : RealFourSpace} (hx : expChart x ∈ g.extendedCoverDomain) (hx' : expChart x' ∈ g.extendedCoverDomain) :
    M.tubularInvolution.involution (M.extendedCoverMap (expChart x)) = M.extendedCoverMap (expChart x') ↔ ∃ x'', IsFoldRelated g x x'' ∧ IsDeckRelated g x'' x' := by
  rw [((hPi g hg C Y M).2.2.2.1 _ hx _ hx').2]
  have hconj : ∀ a : ℂ, (conj (Complex.exp a))⁻¹ = Complex.exp (-conj a) := by
    intro a; rw [← Complex.exp_conj, Complex.exp_neg]
  simp only [expChart, IsDeckRelated, IsFoldRelated]
  constructor
  · rintro ⟨-, h1, j, k, h2⟩
    rw [hconj] at h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair x).1, (realFourSpaceToComplexPair x').2 + g.torusLattice j k), ⟨by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace], by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact h2⟩,
      -j, -k, m, ?_⟩
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
    refine Prod.ext hm ?_
    simp only [GluingData.torusLattice]; push_cast; ring
  · rintro ⟨x'', ⟨hf1, hf2⟩, j, k, m, h⟩
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hx'
    have m1 := ((hZ g hg).fst_ne_zero_and_neg_one_lt_scaledLogNorm _ _ ha).2
    have m2 := ((hZ g hg).fst_ne_zero_and_neg_one_lt_scaledLogNorm _ _ ha').2
    simp only [expChart] at m1 m2
    rw [h, hf1] at m2
    rw [scaledLogNorm_exp] at m1 m2
    have e : (-(conj (realFourSpaceToComplexPair x).1) + (m : ℂ) * (2 * (π : ℂ) * Complex.I)).re = -(realFourSpaceToComplexPair x).1.re := by simp
    rw [e, neg_div] at m2
    refine ⟨?_, ?_, -j, -k, ?_⟩
    · rw [scaledLogNorm_exp, abs_lt]
      exact ⟨m1, by linarith⟩
    · rw [h, hf1, hconj, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, rfl⟩
    · rw [h]
      convert hf2 using 1
      simp only [GluingData.torusLattice]; push_cast; ring
end

section
variable {g : GluingData} (X' : ExtendedCollar g) {Y : Type} [TopologicalSpace Y] [ChartedSpace RealFourSpace Y] [ClosedFourManifold Y]
  (M : QuotientModel g X'.collar Y)

lemma invTubeRadius_pos : (0 : ℝ) < TubeModelGeometry.invTubeRadius := by norm_num [TubeModelGeometry.invTubeRadius]

lemma tube_adaptedChartMap_eq_extendedCoverMap (hPi : ExtendedCoverMapProperties) (hg : g.IsAdmissible) (y : RealFourSpace) (hy : evenCoordsNorm y < TubeModelGeometry.invTubeRadius) :
    M.tubularInvolution.tube (TubeModelGeometry.adaptedChartMap y) = M.extendedCoverMap (expChart (X'.collarChart y)) := by
  have r0p := invTubeRadius_pos
  set z : ℂ := TubeModelGeometry.evenCoordsToComplex y / (TubeModelGeometry.invTubeRadius : ℂ) with hzdef
  have hz : ‖z‖ < 1 := by
    rw [hzdef, norm_div, Complex.norm_real, Real.norm_of_nonneg r0p.le, div_lt_one r0p]
    exact hy
  have key := ((hPi g hg X'.collar Y M).2.2.2.2 (Circle.exp (y 3)) (y 1) z hz).2
  unfold TubeModelGeometry.adaptedChartMap
  rw [key]
  congr 1
  have hre : z.re = y 0 / TubeModelGeometry.invTubeRadius := by simp [hzdef, TubeModelGeometry.evenCoordsToComplex, Complex.div_ofReal_re]
  have him : z.im = y 2 / TubeModelGeometry.invTubeRadius := by simp [hzdef, TubeModelGeometry.evenCoordsToComplex, Complex.div_ofReal_im]
  have bre : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have bim : |z.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  simp only [FixedCurveCollar.coverCoords, expChart, realFourSpaceToComplexPair_collarChart]
  rw [X'.collar_heightFunction_eq _ bim, X'.collar_collarMap_eq _ _ bre, hre, him, mul_div_cancel₀ _ r0p.ne', mul_div_cancel₀ _ r0p.ne']
  refine Prod.ext ?_ rfl
  simp only [Circle.coe_exp]
  rw [Complex.exp_add, Complex.ofReal_exp]

lemma exists_eq_extendedCoverMap_of_involution_eq_self (hPi : ExtendedCoverMapProperties) (hg : g.IsAdmissible) (p : Y) (hp : M.tubularInvolution.involution p = p) :
    ∃ y₀ ∈ prongChartDomain, TubeModelGeometry.evenCoordsToComplex y₀ = 0 ∧ p = M.extendedCoverMap (expChart (X'.collarChart y₀)) := by
  obtain ⟨⟨t1, t2⟩, ht⟩ := (M.tubularInvolution.involution_eq_self_iff p).1 hp
  obtain ⟨θm, rfl⟩ := Circle.exp_surjective t1
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t2
  set y₀ : RealFourSpace := WithLp.toLp 2 ![0, θ, 0, θm] with hy₀
  have hpz : TubeModelGeometry.evenCoordsToComplex y₀ = 0 := by apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, hy₀]
  have had : TubeModelGeometry.adaptedChartMap y₀ = ((Circle.exp θm, Circle.exp θ), 0) := by
    simp only [TubeModelGeometry.adaptedChartMap, hpz, zero_div]
    rw [hy₀]; simp
  refine ⟨y₀, ?_, hpz, ?_⟩
  · simp only [prongChartDomain, mem_ofPred_eq, hy₀]; simp [TubeModelGeometry.invTubeRadius]
  · rw [← ht, ← had, tube_adaptedChartMap_eq_extendedCoverMap X' M hPi hg y₀ (by simp [evenCoordsNorm, hpz, invTubeRadius_pos])]
end

end BranchedCoverQuotientCharts
end MonopoleEquations
