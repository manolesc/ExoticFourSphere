import MonopoleEquations.GeometricFamilyAssembly.ExtendedCoverQuotientFibers
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BranchedCoverQuotientCharts
open BubbleGluing

lemma simplyConnectedFillingMatrix_eq_gluingMatrix : simplyConnectedFillingMatrix = TubeModelGeometry.gluingMatrix (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma exists_fillingGluingMap_eq_of_snd_ne_zero (q : CircleProdCircle × ℂ) (hq : q.2 ≠ 0) : ∃ p : CircleProdCircle × ℂ, fillingGluingMap simplyConnectedFillingMatrix p = q := by
  obtain ⟨⟨s1, s2⟩, u⟩ := q
  simp only at hq
  set v : ℂ := (‖u‖ : ℂ) * ((s2⁻¹ : Circle) : ℂ) with hv
  have hph : phase v = s2⁻¹ := by
    unfold phase; rw [hv, Complex.arg_real_mul _ (norm_pos_iff.2 hq), Circle.exp_arg]
  have hnv : ‖v‖ = ‖u‖ := by simp [hv, Circle.norm_coe]
  refine ⟨((s1, phase u * s2 ^ (3 : ℤ)), v), ?_⟩
  simp only [fillingGluingMap, hph, hnv]
  have e00 : simplyConnectedFillingMatrix 0 0 = 0 := rfl
  have e01 : simplyConnectedFillingMatrix 0 1 = -1 := rfl
  have e10 : simplyConnectedFillingMatrix 1 0 = 1 := rfl
  have e11 : simplyConnectedFillingMatrix 1 1 = 3 := rfl
  rw [e00, e01, e10, e11]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · simp
  · simp only [zpow_one, inv_zpow', mul_assoc]
    rw [show s2 ^ (3 : ℤ) * s2 ^ (-3 : ℤ) = 1 by rw [← zpow_add]; simp, mul_one]
    simp only [phase, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I u

section
variable {g : GluingData} (X' : ExtendedCollar g)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace RealFourSpace Y] [ClosedFourManifold Y] (M : QuotientModel g X'.collar Y)
  {S : Type} [TopologicalSpace S] [ChartedSpace RealFourSpace S] (Fl : QuotientFilling M.tubularInvolution simplyConnectedFillingMatrix S)

lemma solidTorusMap_fillingChartMap_eq_of_fillingGluingMap_eq (hPi : ExtendedCoverMapProperties) (hCh : TubeModelGeometry.TubeAndFillingCharts) (hg : g.IsAdmissible) (w : RealFourSpace) (hw : TubeModelGeometry.evenCoordsToComplex w ≠ 0)
    (hw' : ‖TubeModelGeometry.evenCoordsToComplex w‖ < 4 * TubeModelGeometry.invTubeRadius ^ 2) (y : RealFourSpace) (h : fillingGluingMap simplyConnectedFillingMatrix (TubeModelGeometry.fillingChartMap (-1) w) = TubeModelGeometry.branchedCoverMap y) :
    Fl.solidTorusMap (TubeModelGeometry.fillingChartMap (-1) w) = Fl.quotientMap (M.extendedCoverMap (expChart (X'.collarChart y))) ∧ 4 * evenCoordsNorm y ^ 2 = ‖TubeModelGeometry.evenCoordsToComplex w‖ := by
  obtain ⟨-, -, -, hnorm, -⟩ := hCh.2.2.2.2.2 (-1) (Or.inr rfl)
  have r0p := invTubeRadius_pos
  have h4 : 0 < 4 * TubeModelGeometry.invTubeRadius ^ 2 := by positivity
  have hv := hnorm w
  have hv0 : (TubeModelGeometry.fillingChartMap (-1) w).2 ≠ 0 := by
    rw [← norm_pos_iff, hv]; exact div_pos (norm_pos_iff.2 hw) h4
  have hv1 : ‖(TubeModelGeometry.fillingChartMap (-1) w).2‖ < 1 := by rw [hv, div_lt_one h4]; exact hw'
  have hn := congrArg (fun p : CircleProdCircle × ℂ => ‖p.2‖) h
  simp only [norm_fillingGluingMap_snd, norm_branchedCoverMap_snd] at hn
  rw [hv] at hn
  have e4 : 4 * evenCoordsNorm y ^ 2 = ‖TubeModelGeometry.evenCoordsToComplex w‖ := by
    field_simp at hn; linarith
  have hr0 : 0 ≤ evenCoordsNorm y := norm_nonneg _
  have hry : evenCoordsNorm y < TubeModelGeometry.invTubeRadius := by nlinarith
  have hglue := Fl.solidTorusMap_eq_quotientMap_tube (TubeModelGeometry.fillingChartMap (-1) w).1 (TubeModelGeometry.fillingChartMap (-1) w).2 (TubeModelGeometry.adaptedChartMap y).1 (TubeModelGeometry.adaptedChartMap y).2 hv0 hv1 h
  refine ⟨?_, e4⟩
  rw [hglue, tube_adaptedChartMap_eq_extendedCoverMap X' M hPi hg y hry]
end

lemma exists_fillingChartMap_eq_branchedCoverMap (hCh : TubeModelGeometry.TubeAndFillingCharts) (y : RealFourSpace) (hy : TubeModelGeometry.evenCoordsToComplex y ≠ 0) :
    ∃ w ∈ {w : RealFourSpace | w 1 ∈ Ico 0 (2 * π) ∧ w 3 ∈ Ico 0 (2 * π)},
      fillingGluingMap simplyConnectedFillingMatrix (TubeModelGeometry.fillingChartMap (-1) w) = TubeModelGeometry.branchedCoverMap y ∧ 4 * evenCoordsNorm y ^ 2 = ‖TubeModelGeometry.evenCoordsToComplex w‖ := by
  have r0p := invTubeRadius_pos
  have hq : (TubeModelGeometry.branchedCoverMap y).2 ≠ 0 := by
    rw [← norm_pos_iff, norm_branchedCoverMap_snd]
    have : 0 < evenCoordsNorm y := norm_pos_iff.2 hy
    positivity
  obtain ⟨p, hp⟩ := exists_fillingGluingMap_eq_of_snd_ne_zero _ hq
  obtain ⟨-, -, hsurj, hnorm, -⟩ := hCh.2.2.2.2.2 (-1) (Or.inr rfl)
  obtain ⟨w, hw, h1, h3⟩ := hsurj p
  refine ⟨w, ⟨h1, h3⟩, by rw [hw, hp], ?_⟩
  have hn := congrArg (fun p : CircleProdCircle × ℂ => ‖p.2‖) hp
  simp only [norm_fillingGluingMap_snd, norm_branchedCoverMap_snd] at hn
  rw [← hw, hnorm] at hn
  field_simp at hn; linarith

end BranchedCoverQuotientCharts
end MonopoleEquations
