import FourManifoldQuotient.CellHolonomy.CoverSegmentHolonomy

open scoped Manifold ContDiff
open Set Metric unitInterval

namespace FourManifoldQuotient
namespace MeridianCoverHolonomy

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {c : TubularInvolution X}
  {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
  (Fl : QuotientFilling c A Sg) {G : Type} [Group G] (H : Holonomy (ZeroSectionTorusCompl Fl) G)

theorem segmentHolonomy_secondAngle_zpow (hcomm : ∀ x y : G, x * y = y * x) (n : ℤ) (p p0 : ↥angleRadiusDomain) :
    segmentHolonomy Fl H p (translateAngles p 0 ((n : ℝ) * (2 * Real.pi)) 0) = segmentHolonomy Fl H p0 (translateAngles p0 0 (2 * Real.pi) 0) ^ n := by
  have := segmentHolonomy_translateAngles_zpow Fl H hcomm (isDeckTranslation_secondAngle_two_pi Fl) n p
  simp only [mul_zero] at this
  rw [this, segmentHolonomy_translateAngles_independent Fl H hcomm (isDeckTranslation_secondAngle_two_pi Fl) p0 p]

theorem segmentHolonomy_diskAngle_zpow (hcomm : ∀ x y : G, x * y = y * x) (n : ℤ) (p p0 : ↥angleRadiusDomain) :
    segmentHolonomy Fl H p (translateAngles p 0 0 ((n : ℝ) * Real.pi)) = segmentHolonomy Fl H p0 (translateAngles p0 0 0 Real.pi) ^ n := by
  have := segmentHolonomy_translateAngles_zpow Fl H hcomm (isDeckTranslation_diskAngle_pi Fl) n p
  simp only [mul_zero] at this
  rw [this, segmentHolonomy_translateAngles_independent Fl H hcomm (isDeckTranslation_diskAngle_pi Fl) p0 p]

theorem mul_telescope_eq_of_comm (hcomm : ∀ x y : G, x * y = y * x) (a b c d e f h0 h1 h2 : G) :
    a * h0 * b⁻¹ * (b * c⁻¹) * (c * h1 * d⁻¹) * (d * e⁻¹) * (e * h2 * f⁻¹) * (f * a⁻¹) =
      h0 * h1 * h2 := by
  have : a * h0 * b⁻¹ * (b * c⁻¹) * (c * h1 * d⁻¹) * (d * e⁻¹) * (e * h2 * f⁻¹) * (f * a⁻¹) =
      a * (h0 * h1 * h2) * a⁻¹ := by group
  rw [this, hcomm a, mul_assoc, mul_inv_cancel, mul_one]

variable (S : FundamentalPiece c) (D : S.JumpHolonomy G)
  (hK : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q) ⦃a b : ZeroSectionTorusCompl Fl⦄ (δ : Path a b),
    (∀ t, (γ t).1 ∈ offFixedLocus c S.piece S.map ∧ (δ t).1 = Fl.quotientMap (S.map (γ t).1)) →
    D.holonomy.toFun γ = D.gaugeFn p * H.toFun δ * (D.gaugeFn q)⁻¹)

theorem apply_mem_genericLocus_of_isArgChangePath {β : C(I, ComplexTwoSpace)} {u u' : ComplexTwoSpace} {b : ℝ} (hA : IsArgChangePath β (offFixedLocus c S.piece S.map) u u' b)
    (s : I) : β s ∈ genericLocus :=
  S.subset_genericLocus (hA.1 s).1

noncomputable def genericLocusPath {β : C(I, ComplexTwoSpace)} {u u' : ComplexTwoSpace} {b : ℝ} (hA : IsArgChangePath β (offFixedLocus c S.piece S.map) u u' b) :
    Path (⟨u, hA.2.1 ▸ apply_mem_genericLocus_of_isArgChangePath S hA 0⟩ : ↥genericLocus) ⟨u', hA.2.2.1 ▸ apply_mem_genericLocus_of_isArgChangePath S hA 1⟩ where
  toFun s := ⟨β s, apply_mem_genericLocus_of_isArgChangePath S hA s⟩
  continuous_toFun := β.continuous.subtype_mk _
  source' := Subtype.ext hA.2.1
  target' := Subtype.ext hA.2.2.1

include hK in
theorem holonomy_genericLocusPath_eq {β : C(I, ComplexTwoSpace)} {u u' : ComplexTwoSpace} {b : ℝ} (hA : IsArgChangePath β (offFixedLocus c S.piece S.map) u u' b)
    (α : C(I, ↥angleRadiusDomain)) (hα : ∀ s, Fl.quotientMap (S.map (β s)) = Fl.quotientMap (c.tube (torusDiskParam (α s).1))) :
    D.holonomy.toFun (genericLocusPath S hA) = D.gaugeFn u * segmentHolonomy Fl H (α 0) (α 1) * (D.gaugeFn u')⁻¹ := by
  rw [hK (genericLocusPath S hA) (coverMapPath Fl α) (fun t => ⟨hA.1 t, (hα t).symm⟩), toFun_coverMapPath]

include hK in
theorem segmentHolonomy_diskAngle_zpow_meridianSign (hcomm : ∀ x y : G, x * y = y * x) (ζ : G)
    (hζ : ∀ (p p' : ↥genericLocus) (γ : Path p p') (β : C(I, ComplexTwoSpace)) (d : ℝ), (∀ t, (γ t).1 = β t) →
      S.faceGluingOneThree.HasPair p p' d → IsArgChangePath β (offFixedLocus c S.piece S.map) p p' d → D.holonomy.toFun γ * D.jump p' p = ζ⁻¹)
    (p0 : ↥angleRadiusDomain) : segmentHolonomy Fl H p0 (translateAngles p0 0 0 Real.pi) ^ S.meridianSign = ζ⁻¹ := by
  obtain ⟨t, r, φ₀, β, p, p', d, hr0, hr1, hZ, hA, hm⟩ := S.exists_meridian_path
  let α : C(I, ↥angleRadiusDomain) := ⟨fun s => ⟨(Complex.arg t.1, Complex.arg t.2,
    φ₀ + S.meridianSign * Real.pi * s, r), mem_angleRadiusDomain.2 ⟨hr0, hr1⟩⟩, by fun_prop⟩
  have hα : ∀ s, Fl.quotientMap (S.map (β s)) = Fl.quotientMap (c.tube (torusDiskParam (α s).1)) := by
    intro s
    rw [hm s]
    congr 2
    simp [torusDiskParam, α, Circle.exp_arg]
  have key := hζ _ _ (genericLocusPath S hA) β d (fun _ => rfl) hZ hA
  rw [holonomy_genericLocusPath_eq Fl H S D hK hA α hα, StandardHolonomyWithJump.jump] at key
  have e0 : D.gaugeFn p * segmentHolonomy Fl H (α 0) (α 1) * (D.gaugeFn p')⁻¹ * (D.gaugeFn p' * (D.gaugeFn p)⁻¹) =
      segmentHolonomy Fl H (α 0) (α 1) := by
    rw [hcomm (D.gaugeFn p)]; group
  rw [e0] at key
  have e2 : α 1 = translateAngles (α 0) 0 0 ((S.meridianSign : ℝ) * Real.pi) := by
    apply Subtype.ext; simp [α, translateAngles]
  rw [e2, segmentHolonomy_diskAngle_zpow Fl H hcomm S.meridianSign (α 0) p0] at key
  exact key

include hK in
theorem segmentHolonomy_secondAngle_zpow_circleLoopSign (hcomm : ∀ x y : G, x * y = y * x) (ζ : G)
    (hζ : ∀ (c1 c2 e1 e2 p15 p45 : ↥genericLocus) (γ0 : Path e2 e1) (γ1 : Path c1 p15) (γ2 : Path p45 c2)
      (β0 β1 β2 : C(I, ComplexTwoSpace)) (d1 d2 d3 b0 b1 b2 : ℝ), (∀ t, (γ0 t).1 = β0 t) →
      (∀ t, (γ1 t).1 = β1 t) → (∀ t, (γ2 t).1 = β2 t) →
      S.faceGluingOneFour.HasPair c1 e1 d1 → S.faceGluingOneFour.HasPair c2 e2 d2 → S.faceGluingFourFive.HasPair p45 p15 d3 →
      IsArgChangePath β0 (offFixedLocus c S.piece S.map) e2 e1 b0 → IsArgChangePath β1 (offFixedLocus c S.piece S.map) c1 p15 b1 →
      IsArgChangePath β2 (offFixedLocus c S.piece S.map) p45 c2 b2 →
      b0 - d1 + b1 - d3 + b2 + d2 = 2 * Real.pi * S.circleLoopDegree →
      D.holonomy.toFun γ0 * D.jump e1 c1 * D.holonomy.toFun γ1 * D.jump p15 p45 * D.holonomy.toFun γ2 * D.jump c2 e2 = ζ ^ S.baseMeridianExponent)
    (p0 : ↥angleRadiusDomain) : segmentHolonomy Fl H p0 (translateAngles p0 0 (2 * Real.pi) 0) ^ S.circleLoopSign = ζ ^ S.baseMeridianExponent := by
  obtain ⟨t₁, z, φ, β, c1, c2, e1, e2, p15, p45, d1, d2, d3, b0, b1, b2, hz0, hz1, hφ01, hφ12, hφ, hW1a,
    hW1b, hW2, hA0, hA1, hA2, hsum, hm⟩ := S.exists_circleLoop_paths
  let αk (k : Fin 3) : C(I, ↥angleRadiusDomain) := ⟨fun s => ⟨(Complex.arg t₁,
    φ k s, Complex.arg z, ‖z‖),
    mem_angleRadiusDomain.2 ⟨norm_pos_iff.2 hz0, hz1⟩⟩, by fun_prop⟩
  have hαk : ∀ k s, Fl.quotientMap (S.map (β k s)) = Fl.quotientMap (c.tube (torusDiskParam (αk k s).1)) := by
    intro k s
    obtain ⟨η, hη, hme⟩ := hm k s
    have htw : torusDiskParam (αk k s).1 =
        ((t₁, Circle.exp (φ k s)), z) := by
      simp only [torusDiskParam, αk, ContinuousMap.coe_mk, Circle.exp_arg]
      congr 1
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    rw [hme, htw]
    rcases hη with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul]; exact quotientMap_tube_neg Fl _ hz0 hz1
  have key := hζ _ _ _ _ _ _ (genericLocusPath S hA0) (genericLocusPath S hA1) (genericLocusPath S hA2) (β 0) (β 1) (β 2)
    d1 d2 d3 b0 b1 b2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hW1a hW1b hW2 hA0 hA1 hA2 hsum
  rw [holonomy_genericLocusPath_eq Fl H S D hK hA0 (αk 0) (hαk 0), holonomy_genericLocusPath_eq Fl H S D hK hA1 (αk 1) (hαk 1),
    holonomy_genericLocusPath_eq Fl H S D hK hA2 (αk 2) (hαk 2)] at key
  simp only [StandardHolonomyWithJump.jump] at key
  rw [mul_telescope_eq_of_comm hcomm] at key
  have j1 : αk 1 0 = αk 0 1 := by apply Subtype.ext; simp [αk, hφ01]
  have j2 : αk 2 0 = αk 1 1 := by apply Subtype.ext; simp [αk, hφ12]
  have j3 : αk 2 1 = translateAngles (αk 0 0) 0 ((S.circleLoopSign : ℝ) * (2 * Real.pi)) 0 := by
    apply Subtype.ext; simp [αk, translateAngles]
    linarith
  rw [j1, j2, segmentHolonomy_mul, segmentHolonomy_mul, j3, segmentHolonomy_secondAngle_zpow Fl H hcomm S.circleLoopSign (αk 0 0) p0] at key
  exact key

end

end MeridianCoverHolonomy
end FourManifoldQuotient
