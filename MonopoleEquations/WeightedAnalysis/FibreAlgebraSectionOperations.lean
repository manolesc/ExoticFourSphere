import MonopoleEquations.WeightedAnalysis.FibreAlgebraContinuousOperations
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace FibreAlgebraOperations

theorem isRapidlyDecaying_smul_of_left [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e : ℂ → ℝ}
    {f : ℂ → A} (he : IsRapidlyDecaying e) (hf : IsScaledDerivBounded 0 f) : IsRapidlyDecaying fun z => e z • f z := by
  have := isRapidlyDecaying_bilinear_left (ContinuousLinearMap.lsmul ℝ ℝ) he hf
  simpa using this
theorem isRapidlyDecaying_smul_of_right [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e : ℂ → ℝ}
    {f : ℂ → A} (he : IsScaledDerivBounded 0 e) (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => e z • f z := by
  have := isRapidlyDecaying_bilinear_right (ContinuousLinearMap.lsmul ℝ ℝ) he hf
  simpa using this

section
variable {D : CouplingPath}
theorem scalarPart_add (g h : D.FibreAlgebraSectionSpace) : scalarPart (g + h) = scalarPart g + scalarPart h := by
  simp [scalarPart, Prod.fst_add, WithLp.add_fst]
theorem scalarPart_smul (c : ℝ) (g : D.FibreAlgebraSectionSpace) : scalarPart (c • g) = c * scalarPart g := by
  simp [scalarPart, Prod.smul_fst, WithLp.smul_fst]
theorem limitValue_add (g h : D.FibreAlgebraSectionSpace) : limitValue (g + h) = limitValue g + limitValue h := by
  simp [limitValue, Prod.fst_add, WithLp.add_snd]
theorem limitValue_smul (c : ℝ) (g : D.FibreAlgebraSectionSpace) : limitValue (c • g) = c • limitValue g := by
  simp [limitValue, Prod.smul_fst, WithLp.smul_snd]
theorem fibreAlgebraSection_ext {g h : D.FibreAlgebraSectionSpace} (h1 : scalarPart g = scalarPart h) (h2 : limitValue g = limitValue h) (h3 : ∀ z, g.2.1 z = h.2.1 z) : g = h :=
  Prod.ext (WithLp.ofLp_injective 2 (Prod.ext h1 (Subtype.ext h2))) (Subtype.ext (funext h3))
theorem gaugeAlgebraSection_ext {ξ ζ : D.GaugeAlgebraSectionSpace} (h1 : ξ.1.1 = ζ.1.1) (h2 : ∀ z, ξ.2.1 z = ζ.2.1 z) : ξ = ζ :=
  Prod.ext (Subtype.ext h1) (Subtype.ext (funext h2))
end

theorem fibreNegationSymmetry_star [Fact FieldComponentProperties] (w : ModelFibreAlgebra) : fibreNegationSymmetry w.star = (fibreNegationSymmetry w).star := (((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w w).2.1
theorem fibreNegationSymmetry_mul [Fact FieldComponentProperties] (w w' : ModelFibreAlgebra) : fibreNegationSymmetry (w.mul w') = (fibreNegationSymmetry w).mul (fibreNegationSymmetry w') := (((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w w').1
theorem fibreNegationSymmetry_infinitesimalToFibreAlgebra [Fact FieldComponentProperties] (ξ : GaugeAlgebra) : fibreNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeNegationSymmetry ξ) := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ξ
theorem ofGaugeAlgebra_gaugePart_fibreNegationSymmetry [Fact FieldComponentProperties] (w : ModelFibreAlgebra) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fibreNegationSymmetry w).gaugePart = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) := (((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w).2.1
theorem adjointPart_fibreNegationSymmetry_apply [Fact FieldComponentProperties] (w : ModelFibreAlgebra) (ξ : GaugeAlgebra) : (fibreNegationSymmetry w).adjointPart (gaugeNegationSymmetry ξ) = gaugeNegationSymmetry (w.adjointPart ξ) :=
  (((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w).2.2.2.2.1 ξ

def pointwiseStar [Fact TipParallelSectionProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) : D.FibreAlgebraSectionSpace :=
  (WithLp.toLp 2 (scalarPart g, ⟨(limitValue g).star, (((Fact.out : TipParallelSectionProperties) D hD).2.1 _ g.1.snd.2).1⟩),
    ⟨fun z => starCLM (g.2.1 z), clm_comp_mem_rapidEquivariantSubmodule starCLM (fun x => by rw [starCLM_apply, starCLM_apply, fibreNegationSymmetry_star]) g.2.2⟩)
def gaugeSectionInclusion [Fact TipParallelSectionProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (ξ : D.GaugeAlgebraSectionSpace) : D.FibreAlgebraSectionSpace :=
  (WithLp.toLp 2 (0, ⟨bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ.1.1, (((Fact.out : TipParallelSectionProperties) D hD).2.2.1 _ ξ.1.2).1⟩),
    ⟨fun z => infinitesimalToFibreAlgebraCLM (ξ.2.1 z), clm_comp_mem_rapidEquivariantSubmodule infinitesimalToFibreAlgebraCLM (fun x => by rw [infinitesimalToFibreAlgebraCLM_apply, infinitesimalToFibreAlgebraCLM_apply, fibreNegationSymmetry_infinitesimalToFibreAlgebra]) ξ.2.2⟩)
def gaugeSectionProjection [Fact TipParallelSectionProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) : D.GaugeAlgebraSectionSpace :=
  (⟨InfinitesimalGaugeAlgebra.ofGaugeAlgebra (limitValue g).gaugePart, (((Fact.out : TipParallelSectionProperties) D hD).2.1 _ g.1.snd.2).2.1⟩,
    ⟨fun z => (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L gaugePartCLM) (g.2.1 z), clm_comp_mem_rapidEquivariantSubmodule (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L gaugePartCLM)
      (fun x => by simp only [ContinuousLinearMap.comp_apply, gaugePartCLM_apply]; exact ofGaugeAlgebra_gaugePart_fibreNegationSymmetry x) g.2.2⟩)

section
variable [Fact TipParallelSectionProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] {D : CouplingPath} {hD : D.IsAdmissible}
theorem scalarPart_pointwiseStar (g : D.FibreAlgebraSectionSpace) : scalarPart (pointwiseStar D hD g) = scalarPart g := rfl
theorem limitValue_pointwiseStar (g : D.FibreAlgebraSectionSpace) : limitValue (pointwiseStar D hD g) = FibreAlgebraOperations.starCLM (limitValue g) := (starCLM_apply _).symm
theorem pointwiseStar_apply (g : D.FibreAlgebraSectionSpace) (z : ℂ) : (pointwiseStar D hD g).2.1 z = FibreAlgebraOperations.starCLM (g.2.1 z) := rfl
theorem scalarPart_gaugeSectionInclusion (ξ : D.GaugeAlgebraSectionSpace) : scalarPart (gaugeSectionInclusion D hD ξ) = 0 := rfl
theorem limitValue_gaugeSectionInclusion (ξ : D.GaugeAlgebraSectionSpace) : limitValue (gaugeSectionInclusion D hD ξ) = infinitesimalToFibreAlgebraCLM ξ.1.1 := (infinitesimalToFibreAlgebraCLM_apply _).symm
theorem gaugeSectionInclusion_apply (ξ : D.GaugeAlgebraSectionSpace) (z : ℂ) : (gaugeSectionInclusion D hD ξ).2.1 z = infinitesimalToFibreAlgebraCLM (ξ.2.1 z) := rfl
theorem gaugeSectionProjection_limit (g : D.FibreAlgebraSectionSpace) : (gaugeSectionProjection D hD g).1.1 = (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L gaugePartCLM) (limitValue g) := by
  rw [ContinuousLinearMap.comp_apply, gaugePartCLM_apply]; rfl
theorem gaugeSectionProjection_apply (g : D.FibreAlgebraSectionSpace) (z : ℂ) : (gaugeSectionProjection D hD g).2.1 z = (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L gaugePartCLM) (g.2.1 z) := rfl
theorem gaugeAlgebraSection_limit_add (ξ ζ : D.GaugeAlgebraSectionSpace) : (ξ + ζ).1.1 = ξ.1.1 + ζ.1.1 := rfl
theorem gaugeAlgebraSection_limit_smul (c : ℝ) (ξ : D.GaugeAlgebraSectionSpace) : (c • ξ).1.1 = c • ξ.1.1 := rfl
theorem gaugeAlgebraSection_apply_add (ξ ζ : D.GaugeAlgebraSectionSpace) (z : ℂ) : (ξ + ζ).2.1 z = ξ.2.1 z + ζ.2.1 z := rfl
theorem gaugeAlgebraSection_apply_smul (c : ℝ) (ξ : D.GaugeAlgebraSectionSpace) (z : ℂ) : (c • ξ).2.1 z = c • ξ.2.1 z := rfl
theorem fibreAlgebraSection_apply_add (g h : D.FibreAlgebraSectionSpace) (z : ℂ) : (g + h).2.1 z = g.2.1 z + h.2.1 z := rfl
theorem fibreAlgebraSection_apply_smul (c : ℝ) (g : D.FibreAlgebraSectionSpace) (z : ℂ) : (c • g).2.1 z = c • g.2.1 z := rfl
end

end FibreAlgebraOperations

open FibreAlgebraOperations in
theorem existsFibreAlgebraOperations [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] [Fact ExistsSectionOfRapidRemainder] [Fact FieldComponentProperties] :
    ExistsFibreAlgebraOperations := by
  intro D hD
  have PA := (Fact.out : TipParallelSectionProperties) D hD
  have FN := (Fact.out : ExistsSectionOfRapidRemainder) D hD
  have hω : IsWeight connectionWeight := (Fact.out : WeightProperties).2.2.1
  have hωT : IsScaledDerivBounded 0 connectionWeight := (Fact.out : WeightProperties).2.2.2.1
  have hωne : ∀ z ∈ originComplement, connectionWeight z ≠ 0 := fun z hz => (hω.pos z hz).ne'
  have linA := PA.2.2.2.2.2.2.2.1
  have linL := PA.2.2.2.2.2.2.2.2
  have injA : ∀ g h : D.FibreAlgebraSectionSpace, (∀ z ∈ originComplement, fibreAlgebraFunction g z = fibreAlgebraFunction h z) → g = h := by
    intro g h H
    have h0 : g + (-1 : ℝ) • h = 0 := (PA.2.2.2.2.2.1 _).2.2.1 fun z hz => by
      rw [(linA _ _ 0 z).1, (linA h h (-1) z).2, H z hz]; simp
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0; exact h0
  have injL : ∀ g h : D.GaugeAlgebraSectionSpace, (∀ z ∈ originComplement, gaugeAlgebraFunction g z = gaugeAlgebraFunction h z) → g = h := by
    intro g h H
    have h0 : g + (-1 : ℝ) • h = 0 := (PA.2.2.2.2.2.2.1 _).2.2.1 fun z hz => by
      rw [(linL _ _ 0 z).1, (linL h h (-1) z).2, H z hz]; simp
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0; exact h0
  have parA_add : ∀ w w' z, D.fibreAlgebraAngularTransport (w + w') z = D.fibreAlgebraAngularTransport w z + D.fibreAlgebraAngularTransport w' z := fun w w' z => map_add _ _ _
  have parA_smul : ∀ (c : ℝ) w z, D.fibreAlgebraAngularTransport (c • w) z = c • D.fibreAlgebraAngularTransport w z := fun c w z => map_smul _ _ _
  have parL_add : ∀ ξ ξ' z, D.gaugeAlgebraAngularTransport (ξ + ξ') z = D.gaugeAlgebraAngularTransport ξ z + D.gaugeAlgebraAngularTransport ξ' z := fun w w' z => map_add _ _ _
  have parL_smul : ∀ (c : ℝ) ξ z, D.gaugeAlgebraAngularTransport (c • ξ) z = c • D.gaugeAlgebraAngularTransport ξ z := fun c w z => map_smul _ _ _
  have Hmul : ∀ g h : D.FibreAlgebraSectionSpace, ∃ k : D.FibreAlgebraSectionSpace, scalarPart k = scalarPart g * scalarPart h ∧
      limitValue k = scalarPart g • limitValue h + scalarPart h • limitValue g + (limitValue g).mul (limitValue h) ∧ ∀ z ∈ originComplement, fibreAlgebraFunction k z = (fibreAlgebraFunction g z).mul (fibreAlgebraFunction h z) := by
    intro g h
    have hw : scalarPart g • limitValue h + scalarPart h • limitValue g + (limitValue g).mul (limitValue h) ∈ D.fibreAlgebraLimitSubspace :=
      D.fibreAlgebraLimitSubspace.add_mem (D.fibreAlgebraLimitSubspace.add_mem (D.fibreAlgebraLimitSubspace.smul_mem _ h.1.snd.2) (D.fibreAlgebraLimitSubspace.smul_mem _ g.1.snd.2))
        ((PA.2.1 _ g.1.snd.2).2.2.1 _ h.1.snd.2)
    refine FN.1 _ _ _ hw (fun z hz => ?_) ?_
    · rw [(PA.2.2.2.2.2.1 g).2.1 z hz, (PA.2.2.2.2.2.1 h).2.1 z hz, fibreNegationSymmetry_mul]
    · refine isRapidlyDecaying_congr (f := fun z => FibreAlgebraOperations.cutoffDefectScalar z • mulCLM (D.fibreAlgebraAngularTransport (limitValue g) z) (D.fibreAlgebraAngularTransport (limitValue h) z) +
        mulCLM (fibreAlgebraFunction g z) (h.2.1 z) + mulCLM (g.2.1 z) (fibreAlgebraFunction h z) - connectionWeight z • mulCLM (g.2.1 z) (h.2.1 z)) ?_ ?_
      · exact isRapidlyDecaying_sub (isRapidlyDecaying_add (isRapidlyDecaying_add
          (isRapidlyDecaying_smul_of_left isRapidlyDecaying_cutoffDefectScalar (isScaledDerivBounded_zero_bilinear mulCLM (PA.2.1 _ g.1.snd.2).2.2.2.2.1 (PA.2.1 _ h.1.snd.2).2.2.2.2.1))
          (isRapidlyDecaying_bilinear_right mulCLM (PA.2.2.2.2.2.1 g).1 (of_mem_rapidEquivariantSubmodule h.2.2).1))
          (isRapidlyDecaying_bilinear_left mulCLM (of_mem_rapidEquivariantSubmodule g.2.2).1 (PA.2.2.2.2.2.1 h).1))
          (isRapidlyDecaying_smul_of_right hωT (isRapidlyDecaying_bilinear_left mulCLM (of_mem_rapidEquivariantSubmodule g.2.2).1 ((of_mem_rapidEquivariantSubmodule h.2.2).1 0)))
      · intro z hz
        dsimp only
        rw [parA_add, parA_add, parA_smul, parA_smul, (PA.2.2.2.1 (limitValue g) (limitValue h) 0 z).1]
        simp only [← mulCLM_apply]
        unfold fibreAlgebraFunction FibreAlgebraOperations.cutoffDefectScalar
        exact bilinear_affine_expansion_eq mulCLM fibreOne _ _ _ _ _ _ _ _ (hωne z hz) mulCLM_fibreOne_left mulCLM_fibreOne_right
  choose m hm using Hmul
  have Hρ : ∀ (g : D.FibreAlgebraSectionSpace) (ξ : D.GaugeAlgebraSectionSpace), ∃ k : D.GaugeAlgebraSectionSpace, k.1.1 = scalarPart g • ξ.1.1 + (limitValue g).adjointPart ξ.1.1 ∧
      ∀ z ∈ originComplement, gaugeAlgebraFunction k z = (fibreAlgebraFunction g z).adjointPart (gaugeAlgebraFunction ξ z) := by
    intro g ξ
    have hζ : scalarPart g • ξ.1.1 + (limitValue g).adjointPart ξ.1.1 ∈ D.gaugeAlgebraLimitSubspace :=
      D.gaugeAlgebraLimitSubspace.add_mem (D.gaugeAlgebraLimitSubspace.smul_mem _ ξ.1.2) ((PA.2.1 _ g.1.snd.2).2.2.2.1 _ ξ.1.2)
    refine FN.2 _ _ hζ (fun z hz => ?_) ?_
    · rw [(PA.2.2.2.2.2.1 g).2.1 z hz, (PA.2.2.2.2.2.2.1 ξ).2.1 z hz, adjointPart_fibreNegationSymmetry_apply]
    · refine isRapidlyDecaying_congr (f := fun z => FibreAlgebraOperations.cutoffDefectScalar z • adjointPartCLM (D.fibreAlgebraAngularTransport (limitValue g) z) (D.gaugeAlgebraAngularTransport ξ.1.1 z) +
        adjointPartCLM (g.2.1 z) (gaugeAlgebraFunction ξ z) - connectionWeight z • adjointPartCLM (g.2.1 z) (ξ.2.1 z) + adjointPartCLM (fibreAlgebraFunction g z) (ξ.2.1 z)) ?_ ?_
      · exact isRapidlyDecaying_add (isRapidlyDecaying_sub (isRapidlyDecaying_add
          (isRapidlyDecaying_smul_of_left isRapidlyDecaying_cutoffDefectScalar (isScaledDerivBounded_zero_bilinear adjointPartCLM (PA.2.1 _ g.1.snd.2).2.2.2.2.1 (PA.2.2.1 _ ξ.1.2).2.1))
          (isRapidlyDecaying_bilinear_left adjointPartCLM (of_mem_rapidEquivariantSubmodule g.2.2).1 (PA.2.2.2.2.2.2.1 ξ).1))
          (isRapidlyDecaying_smul_of_right hωT (isRapidlyDecaying_bilinear_left adjointPartCLM (of_mem_rapidEquivariantSubmodule g.2.2).1 ((of_mem_rapidEquivariantSubmodule ξ.2.2).1 0))))
          (isRapidlyDecaying_bilinear_right adjointPartCLM (PA.2.2.2.2.2.1 g).1 (of_mem_rapidEquivariantSubmodule ξ.2.2).1)
      · intro z hz
        dsimp only
        rw [parL_add, parL_smul, (PA.2.2.2.1 (limitValue g) (limitValue g) ξ.1.1 z).2.2.2.2.2.1]
        simp only [← adjointPartCLM_apply]
        unfold fibreAlgebraFunction gaugeAlgebraFunction FibreAlgebraOperations.cutoffDefectScalar
        exact inv_smul_map_sub_eq_of_map_one_left adjointPartCLM fibreOne _ _ _ _ _ _ _ (hωne z hz) adjointPartCLM_fibreOne
  choose r hr using Hρ
  have eM : ∀ z ∈ originComplement, ∀ g h, fibreAlgebraFunction (m g h) z = mulCLM (fibreAlgebraFunction g z) (fibreAlgebraFunction h z) := fun z hz g h => by
    rw [(hm g h).2.2 z hz, mulCLM_apply]
  have eR : ∀ z ∈ originComplement, ∀ g ξ, gaugeAlgebraFunction (r g ξ) z = adjointPartCLM (fibreAlgebraFunction g z) (gaugeAlgebraFunction ξ z) := fun z hz g ξ => by
    rw [(hr g ξ).2 z hz, adjointPartCLM_apply]
  let mulLin : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace := LinearMap.mk₂ ℝ m
    (fun g1 g2 h => injA _ _ fun z hz => by
      simp only [eM z hz, (linA _ _ 0 z).1, map_add, ContinuousLinearMap.add_apply])
    (fun c g h => injA _ _ fun z hz => by
      simp only [eM z hz, (linA g g c z).2, (linA (m g h) (m g h) c z).2, map_smul,
        ContinuousLinearMap.smul_apply])
    (fun g h1 h2 => injA _ _ fun z hz => by
      simp only [eM z hz, (linA _ _ 0 z).1, map_add])
    (fun c g h => injA _ _ fun z hz => by
      simp only [eM z hz, (linA h h c z).2, (linA (m g h) (m g h) c z).2, map_smul])
  let ρLin : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.GaugeAlgebraSectionSpace →ₗ[ℝ] D.GaugeAlgebraSectionSpace := LinearMap.mk₂ ℝ r
    (fun g1 g2 ξ => injL _ _ fun z hz => by
      simp only [eR z hz, (linL _ _ 0 z).1, (linA _ _ 0 z).1, map_add, ContinuousLinearMap.add_apply])
    (fun c g ξ => injL _ _ fun z hz => by
      simp only [eR z hz, (linA g g c z).2, (linL (r g ξ) (r g ξ) c z).2, map_smul,
        ContinuousLinearMap.smul_apply])
    (fun g ξ1 ξ2 => injL _ _ fun z hz => by
      simp only [eR z hz, (linL _ _ 0 z).1, map_add])
    (fun c g ξ => injL _ _ fun z hz => by
      simp only [eR z hz, (linL ξ ξ c z).2, (linL (r g ξ) (r g ξ) c z).2, map_smul])
  let stLin : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace :=
    { toFun := pointwiseStar D hD
      map_add' := fun g h => fibreAlgebraSection_ext
        (by rw [scalarPart_add, scalarPart_pointwiseStar, scalarPart_pointwiseStar, scalarPart_pointwiseStar, scalarPart_add])
        (by rw [limitValue_add, limitValue_pointwiseStar, limitValue_pointwiseStar, limitValue_pointwiseStar, limitValue_add, map_add])
        (fun z => by rw [fibreAlgebraSection_apply_add, pointwiseStar_apply, pointwiseStar_apply, pointwiseStar_apply, fibreAlgebraSection_apply_add, map_add])
      map_smul' := fun c g => by
        simp only [RingHom.id_apply]
        exact fibreAlgebraSection_ext
          (by rw [scalarPart_smul, scalarPart_pointwiseStar, scalarPart_pointwiseStar, scalarPart_smul])
          (by rw [limitValue_smul, limitValue_pointwiseStar, limitValue_pointwiseStar, limitValue_smul, map_smul])
          (fun z => by rw [fibreAlgebraSection_apply_smul, pointwiseStar_apply, pointwiseStar_apply, fibreAlgebraSection_apply_smul, map_smul]) }
  let jLin : D.GaugeAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace :=
    { toFun := gaugeSectionInclusion D hD
      map_add' := fun ξ ζ => fibreAlgebraSection_ext
        (by rw [scalarPart_add, scalarPart_gaugeSectionInclusion, scalarPart_gaugeSectionInclusion, scalarPart_gaugeSectionInclusion, add_zero])
        (by rw [limitValue_add, limitValue_gaugeSectionInclusion, limitValue_gaugeSectionInclusion, limitValue_gaugeSectionInclusion, gaugeAlgebraSection_limit_add, map_add])
        (fun z => by rw [fibreAlgebraSection_apply_add, gaugeSectionInclusion_apply, gaugeSectionInclusion_apply, gaugeSectionInclusion_apply, gaugeAlgebraSection_apply_add, map_add])
      map_smul' := fun c ξ => by
        simp only [RingHom.id_apply]
        exact fibreAlgebraSection_ext
          (by rw [scalarPart_smul, scalarPart_gaugeSectionInclusion, scalarPart_gaugeSectionInclusion, mul_zero])
          (by rw [limitValue_smul, limitValue_gaugeSectionInclusion, limitValue_gaugeSectionInclusion, gaugeAlgebraSection_limit_smul, map_smul])
          (fun z => by rw [fibreAlgebraSection_apply_smul, gaugeSectionInclusion_apply, gaugeSectionInclusion_apply, gaugeAlgebraSection_apply_smul, map_smul]) }
  let jlLin : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.GaugeAlgebraSectionSpace :=
    { toFun := gaugeSectionProjection D hD
      map_add' := fun g h => gaugeAlgebraSection_ext
        (by rw [gaugeAlgebraSection_limit_add, gaugeSectionProjection_limit, gaugeSectionProjection_limit, gaugeSectionProjection_limit, limitValue_add, map_add])
        (fun z => by rw [gaugeAlgebraSection_apply_add, gaugeSectionProjection_apply, gaugeSectionProjection_apply, gaugeSectionProjection_apply, fibreAlgebraSection_apply_add, map_add])
      map_smul' := fun c g => by
        simp only [RingHom.id_apply]
        exact gaugeAlgebraSection_ext
          (by rw [gaugeAlgebraSection_limit_smul, gaugeSectionProjection_limit, gaugeSectionProjection_limit, limitValue_smul, map_smul])
          (fun z => by rw [gaugeAlgebraSection_apply_smul, gaugeSectionProjection_apply, gaugeSectionProjection_apply, fibreAlgebraSection_apply_smul, map_smul]) }
  refine ⟨mulLin, stLin, jLin, jlLin, ρLin, fun g h => ?_, fun g => ?_, fun ξ => ?_, fun g => ?_, fun g ξ => ?_⟩
  · simp only [mulLin, LinearMap.mk₂_apply]; exact hm g h
  · simp only [stLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨scalarPart_pointwiseStar g, (limitValue_pointwiseStar g).trans (starCLM_apply _), fun z _ => (pointwiseStar_apply g z).trans (starCLM_apply _)⟩
  · simp only [jLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨scalarPart_gaugeSectionInclusion ξ, (limitValue_gaugeSectionInclusion ξ).trans (infinitesimalToFibreAlgebraCLM_apply _), fun z _ => (gaugeSectionInclusion_apply ξ z).trans (infinitesimalToFibreAlgebraCLM_apply _)⟩
  · simp only [jlLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨?_, fun z _ => ?_⟩
    · rw [gaugeSectionProjection_limit, ContinuousLinearMap.comp_apply, gaugePartCLM_apply]
    · rw [gaugeSectionProjection_apply, ContinuousLinearMap.comp_apply, gaugePartCLM_apply]
  · simp only [ρLin, LinearMap.mk₂_apply]; exact hr g ξ

instance instFactExistsFibreAlgebraOperations
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] [Fact ExistsSectionOfRapidRemainder] [Fact FieldComponentProperties] : Fact ExistsFibreAlgebraOperations :=
  ⟨existsFibreAlgebraOperations⟩

end MonopoleEquations
