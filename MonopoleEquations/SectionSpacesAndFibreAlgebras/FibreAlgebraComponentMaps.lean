import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraLinearMapColumns
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraLinearMaps
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)

def algebraComponent : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s :=
  ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s : GaugeAmbientAlgebraL2 r s →L[ℝ] GaugeAmbientAlgebra r s) ∘L orthogonalSumFst _ _ ∘L orthogonalSumFst _ _ : FibreAlgebraSum r s V →L[ℝ] GaugeAmbientAlgebra r s)
def adjointEndComponent : FibreAlgebra r s V →L[ℝ] EndColumnSpace (InfinitesimalGaugeAlgebra r s) := (orthogonalSumSnd _ _ ∘L orthogonalSumFst _ _ : FibreAlgebraSum r s V →L[ℝ] EndColumnSpace (InfinitesimalGaugeAlgebra r s))
def positiveSpinorEndComponent : FibreAlgebra r s V →L[ℝ] EndColumnSpace V := (orthogonalSumFst _ _ ∘L orthogonalSumSnd _ _ : FibreAlgebraSum r s V →L[ℝ] EndColumnSpace V)
def negativeSpinorEndComponent : FibreAlgebra r s V →L[ℝ] EndColumnSpace V := (orthogonalSumSnd _ _ ∘L orthogonalSumSnd _ _ : FibreAlgebraSum r s V →L[ℝ] EndColumnSpace V)
def adjointEnd : FibreAlgebra r s V →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := EndColumnSpace.toContinuousLinearMap _ ∘L adjointEndComponent
def positiveSpinorEnd : FibreAlgebra r s V →L[ℝ] V →L[ℝ] V := EndColumnSpace.toContinuousLinearMap _ ∘L positiveSpinorEndComponent
def negativeSpinorEnd : FibreAlgebra r s V →L[ℝ] V →L[ℝ] V := EndColumnSpace.toContinuousLinearMap _ ∘L negativeSpinorEndComponent

theorem algebraComponent_apply (w : FibreAlgebra r s V) : algebraComponent w = w.gaugePart := rfl
theorem adjointEnd_apply (w : FibreAlgebra r s V) : adjointEnd w = w.adjointPart := rfl
theorem positiveSpinorEnd_apply (w : FibreAlgebra r s V) : positiveSpinorEnd w = w.positivePart := rfl
theorem negativeSpinorEnd_apply (w : FibreAlgebra r s V) : negativeSpinorEnd w = w.negativePart := rfl

def ofComponents : GaugeAmbientAlgebra r s × EndColumnSpace (InfinitesimalGaugeAlgebra r s) × EndColumnSpace V × EndColumnSpace V →L[ℝ] FibreAlgebra r s V :=
  (orthogonalSumProd (orthogonalSumProd ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm.toContinuousLinearMap ∘L ContinuousLinearMap.fst ℝ _ _)
      (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))
    (orthogonalSumProd (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)
      (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)) :
    GaugeAmbientAlgebra r s × EndColumnSpace (InfinitesimalGaugeAlgebra r s) × EndColumnSpace V × EndColumnSpace V →L[ℝ] FibreAlgebraSum r s V)

def ofComponentsCLM : GaugeAmbientAlgebra r s × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) × (V →L[ℝ] V) × (V →L[ℝ] V) →L[ℝ] FibreAlgebra r s V :=
  ofComponents ∘L ((ContinuousLinearMap.fst ℝ _ _).prod ((EndColumnSpace.columns _ ∘L ContinuousLinearMap.fst ℝ _ _ ∘L
    ContinuousLinearMap.snd ℝ _ _).prod ((EndColumnSpace.columns _ ∘L ContinuousLinearMap.fst ℝ _ _ ∘L
    ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _).prod (EndColumnSpace.columns _ ∘L
    ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))))

theorem ofComponentsCLM_apply (z : GaugeAmbientAlgebra r s × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) × (V →L[ℝ] V) × (V →L[ℝ] V)) :
    ofComponentsCLM z = FibreAlgebra.mk z.1 z.2.1 z.2.2.1 z.2.2.2 := rfl

theorem mk_eq_ofComponentsCLM (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V) = ofComponentsCLM (g, a, p, m) := rfl

theorem gaugePart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g := by
  show GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm g) = g
  simp
theorem adjointPart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a := toContinuousLinearMap_columns a
theorem positivePart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p := toContinuousLinearMap_columns p
theorem negativePart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m := toContinuousLinearMap_columns m

theorem mk_eta (w : FibreAlgebra r s V) : FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w := by
  show WithLp.toLp 2 (WithLp.toLp 2 ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s (w : FibreAlgebraSum r s V).fst.fst),
    EndColumnSpace.columns _ (EndColumnSpace.toContinuousLinearMap _ (w : FibreAlgebraSum r s V).fst.snd)), WithLp.toLp 2 (EndColumnSpace.columns _ (EndColumnSpace.toContinuousLinearMap _ (w : FibreAlgebraSum r s V).snd.fst),
    EndColumnSpace.columns _ (EndColumnSpace.toContinuousLinearMap _ (w : FibreAlgebraSum r s V).snd.snd))) = (w : FibreAlgebraSum r s V)
  simp only [ContinuousLinearEquiv.symm_apply_apply, columns_toContinuousLinearMap]
  rfl

def starComponents (w : FibreAlgebra r s V) : GaugeAmbientAlgebra r s × EndColumnSpace (InfinitesimalGaugeAlgebra r s) × EndColumnSpace V × EndColumnSpace V :=
  (star (algebraComponent w), EndColumnSpace.adjoint (adjointEndComponent w), EndColumnSpace.adjoint (positiveSpinorEndComponent w), EndColumnSpace.adjoint (negativeSpinorEndComponent w))

theorem star_eq_ofComponents_starComponents (w : FibreAlgebra r s V) : w.star = ofComponents (starComponents w) := rfl

theorem starComponents_add (w w' : FibreAlgebra r s V) : starComponents (w + w') = starComponents w + starComponents w' := by
  simp only [starComponents, map_add, star_add, adjoint_add, Prod.mk_add_mk]

theorem gaugeAmbientAlgebra_star_smul (c : ℝ) (x : GaugeAmbientAlgebra r s) : star (c • x) = c • star x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · ext <;> simp
  · apply Complex.ext <;> simp

theorem starComponents_smul (c : ℝ) (w : FibreAlgebra r s V) : starComponents (c • w) = c • starComponents w := by
  simp only [starComponents, map_smul, gaugeAmbientAlgebra_star_smul, adjoint_smul, Prod.smul_mk]

def componentwiseStarCLM : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V :=
  continuousLinearMapOfLinear (fun w => w.star) (fun w w' => by simp only [star_eq_ofComponents_starComponents, starComponents_add, map_add])
    (fun c w => by simp only [star_eq_ofComponents_starComponents, starComponents_smul, map_smul])

theorem starCLM_apply (w : FibreAlgebra r s V) : componentwiseStarCLM w = w.star := rfl

theorem gaugePart_star (w : FibreAlgebra r s V) : w.star.gaugePart = star w.gaugePart := by
  show GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm (star w.gaugePart)) = _
  simp
theorem inner_adjointPart_star_apply (w : FibreAlgebra r s V) (ξ ζ : InfinitesimalGaugeAlgebra r s) : ⟪w.star.adjointPart ξ, ζ⟫ = ⟪ξ, w.adjointPart ζ⟫ := inner_toContinuousLinearMap_adjoint_apply _ _ _
theorem inner_star_positivePart (w : FibreAlgebra r s V) (v v' : V) : ⟪w.star.positivePart v, v'⟫ = ⟪v, w.positivePart v'⟫ := inner_toContinuousLinearMap_adjoint_apply _ _ _
theorem inner_star_negativePart (w : FibreAlgebra r s V) (v v' : V) : ⟪w.star.negativePart v, v'⟫ = ⟪v, w.negativePart v'⟫ := inner_toContinuousLinearMap_adjoint_apply _ _ _

end FibreAlgebraLinearMaps
end MonopoleEquations
