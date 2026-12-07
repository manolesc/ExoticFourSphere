import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [Fact ScaledDerivBoundedCalculus]

theorem isScaledDerivBounded_const (c : A) : IsScaledDerivBounded 0 (fun _ : ℂ => c) := ((Fact.out : ScaledDerivBoundedCalculus) A A A).1 c
theorem isScaledDerivBounded_congr {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : Set.EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g hf h
theorem isScaledDerivBounded_slowWeight_rpow_smul {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (q : ℝ) : IsScaledDerivBounded (q + p) (fun z => slowWeight z ^ q • f z) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 p f hf).2.2.2.1 q
theorem isScaledDerivBounded_clm_comp (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded p (fun z => L (f z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A).2.2.2.2.1 L p f hf
theorem isScaledDerivBounded_bilinear (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) :
    IsScaledDerivBounded (p + q) (fun z => L (f z) (g z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
theorem isRapidlyDecaying_of_eq_zero_of_lt_slowWeight {f : ℂ → A} (R : ℝ) (hs : ContDiffOn ℝ ∞ f originComplement) (h : ∀ z ∈ originComplement, R < slowWeight z → f z = 0) :
    IsRapidlyDecaying f := ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.1 f R hs h
theorem isScaledDerivBoundedFamily_const {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) : IsScaledDerivBoundedFamily p (fun _ => f) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.1 p f hf
theorem isScaledDerivBounded_of_isScaledDerivBoundedFamily {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).1 t
theorem isScaledDerivBoundedFamily_mono {p q : ℝ} {β : ℝ → ℂ → A} (hpq : p ≤ q) (h : IsScaledDerivBoundedFamily p β) : IsScaledDerivBoundedFamily q β :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.1 q hpq
theorem isScaledDerivBoundedFamily_clm_comp (L : A →L[ℝ] A') {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) : IsScaledDerivBoundedFamily p (fun t z => L (β t z)) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A' A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.2.2.1 L
theorem isScaledDerivBoundedFamily_add {p : ℝ} {β β' : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (h' : IsScaledDerivBoundedFamily p β') :
    IsScaledDerivBoundedFamily p (fun t z => β t z + β' t z) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.2.2.2.1 β' h'
theorem isScaledDerivBoundedFamily_congr {p : ℝ} {β β' : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (e : ∀ t, Set.EqOn (β t) (β' t) originComplement) : IsScaledDerivBoundedFamily p β' :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.2.2.2.2.1 β' e
theorem isScaledDerivBoundedFamily_bilinear (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {β : ℝ → ℂ → A} {β' : ℝ → ℂ → A'} (h : IsScaledDerivBoundedFamily p β)
    (h' : IsScaledDerivBoundedFamily q β') : IsScaledDerivBoundedFamily (p + q) (fun t z => L (β t z) (β' t z)) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.2.2.2.2.2 L q β' h'
theorem isScaledDerivBoundedFamily_zero_of_contDiff {a : ℝ → A} (h : ContDiff ℝ ∞ a) : IsScaledDerivBoundedFamily 0 (fun t _ => a t) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.2.1 a h
theorem isScaledDerivBoundedFamily_of_eq_zero_of_lt_slowWeight {β : ℝ → ℂ → A} (R p : ℝ) (hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => β q.1 q.2) (Set.univ ×ˢ originComplement))
    (h : ∀ t, ∀ z ∈ originComplement, R < slowWeight z → β t z = 0) : IsScaledDerivBoundedFamily p β :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.2.2 β R p hs h
theorem isScaledDerivBounded_of_eqOn_open_cover {f : ℂ → A} {p : ℝ} {O O' : Set ℂ} {g g' : ℂ → A} (hs : ContDiffOn ℝ ∞ f originComplement) (hO : IsOpen O)
    (hO' : IsOpen O') (hc : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') (e : Set.EqOn f g O) (e' : Set.EqOn f g' O')
    (hg : IsScaledDerivBounded p g) (hg' : IsScaledDerivBounded p g') : IsScaledDerivBounded p f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.1 f p O O' g g' hs hO hO' hc e e' hg hg'
end
end ModelOperatorWeights
end MonopoleEquations
