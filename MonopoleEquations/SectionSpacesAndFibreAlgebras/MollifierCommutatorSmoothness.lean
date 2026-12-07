import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConvolutionCoordDeriv
open scoped Topology ContDiff
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderMollifierCommutator

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma coordDeriv_sub {f g : RealFourSpace → A} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (m : Fin 4) :
    coordDeriv m (f - g) = coordDeriv m f - coordDeriv m g := by
  funext y
  show fderiv ℝ (f - g) y (coordVector m) = _
  rw [fderiv_sub (hf y) (hg y)]; rfl

lemma hasCompactSupport_of_tsupport_subset {K : Set RealFourSpace} (hK : IsCompact K) {f : RealFourSpace → A} (hs : tsupport f ⊆ K) :
    HasCompactSupport f :=
  hK.of_isClosed_subset (isClosed_tsupport f) hs

lemma integralJetNormSq_coordDeriv_le {K : Set RealFourSpace} (hK : IsCompact K) {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (m : Fin 4)
    (k : ℕ) : integralJetNormSq K k (coordDeriv m f) ≤ integralJetNormSq K (k + 1) f :=
  integral_mono_of_nonneg (ae_of_all _ fun x => jetNormSq_nonneg _ _ _)
    ((continuous_jetNormSq hf _).continuousOn.integrableOn_compact hK) (ae_of_all _ fun x => jetNormSq_coordDeriv_le hf m k x)
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def mollifierCommutator (ρ : RealFourSpace → ℝ) (n : ℕ) (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W')
    (f : RealFourSpace → W) : RealFourSpace → W' :=
  firstOrderOp a b (convolve (rescaledMollifier ρ n) f) - convolve (rescaledMollifier ρ n) (firstOrderOp a b f)

variable (W W') in
def CommutatorBoundAtLevel (ρ : RealFourSpace → ℝ) (K : Set RealFourSpace) (k : ℕ) : Prop :=
  ∀ (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W'), ContDiff ℝ ∞ a →
    HasCompactSupport a → ContDiff ℝ ∞ b → HasCompactSupport b → ∃ C, 0 ≤ C ∧
    ∀ n (f : RealFourSpace → W), ContDiff ℝ ∞ f → tsupport f ⊆ K → integralJetNormSq Set.univ k (mollifierCommutator ρ n a b f) ≤ C * integralJetNormSq K k f

variable [Fact MollifierConvolutionEstimates] {ρ : RealFourSpace → ℝ} {K : Set RealFourSpace}

lemma contDiff_and_hasCompactSupport_convolve {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (n : ℕ) {g : RealFourSpace → X}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ K) :
    ContDiff ℝ ∞ (convolve (rescaledMollifier ρ n) g) ∧ HasCompactSupport (convolve (rescaledMollifier ρ n) g) := by
  obtain ⟨h1, h2⟩ := ((Fact.out : MollifierConvolutionEstimates) X ρ K hρ hK).1 n g hg hs
  exact ⟨h1, (hK.cthickening).of_isClosed_subset (isClosed_tsupport _) h2⟩

lemma contDiff_and_hasCompactSupport_mollifierCommutator (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (n : ℕ) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {f : RealFourSpace → W}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) :
    ContDiff ℝ ∞ (mollifierCommutator ρ n a b f) ∧ HasCompactSupport (mollifierCommutator ρ n a b f) := by
  have hJ := contDiff_and_hasCompactSupport_convolve hρ hK n hf hs
  have hJ' := contDiff_and_hasCompactSupport_convolve hρ hK n (contDiff_firstOrderOp ha hb hf) ((tsupport_firstOrderOp_subset a b f).trans hs)
  exact ⟨(contDiff_firstOrderOp ha hb hJ.1).sub hJ'.1,
    (hJ.2.mono' ((subset_tsupport _).trans (tsupport_firstOrderOp_subset a b _))).sub hJ'.2⟩

lemma coordDeriv_mollifierCommutator (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (n : ℕ) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {f : RealFourSpace → W}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) (m : Fin 4) :
    coordDeriv m (mollifierCommutator ρ n a b f) = mollifierCommutator ρ n a b (coordDeriv m f) + mollifierCommutator ρ n (coordDeriv m a) (coordDeriv m b) f := by
  have hJ := contDiff_and_hasCompactSupport_convolve hρ hK n hf hs
  have hop := contDiff_firstOrderOp ha hb hf
  have hopK : tsupport (firstOrderOp a b f) ⊆ K := (tsupport_firstOrderOp_subset a b f).trans hs
  have hJ' := contDiff_and_hasCompactSupport_convolve hρ hK n hop hopK
  have hc := (contDiff_rescaledMollifier hρ n).continuous
  have hdf := contDiff_coordDeriv hf m
  have hdfK : tsupport (coordDeriv m f) ⊆ K := (tsupport_coordDeriv_subset f m).trans hs
  have h1 := contDiff_firstOrderOp ha hb hdf
  have h2 := contDiff_firstOrderOp (contDiff_coordDeriv ha m) (contDiff_coordDeriv hb m) hf
  have h1s : HasCompactSupport (firstOrderOp a b (coordDeriv m f)) := hasCompactSupport_of_tsupport_subset hK ((tsupport_firstOrderOp_subset a b _).trans hdfK)
  have h2s : HasCompactSupport (firstOrderOp (coordDeriv m a) (coordDeriv m b) f) := hasCompactSupport_of_tsupport_subset hK ((tsupport_firstOrderOp_subset _ _ f).trans hs)
  unfold mollifierCommutator
  rw [coordDeriv_sub (differentiable_of_contDiff_infty (contDiff_firstOrderOp ha hb hJ.1)) (differentiable_of_contDiff_infty hJ'.1), coordDeriv_firstOrderOp ha hb hJ.1,
    coordDeriv_convolve hc hf (hasCompactSupport_of_tsupport_subset hK hs), coordDeriv_convolve hc hop (hasCompactSupport_of_tsupport_subset hK hopK), coordDeriv_firstOrderOp ha hb hf,
    convolve_add hc h1.continuous h1s h2.continuous h2s]
  abel

end
end FirstOrderMollifierCommutator
end MonopoleEquations
