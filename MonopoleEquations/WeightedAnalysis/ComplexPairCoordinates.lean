import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
open scoped Topology ContDiff
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace ComplexPairCoordinates

theorem measurePreserving_of_volume_preimage_pi {Y : Type} [MeasureSpace Y] (f : Y → (Fin 4 → ℝ)) (hf : Measurable f)
    (h : ∀ s : Fin 4 → Set ℝ, (∀ i, MeasurableSet (s i)) →
      volume (f ⁻¹' Set.univ.pi s) = volume (s 0) * volume (s 1) * (volume (s 2) * volume (s 3))) :
    MeasurePreserving f volume volume := by
  refine ⟨hf, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), h s hs, Fin.prod_univ_four]
  ring

theorem volume_setOf_re_mem_im_mem (a b : Set ℝ) (ha : MeasurableSet a) (hb : MeasurableSet b) :
    volume {z : ℂ | z.re ∈ a ∧ z.im ∈ b} = volume a * volume b := by
  have e : {z : ℂ | z.re ∈ a ∧ z.im ∈ b} = Complex.measurableEquivRealProd ⁻¹' (a ×ˢ b) := by
    ext z; simp
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage (ha.prod hb).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]

def complexPairCoords (z : ℂ × ℂ) : Fin 4 → ℝ := ![z.1.re, z.1.im, z.2.re, z.2.im]

theorem measurePreserving_complexPairCoords : MeasurePreserving complexPairCoords volume volume := by
  refine measurePreserving_of_volume_preimage_pi complexPairCoords (by unfold complexPairCoords; fun_prop) fun s hs => ?_
  have e : complexPairCoords ⁻¹' Set.univ.pi s = {z : ℂ | z.re ∈ s 0 ∧ z.im ∈ s 1} ×ˢ {z : ℂ | z.re ∈ s 2 ∧ z.im ∈ s 3} := by
    ext z; simp [complexPairCoords, Fin.forall_fin_succ, and_assoc]
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, volume_setOf_re_mem_im_mem _ _ (hs 0) (hs 1), volume_setOf_re_mem_im_mem _ _ (hs 2) (hs 3)]

theorem measurePreserving_of_leftInverse {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {f : A → B} {g : B → A} (hf : MeasurePreserving f μ ν) (hg : Measurable g) (hgf : ∀ x, g (f x) = x) :
    MeasurePreserving g ν μ := by
  refine ⟨hg, ?_⟩
  rw [← hf.map_eq, Measure.map_map hg hf.measurable]
  have : g ∘ f = id := funext hgf
  rw [this, Measure.map_id]

def complexPairToRealFourSpace (z : ℂ × ℂ) : RealFourSpace := WithLp.toLp 2 ![z.1.re, z.1.im, z.2.re, z.2.im]

def toComplexPair (x : RealFourSpace) : ℂ × ℂ := (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)

theorem measurePreserving_complexPairToRealFourSpace : MeasurePreserving complexPairToRealFourSpace volume volume :=
  (PiLp.volume_preserving_toLp (Fin 4)).comp measurePreserving_complexPairCoords

theorem measurable_complex_mk {A : Type} [MeasurableSpace A] {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => (⟨f a, g a⟩ : ℂ) := by
  have : (fun a => (⟨f a, g a⟩ : ℂ)) = Complex.measurableEquivRealProd.symm ∘ fun a => (f a, g a) := by
    funext a; apply Complex.ext <;> simp
  rw [this]
  exact Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk hg)

theorem measurable_toComplexPair : Measurable toComplexPair := by
  unfold toComplexPair
  exact (measurable_complex_mk (by fun_prop) (by fun_prop)).prodMk (measurable_complex_mk (by fun_prop) (by fun_prop))

theorem complexPairToRealFourSpace_toComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (toComplexPair x) = x := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace, toComplexPair]

theorem toComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : toComplexPair (complexPairToRealFourSpace z) = z := by
  ext <;> simp [toComplexPair, complexPairToRealFourSpace]

theorem measurePreserving_toComplexPair : MeasurePreserving toComplexPair volume volume :=
  measurePreserving_of_leftInverse measurePreserving_complexPairToRealFourSpace measurable_toComplexPair toComplexPair_complexPairToRealFourSpace

theorem continuous_complex_mk {A : Type} [TopologicalSpace A] {f g : A → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => (⟨f a, g a⟩ : ℂ) := by
  have : (fun a => (⟨f a, g a⟩ : ℂ)) = Complex.equivRealProdCLM.symm ∘ fun a => (f a, g a) := by
    funext a; apply Complex.ext <;> simp
  rw [this]
  exact Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

theorem continuous_toComplexPair : Continuous toComplexPair := by
  unfold toComplexPair
  exact (continuous_complex_mk (by fun_prop) (by fun_prop)).prodMk (continuous_complex_mk (by fun_prop) (by fun_prop))

theorem continuous_complexPairToRealFourSpace : Continuous complexPairToRealFourSpace := by
  unfold complexPairToRealFourSpace
  fun_prop

theorem measurableEmbedding_toComplexPair : MeasurableEmbedding toComplexPair :=
  (MeasurableEquiv.mk ⟨toComplexPair, complexPairToRealFourSpace, complexPairToRealFourSpace_toComplexPair, toComplexPair_complexPairToRealFourSpace⟩ measurable_toComplexPair measurePreserving_complexPairToRealFourSpace.measurable).measurableEmbedding

end ComplexPairCoordinates
end MonopoleEquations

namespace MonopoleEquations
namespace ComplexPairCoordinates

def fstComplexProjLinear : RealFourSpace →ₗ[ℝ] ℂ where
  toFun x := (toComplexPair x).1
  map_add' x y := by apply Complex.ext <;> simp [toComplexPair]
  map_smul' c x := by apply Complex.ext <;> simp [toComplexPair]
def fstComplexProj : RealFourSpace →L[ℝ] ℂ := LinearMap.toContinuousLinearMap fstComplexProjLinear
theorem fstComplexProj_apply (x : RealFourSpace) : fstComplexProj x = (toComplexPair x).1 := rfl

def fstComplexEmbeddingLinear : ℂ →ₗ[ℝ] RealFourSpace where
  toFun z := complexPairToRealFourSpace (z, 0)
  map_add' x y := by ext i; fin_cases i <;> simp [complexPairToRealFourSpace]
  map_smul' c x := by ext i; fin_cases i <;> simp [complexPairToRealFourSpace]
def fstComplexEmbedding : ℂ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap fstComplexEmbeddingLinear
theorem fstComplexEmbedding_apply (z : ℂ) : fstComplexEmbedding z = complexPairToRealFourSpace (z, 0) := rfl

theorem fstComplexProj_fstComplexEmbedding (z : ℂ) : fstComplexProj (fstComplexEmbedding z) = z := by
  rw [fstComplexProj_apply, fstComplexEmbedding_apply, toComplexPair_complexPairToRealFourSpace]

def complexPairPreimage (A B : Set ℂ) : Set RealFourSpace := toComplexPair ⁻¹' (A ×ˢ B)

theorem complexPairPreimage_eq_image (A B : Set ℂ) : complexPairPreimage A B = complexPairToRealFourSpace '' (A ×ˢ B) := by
  ext x; constructor
  · intro hx; exact ⟨toComplexPair x, hx, complexPairToRealFourSpace_toComplexPair x⟩
  · rintro ⟨p, hp, rfl⟩; show toComplexPair (complexPairToRealFourSpace p) ∈ A ×ˢ B; rwa [toComplexPair_complexPairToRealFourSpace]

theorem isCompact_complexPairPreimage {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) : IsCompact (complexPairPreimage A B) := by
  rw [complexPairPreimage_eq_image]; exact (hA.prod hB).image continuous_complexPairToRealFourSpace

theorem isOpen_complexPairPreimage {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) : IsOpen (complexPairPreimage A B) :=
  continuous_toComplexPair.isOpen_preimage _ (hA.prod hB)

theorem isClosed_complexPairPreimage {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) : IsClosed (complexPairPreimage A B) :=
  (isCompact_complexPairPreimage hA hB).isClosed

theorem complexPairPreimage_mono {A B A' B' : Set ℂ} (hA : A ⊆ A') (hB : B ⊆ B') : complexPairPreimage A B ⊆ complexPairPreimage A' B' :=
  fun _ hx => ⟨hA hx.1, hB hx.2⟩

theorem complexPairPreimage_subset_interior {A B A0 B0 A' B' : Set ℂ} (hA : A ⊆ A0) (hB : B ⊆ B0) (hA0 : IsOpen A0)
    (hB0 : IsOpen B0) (hA' : A0 ⊆ A') (hB' : B0 ⊆ B') : complexPairPreimage A B ⊆ interior (complexPairPreimage A' B') :=
  (complexPairPreimage_mono hA hB).trans (interior_maximal (complexPairPreimage_mono hA' hB') (isOpen_complexPairPreimage hA0 hB0))

theorem fstComplexProj_mem_of_mem_complexPairPreimage {A B : Set ℂ} {x : RealFourSpace} (hx : x ∈ complexPairPreimage A B) : fstComplexProj x ∈ A := hx.1

theorem setIntegral_complexPairPreimage_comp_fstComplexProj (G : ℂ → ℝ) (A B : Set ℂ) :
    ∫ x in complexPairPreimage A B, G (fstComplexProj x) = volume.real B * ∫ z in A, G z := by
  have h := measurePreserving_toComplexPair.setIntegral_preimage_emb measurableEmbedding_toComplexPair (fun p => G p.1) (A ×ˢ B)
  rw [show (fun x => G (fstComplexProj x)) = fun x => G (toComplexPair x).1 from rfl]
  unfold complexPairPreimage
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst]
  simp

theorem volume_real_closedBall_pos {r : ℝ} (hr : 0 < r) : 0 < volume.real (Metric.closedBall (0 : ℂ) r) := by
  unfold Measure.real
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hr).ne' measure_closedBall_lt_top.ne

end ComplexPairCoordinates
end MonopoleEquations
