import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChargeConjugationGaugeEquivalence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChargeConjugationSymmetry

section
variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jetNormSq_eq_zero_of_eventuallyEq_zero {f : RealFourSpace → A} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] 0) (k : ℕ) : jetNormSq k f x = 0 := by
  simp only [jetNormSq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
  have : (0 : RealFourSpace → A) = fun _ => 0 := rfl
  rw [this, iteratedFDeriv_zero_fun]
  simp

theorem jetNormSq_linearIsometryEquiv_comp (g : A ≃ₗᵢ[ℝ] F) (f : RealFourSpace → A) (x : RealFourSpace) (k : ℕ) : jetNormSq k (g ∘ f) x = jetNormSq k f x := by
  simp only [jetNormSq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

theorem jetNormSq_comp_le_of_norm_le_one (L : A →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : RealFourSpace → A} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    jetNormSq k (L ∘ f) x ≤ jetNormSq k f x := by
  simp only [jetNormSq]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := L.norm_iteratedFDeriv_comp_left (n := j) hf (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ :=
    h1.trans (by nlinarith [norm_nonneg (iteratedFDeriv ℝ j f x), norm_nonneg L])
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem norm_fstProjection_le_one : ‖orthogonalSumFst W W'‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact WithLp.norm_fst_le (x := x)
theorem norm_sndProjection_le_one : ‖orthogonalSumSnd W W'‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact WithLp.norm_snd_le (x := x)
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {M : CompatibleMetric B} {b : Fin s} {cc : V →L[ℝ] V}

theorem mem_of_eqOn_of_isAdmissibleDomain {O : Set (Configuration 𝒜 r s V)} (hO : M.IsAdmissibleDomain O) {c c' : Configuration 𝒜 r s V} (hc : c ∈ O)
    (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) (h' : M.IsSmoothConfiguration c') : c' ∈ O := by
  have hcfg : M.IsSmoothConfiguration c := isSmoothConfiguration_congr h' (fun a x hx => (hA a hx).symm) (fun a x hx => (hΦ a hx).symm)
  obtain ⟨K, ε, hε, H⟩ := hO.exists_nhds_subset (0, c) ⟨mem_univ _, hc⟩ hcfg
  have hev : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f g : 𝒜.LocalFamily Z), 𝒜.EqOnTargets f g →
      ∀ a, ∀ x ∈ K.compactPiece a, jetNormSq 1 (f a - g a) x = 0 := fun f g h a x hx => by
    refine jetNormSq_eq_zero_of_eventuallyEq_zero ?_ 1
    filter_upwards [(isOpen_chartTarget 𝒜 a).mem_nhds (K.subset_chartTarget a hx)] with y hy
    simp [h a hy]
  have := H (0, c') h' (by simpa using hε) fun a x hx => ⟨by rw [hev _ _ hA a x hx]; exact hε,
    by rw [hev _ _ hΦ a x hx]; exact hε⟩
  exact this.2

theorem isAdmissibleDomain_preimage_chargeConj (hC : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc)
    (htr : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    {O₁ : Set (Configuration 𝒜 r s V)} (h : M.IsAdmissibleDomain O₁) : M.IsAdmissibleDomain {z | z.chargeConj b cc ∈ O₁} where
  mem_of_isGaugeEquivalent t z z' hz hcfg hge :=
    ⟨mem_univ _, (h.mem_of_isGaugeEquivalent t _ _ ⟨mem_univ _, hz.2⟩ (isSmoothConfiguration_chargeConj hC hc htr hcfg) (isGaugeEquivalent_chargeConj hC hc htr hge)).2⟩
  exists_nhds_subset z hz hcfg := by
    obtain ⟨K, ε, hε, H⟩ := h.exists_nhds_subset (z.1, z.2.chargeConj b cc) ⟨mem_univ _, hz.2⟩ (isSmoothConfiguration_chargeConj hC hc htr hcfg)
    refine ⟨K, ε, hε, fun z' hcfg' ht hj => ⟨mem_univ _, (H (z'.1, z'.2.chargeConj b cc)
      (isSmoothConfiguration_chargeConj hC hc htr hcfg') ht fun a x hx => ?_).2⟩⟩
    have eA : (z'.2.chargeConj b cc).potential a - (z.2.chargeConj b cc).potential a = cotangentTensorConjIsometry b ∘ (z'.2.potential a - z.2.potential a) := by
      funext y; simp only [Pi.sub_apply, Function.comp_apply, cotangentTensorConjIsometry_apply, Configuration.chargeConj, map_sub]
    have eΦ : (z'.2.chargeConj b cc).matterField a - (z.2.chargeConj b cc).matterField a = conjIsometry hc ∘ (z'.2.matterField a - z.2.matterField a) := by
      funext y; simp only [Pi.sub_apply, Function.comp_apply, conjIsometry_apply, Configuration.chargeConj, map_sub]
    show jetNormSq 1 ((z'.2.chargeConj b cc).potential a - (z.2.chargeConj b cc).potential a) x < ε ∧
      jetNormSq 1 ((z'.2.chargeConj b cc).matterField a - (z.2.chargeConj b cc).matterField a) x < ε
    rw [eA, eΦ, jetNormSq_linearIsometryEquiv_comp, jetNormSq_linearIsometryEquiv_comp]
    exact hj a x hx

def pathPreimage (𝒟 : DeformationPath B) (O : Set (Configuration 𝒜 r s V)) : Set (ℝ × B.configCocycle.smoothSections) :=
  {p | ∃ c' ∈ O, 𝒜.EqOnTargets c'.potential (𝒟.configuration p.1 p.2.1).potential ∧ 𝒜.EqOnTargets c'.matterField (𝒟.configuration p.1 p.2.1).matterField}

theorem pathPreimage_mono (𝒟 : DeformationPath B) {O O' : Set (Configuration 𝒜 r s V)} (h : O ⊆ O') : pathPreimage 𝒟 O ⊆ pathPreimage 𝒟 O' :=
  fun _ ⟨c', hc', hA, hΦ⟩ => ⟨c', h hc', hA, hΦ⟩

theorem configuration_mem_of_mem_pathPreimage (𝒟 : DeformationPath B) {O : Set (Configuration 𝒜 r s V)} (hO : M.IsAdmissibleDomain O)
    (hcfg : ∀ t (u : B.configCocycle.smoothSections), M.IsSmoothConfiguration (𝒟.configuration t u.1)) {p : ℝ × B.configCocycle.smoothSections} (hp : p ∈ pathPreimage 𝒟 O) :
    𝒟.configuration p.1 p.2.1 ∈ O := by
  obtain ⟨c', hc', hA, hΦ⟩ := hp
  exact mem_of_eqOn_of_isAdmissibleDomain hO hc' (fun a x hx => (hA a hx).symm) (fun a x hx => (hΦ a hx).symm) (hcfg _ _)

theorem mem_pathPreimage_of_configuration_mem (𝒟 : DeformationPath B) {O : Set (Configuration 𝒜 r s V)} {p : ℝ × B.configCocycle.smoothSections}
    (h : 𝒟.configuration p.1 p.2.1 ∈ O) : p ∈ pathPreimage 𝒟 O :=
  ⟨_, h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem isAdmissibleDomain_pathPreimage (𝒟 : DeformationPath B) (hM : ∀ t, 𝒟.metric t = M) (hA : ∀ t, 𝒟.referencePotential t = 𝒟.referencePotential 0)
    (hcfg : ∀ t (u : B.configCocycle.smoothSections), M.IsSmoothConfiguration (𝒟.configuration t u.1)) {O : Set (Configuration 𝒜 r s V)} (hO : M.IsAdmissibleDomain O) :
    𝒟.IsAdmissibleDomain (pathPreimage 𝒟 O) := by
  constructor
  · intro t u u' hu hge
    rw [hM] at hge
    have h1 := configuration_mem_of_mem_pathPreimage 𝒟 hO hcfg hu
    exact mem_pathPreimage_of_configuration_mem 𝒟 (hO.mem_of_isGaugeEquivalent t _ _ ⟨mem_univ _, h1⟩ (hcfg t u) hge).2
  · intro z hz
    have h1 := configuration_mem_of_mem_pathPreimage 𝒟 hO hcfg hz
    obtain ⟨K, ε, hε, H⟩ := hO.exists_nhds_subset (z.1, 𝒟.configuration z.1 z.2.1) ⟨mem_univ _, h1⟩ (hcfg _ _)
    refine ⟨K, ε, hε, fun z' ht hj => mem_pathPreimage_of_configuration_mem 𝒟 ?_⟩
    have hε' : |z.1 - z.1| < ε := by rw [sub_self, abs_zero]; exact hε
    refine (H (z.1, 𝒟.configuration z'.1 z'.2.1) (hcfg _ _) hε' fun a x hx => ?_).2
    have hxU : x ∈ 𝒜.chartTarget a := K.subset_chartTarget a hx
    have hs : ContDiffAt ℝ ∞ (z'.2.1 a - z.2.1 a) x :=
      ((z'.2.2.1.1 a).sub (z.2.2.1.1 a)).contDiffAt ((isOpen_chartTarget 𝒜 a).mem_nhds hxU)
    have eA : (𝒟.configuration z'.1 z'.2.1).potential a - (𝒟.configuration z.1 z.2.1).potential a =
        orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ∘ (z'.2.1 a - z.2.1 a) := by
      funext y
      simp only [DeformationPath.configuration, Pi.sub_apply, Function.comp_apply, hA z'.1, hA z.1]
      rw [show orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V (z'.2.1 a y - z.2.1 a y) = (z'.2.1 a y).fst - (z.2.1 a y).fst from
        map_sub _ _ _]
      abel
    have eΦ : (𝒟.configuration z'.1 z'.2.1).matterField a - (𝒟.configuration z.1 z.2.1).matterField a = orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ∘ (z'.2.1 a - z.2.1 a) := by
      funext y
      exact (map_sub (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) _ _).symm
    have j1 := jetNormSq_comp_le_of_norm_le_one (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) norm_fstProjection_le_one hs 1
    have j2 := jetNormSq_comp_le_of_norm_le_one (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) norm_sndProjection_le_one hs 1
    have hj' := hj a x hx
    refine ⟨?_, ?_⟩
    · show jetNormSq 1 ((𝒟.configuration z'.1 z'.2.1).potential a - (𝒟.configuration z.1 z.2.1).potential a) x < ε
      rw [eA]; exact lt_of_le_of_lt j1 hj'
    · show jetNormSq 1 ((𝒟.configuration z'.1 z'.2.1).matterField a - (𝒟.configuration z.1 z.2.1).matterField a) x < ε
      rw [eΦ]; exact lt_of_le_of_lt j2 hj'
end ChargeConjugationSymmetry
end MonopoleEquations
