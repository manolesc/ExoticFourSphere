import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open scoped ContDiff Topology NNReal ENNReal
open MeasureTheory Metric Filter Set Function
noncomputable section
namespace MonopoleEquations
namespace BadSetNullMeasure

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def columnMatrix (J : Fin r → I) (V : I → StandardInnerSpace r) : StandardInnerSpaceEnd r :=
  ∑ k, (EuclideanSpace.proj k : StandardInnerSpace r →L[ℝ] ℝ).smulRight (V (J k))

lemma columnMatrix_apply (J : Fin r → I) (V : I → StandardInnerSpace r) (u : StandardInnerSpace r) : columnMatrix J V u = ∑ k, u k • V (J k) := by
  simp [columnMatrix]

def spreadCoordinates (J : Fin r → I) : StandardInnerSpace r →L[ℝ] (I → ℝ) :=
  ∑ k, (EuclideanSpace.proj k : StandardInnerSpace r →L[ℝ] ℝ).smulRight (Pi.single (J k) (1 : ℝ) : I → ℝ)

lemma spreadCoordinates_apply_of_injective {J : Fin r → I} (hJ : Injective J) (u : StandardInnerSpace r) (k : Fin r) :
    spreadCoordinates J u (J k) = u k := by
  simp [spreadCoordinates, Pi.single_apply, hJ.eq_iff]

lemma sum_spreadCoordinates_smul (J : Fin r → I) (V : I → StandardInnerSpace r) (u : StandardInnerSpace r) :
    ∑ i, spreadCoordinates J u i • V i = columnMatrix J V u := by
  rw [columnMatrix_apply]
  simp only [spreadCoordinates, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Pi.single_apply, ite_smul]

def offCoordinatesSubmodule (J : Fin r → I) : Submodule ℝ (I → ℝ) := LinearMap.ker (LinearMap.funLeft ℝ ℝ J)

lemma finrank_offCoordinatesSubmodule_add {J : Fin r → I} (hJ : Injective J) :
    Module.finrank ℝ (offCoordinatesSubmodule J) + r = Fintype.card I := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft ℝ ℝ J)
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective ℝ ℝ J hJ), finrank_top,
    Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h
  rw [offCoordinatesSubmodule]; omega

def solveCoordinates (J : Fin r → I) (p : (StandardInnerSpace r × (I → StandardInnerSpace r)) × (I → ℝ)) : I → ℝ :=
  p.2 - spreadCoordinates J (ContinuousLinearMap.inverse (columnMatrix J p.1.2) (p.1.1 + ∑ i, p.2 i • p.1.2 i))

lemma contDiffAt_solveCoordinates (J : Fin r → I) (p : (StandardInnerSpace r × (I → StandardInnerSpace r)) × (I → ℝ))
    (hp : (columnMatrix J p.1.2).IsInvertible) : ContDiffAt ℝ 1 (solveCoordinates J) p := by
  unfold solveCoordinates
  have hM : ContDiff ℝ 1 (fun p : (StandardInnerSpace r × (I → StandardInnerSpace r)) × (I → ℝ) => columnMatrix J p.1.2) := by
    unfold columnMatrix; fun_prop
  have hinv : ContDiffAt ℝ 1
      (fun p : (StandardInnerSpace r × (I → StandardInnerSpace r)) × (I → ℝ) => ContinuousLinearMap.inverse (columnMatrix J p.1.2)) p :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) p hp.contDiffAt_map_inverse hM.contDiffAt
  have hb : ContDiff ℝ 1 (fun p : (StandardInnerSpace r × (I → StandardInnerSpace r)) × (I → ℝ) => p.1.1 + ∑ i, p.2 i • p.1.2 i) := by
    fun_prop
  exact contDiffAt_snd.sub ((spreadCoordinates J).contDiff.contDiffAt.comp p (hinv.clm_apply hb.contDiffAt))

lemma exists_injective_columnMatrix_isInvertible (V : I → StandardInnerSpace r) (hV : Submodule.span ℝ (range V) = ⊤) :
    ∃ J : Fin r → I, Injective J ∧ (columnMatrix J V).IsInvertible := by
  obtain ⟨κ, f, hf, hsp, hli⟩ := exists_linearIndependent' ℝ V
  rw [hV] at hsp
  have : Finite κ := Finite.of_injective f hf
  have := Fintype.ofFinite κ
  let b := Module.Basis.mk hli hsp.ge
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace_fin]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have hli' : LinearIndependent ℝ (V ∘ (f ∘ e)) := hli.comp e e.injective
  have hinj : Injective (columnMatrix (f ∘ e) V : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h0 : ∑ k, u k • V ((f ∘ e) k) = 0 := by
      rw [← columnMatrix_apply]; exact hu
    ext k
    exact Fintype.linearIndependent_iff.1 hli' (fun k => u k) h0 k
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext; rfl⟩

variable {d : ℕ}

lemma dist_le_mul_pi_of_forall {K : ℝ≥0} {U : Set (StandardInnerSpace d)} {v : I → StandardInnerSpace d → StandardInnerSpace r} (hv : ∀ i, LipschitzOnWith K (v i) U) :
    LipschitzOnWith K (fun a i => v i a) U := by
  intro x hx y hy
  exact edist_pi_le_iff.2 fun i => hv i hx hy

def badSetParametrization (J : Fin r → I) (s : StandardInnerSpace d → StandardInnerSpace r) (v : I → StandardInnerSpace d → StandardInnerSpace r) (p : StandardInnerSpace d × offCoordinatesSubmodule J) : I → ℝ :=
  solveCoordinates J ((s p.1, fun i => v i p.1), (p.2 : I → ℝ))

def setColumnsInvertible (J : Fin r → I) (A : Set (StandardInnerSpace d)) (v : I → StandardInnerSpace d → StandardInnerSpace r) : Set (StandardInnerSpace d) :=
  {a ∈ A | (columnMatrix J fun i => v i a).IsInvertible}

lemma locally_boundedDilation_badSetParametrization (J : Fin r → I) {A : Set (StandardInnerSpace d)} {s : StandardInnerSpace d → StandardInnerSpace r} {v : I → StandardInnerSpace d → StandardInnerSpace r}
    (hloc : ∀ a ∈ A, ∃ K : ℝ≥0, ∃ U ∈ 𝓝[A] a, LipschitzOnWith K s U ∧ ∀ i, LipschitzOnWith K (v i) U) :
    ∀ x ∈ setColumnsInvertible J A v ×ˢ (univ : Set (offCoordinatesSubmodule J)), ∃ C : ℝ≥0, ∃ t ∈ 𝓝[setColumnsInvertible J A v ×ˢ univ] x,
      LipschitzOnWith C (badSetParametrization J s v) t := by
  rintro ⟨a₀, w₀⟩ ⟨ha₀, -⟩
  obtain ⟨K, U, hU, hs, hv⟩ := hloc a₀ ha₀.1
  let Ψ : StandardInnerSpace d × offCoordinatesSubmodule J → (StandardInnerSpace r × (I → StandardInnerSpace r)) × (I → ℝ) :=
    fun p => ((s p.1, fun i => v i p.1), (p.2 : I → ℝ))
  have hΨl : LipschitzOnWith (max (max K K) 1) Ψ (U ×ˢ univ) := by
    refine LipschitzOnWith.prodMk (LipschitzOnWith.prodMk ?_ ?_) ?_
    · have := hs.comp LipschitzWith.prod_fst.lipschitzOnWith
        (fun p (hp : p ∈ U ×ˢ (univ : Set (offCoordinatesSubmodule J))) => hp.1)
      rwa [mul_one] at this
    · have := (dist_le_mul_pi_of_forall hv).comp LipschitzWith.prod_fst.lipschitzOnWith
        (fun p (hp : p ∈ U ×ˢ (univ : Set (offCoordinatesSubmodule J))) => hp.1)
      rwa [mul_one] at this
    · exact (LipschitzWith.mk_one fun p q => by
        rw [Prod.dist_eq]; exact le_max_right _ _).lipschitzOnWith
  have hx : ((a₀, w₀) : StandardInnerSpace d × offCoordinatesSubmodule J) ∈ U ×ˢ (univ : Set (offCoordinatesSubmodule J)) :=
    ⟨mem_of_mem_nhdsWithin ha₀.1 hU, trivial⟩
  obtain ⟨C, t, ht, hG⟩ := (contDiffAt_solveCoordinates J (Ψ (a₀, w₀)) ha₀.2).exists_lipschitzOnWith
  refine ⟨C * max (max K K) 1, (U ×ˢ univ) ∩ Ψ ⁻¹' t, ?_, ?_⟩
  · have h1 : U ×ˢ (univ : Set (offCoordinatesSubmodule J)) ∈ 𝓝[setColumnsInvertible J A v ×ˢ univ] (a₀, w₀) := by
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod (nhdsWithin_mono _ (fun a ha => ha.1) hU) univ_mem
    have h2 : Ψ ⁻¹' t ∈ 𝓝[U ×ˢ univ] (a₀, w₀) :=
      (hΨl.continuousOn _ hx).preimage_mem_nhdsWithin ht
    exact inter_mem h1 (nhdsWithin_le_of_mem h1 h2)
  · exact hG.comp (hΨl.mono inter_subset_left) (fun p hp => hp.2)

lemma volume_image_badSetParametrization_eq_zero (J : Fin r → I) (hJ : Injective J) (hdr : d < r) {A : Set (StandardInnerSpace d)} {s : StandardInnerSpace d → StandardInnerSpace r}
    {v : I → StandardInnerSpace d → StandardInnerSpace r}
    (hloc : ∀ a ∈ A, ∃ K : ℝ≥0, ∃ U ∈ 𝓝[A] a, LipschitzOnWith K s U ∧ ∀ i, LipschitzOnWith K (v i) U) :
    volume (badSetParametrization J s v '' (setColumnsInvertible J A v ×ˢ univ)) = 0 := by
  have hrI : r ≤ Fintype.card I := by simpa using Fintype.card_le_of_injective J hJ
  have hW := finrank_offCoordinatesSubmodule_add hJ
  have hdim : dimH (badSetParametrization J s v '' (setColumnsInvertible J A v ×ˢ univ)) < ((Fintype.card I : ℝ≥0) : ℝ≥0∞) := by
    calc dimH (badSetParametrization J s v '' (setColumnsInvertible J A v ×ˢ univ)) ≤ dimH (setColumnsInvertible J A v ×ˢ (univ : Set (offCoordinatesSubmodule J))) :=
          dimH_image_le_of_locally_lipschitzOn (locally_boundedDilation_badSetParametrization J hloc)
      _ ≤ dimH (univ : Set (StandardInnerSpace d × offCoordinatesSubmodule J)) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ (StandardInnerSpace d × offCoordinatesSubmodule J) := Real.dimH_univ_eq_finrank _
      _ < _ := by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin]
        have : d + Module.finrank ℝ (offCoordinatesSubmodule J) < Fintype.card I := by omega
        exact_mod_cast this
  have := hausdorffMeasure_of_dimH_lt hdim
  rw [NNReal.coe_natCast, hausdorffMeasure_pi_real] at this
  exact this

lemma vanishingParameters_subset_iUnion_image {A : Set (StandardInnerSpace d)} {s : StandardInnerSpace d → StandardInnerSpace r} {v : I → StandardInnerSpace d → StandardInnerSpace r} :
    {w : EuclideanSpace ℝ I | ∃ a ∈ A, Submodule.span ℝ (range fun i => v i a) = ⊤ ∧
      s a + ∑ i, w i • v i a = 0} ⊆
    WithLp.ofLp ⁻¹' ⋃ J : {J : Fin r → I // Injective J}, badSetParametrization J.1 s v '' (setColumnsInvertible J.1 A v ×ˢ univ) := by
  rintro w ⟨a, ha, hsp, heq⟩
  obtain ⟨J, hJ, hM⟩ := exists_injective_columnMatrix_isInvertible (fun i => v i a) hsp
  let u : StandardInnerSpace r := WithLp.toLp 2 (fun k => w (J k))
  let x : I → ℝ := WithLp.ofLp w
  have hw' : x - spreadCoordinates J u ∈ offCoordinatesSubmodule J := by
    rw [offCoordinatesSubmodule, LinearMap.mem_ker]; ext k
    simp [LinearMap.funLeft, spreadCoordinates_apply_of_injective hJ, x, u]
  simp only [mem_preimage, mem_iUnion]
  refine ⟨⟨J, hJ⟩, (a, ⟨x - spreadCoordinates J u, hw'⟩), ⟨⟨ha, hM⟩, trivial⟩, ?_⟩
  obtain ⟨e, he⟩ := hM
  have key : s a + ∑ i, (x - spreadCoordinates J u) i • v i a = -(columnMatrix J (fun i => v i a) u) := by
    have h1 : ∑ i, (x - spreadCoordinates J u) i • v i a = ∑ i, w i • v i a - columnMatrix J (fun i => v i a) u := by
      rw [← sum_spreadCoordinates_smul]; simp [sub_smul, Finset.sum_sub_distrib, x]
    rw [h1, ← add_sub_assoc, heq, zero_sub]
  simp only [badSetParametrization, solveCoordinates]
  rw [key, ← he, ContinuousLinearMap.inverse_equiv]
  simp [x]

end BadSetNullMeasure

open BadSetNullMeasure in
theorem volume_vanishingParameters_eq_zero : VolumeVanishingParametersEqZero := by
  intro d r I _ A s v hdr hloc
  classical
  refine measure_mono_null vanishingParameters_subset_iUnion_image ?_
  refine (PiLp.volume_preserving_ofLp (ι := I)).preimage_null ?_
  exact measure_iUnion_null fun J => volume_image_badSetParametrization_eq_zero J.1 J.2 hdr hloc

instance instFactVolumeVanishingParametersEqZero : Fact VolumeVanishingParametersEqZero := ⟨volume_vanishingParameters_eq_zero⟩

end MonopoleEquations
