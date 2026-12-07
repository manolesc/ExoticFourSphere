import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartBallLocalHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeBoundaryLocalization
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ManifoldHomogeneity
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C) (l : ℕ)

abbrev Sphere : Type := unitSphere (l + 1)

instance instFactFinrankRealCoordinateSpace :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (l + 1 + 1))) = l + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩

def sphereGenerator : R ⟶ singularHomology C R (TopCat.of (Sphere l)) (l + 1) :=
  (relativeTopHomologyDiskIso C R (l + 2)).inv ≫ (relativeSingularHomologyDiskIsoSphere C R (l + 1) l).hom

instance instIsIsoSphereGenerator : IsIso (sphereGenerator C R l) := by unfold sphereGenerator; infer_instance

def localSphereGenerator (x : Sphere l) : R ⟶ relativeSingularHomology C R (subspaceInclusion (TopCat.of (Sphere l)) ({x}ᶜ : Set (Sphere l))) (l + 1) :=
  sphereGenerator C R l ≫ toRelativeSingularHomology C R (subspaceInclusion (TopCat.of (Sphere l)) ({x}ᶜ : Set (Sphere l))) (l + 1)

instance instContractibleSpaceComplSingleton (x : Sphere l) : ContractibleSpace ↥({x}ᶜ : Set (Sphere l)) := by
  let e := stereographic' (E := EuclideanSpace ℝ (Fin (l + 1 + 1))) (l + 1) x
  have hs : e.source = {x}ᶜ := stereographic'_source x
  have ht : e.target = univ := stereographic'_target x
  let φ : ↥({x}ᶜ : Set (Sphere l)) ≃ₜ ↥(univ : Set (EuclideanSpace ℝ (Fin (l + 1)))) :=
    (Homeomorph.setCongr hs.symm).trans (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht))
  have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin (l + 1)))) := convex_univ.contractibleSpace univ_nonempty
  exact φ.contractibleSpace

instance instIsIsoToRelativeSingularHomologyCompl (x : Sphere l) :
    IsIso (toRelativeSingularHomology C R (subspaceInclusion (TopCat.of (Sphere l)) ({x}ᶜ : Set (Sphere l))) (l + 1)) :=
  isIso_toRelativeSingularHomology_of_contractible C R (TopCat.of (Sphere l)) ({x}ᶜ : Set (Sphere l)) (l + 1) (Nat.succ_pos l)

instance instIsIsoLocalSphereGenerator (x : Sphere l) : IsIso (localSphereGenerator C R l x) := by unfold localSphereGenerator; infer_instance

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T1Space M]
variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M}

theorem chartClass_eq_of_radius_le (B B' : BallInChartTarget e x) (hle : B.radius ≤ B'.radius) : B.chartClass C R = B'.chartClass C R := by
  let ι : C(↥(ball (e x) B.radius), ↥(ball (e x) B'.radius)) := ⟨Set.inclusion (ball_subset_ball hle), continuous_inclusion _⟩
  have hι : MapsTo ι {v | v.1 ≠ e x} {v | v.1 ≠ e x} := fun v hv => hv
  have h1 : relativeSingularHomologyMapOfMapsTo C R ι hι n ≫ relativeSingularHomologyMapOfMapsTo C R B'.ballParametrization B'.ballParametrization_mapsTo n =
      relativeSingularHomologyMapOfMapsTo C R B.ballParametrization B.ballParametrization_mapsTo n := by
    rw [← relativeSingularHomologyMapOfMapsTo_comp]; rfl
  have h2 : relativeSingularHomologyMapOfMapsTo C R ι hι n ≫ (B'.translationIso C R n).hom = (B.translationIso C R n).hom := by
    show relativeSingularHomologyMapOfMapsTo C R ι hι n ≫
        relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin (e x) B'.radius) (ballTranslateToOrigin_mapsTo_puncturedSpace (e x) B'.radius) n =
      relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin (e x) B.radius) (ballTranslateToOrigin_mapsTo_puncturedSpace (e x) B.radius) n
    rw [← relativeSingularHomologyMapOfMapsTo_comp]; rfl
  rw [B.chartClass_eq_comp_ballParametrization C R, B'.chartClass_eq_comp_ballParametrization C R, ← h1]
  congr 1
  rw [← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, (Iso.eq_comp_inv _).2 h2]

theorem chartClass_eq (B B' : BallInChartTarget e x) : B.chartClass C R = B'.chartClass C R := by
  rcases le_total B.radius B'.radius with h | h
  · exact chartClass_eq_of_radius_le C R B B' h
  · exact (chartClass_eq_of_radius_le C R B' B h).symm

end

section

open scoped Manifold ContDiff
open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 n) ∞ M]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M] in
lemma extChartAt_apply (x₀ y : M) : extChartAt (𝓡 n) x₀ y = chartAt (EuclideanSpace ℝ (Fin n)) x₀ y := rfl

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M] in
lemma extChartAt_symm_apply (x₀ : M) (v : EuclideanSpace ℝ (Fin n)) :
    (extChartAt (𝓡 n) x₀).symm v = (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm v := rfl

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M] in
lemma extChartAt_target_eq (x₀ : M) : (extChartAt (𝓡 n) x₀).target = (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target := by
  rw [extChartAt_target]; simp

theorem exists_homeomorph_chartClass_comp_localHomologyMap_eq (x₀ : M) {ρ ρ' : ℝ} (hρρ' : ρ < ρ')
    (hρ' : ball (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x₀) ρ' ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target) {x x' : M}
    (hxs : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) (hx's : x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source)
    (hx : chartAt (EuclideanSpace ℝ (Fin n)) x₀ x ∈ ball (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x₀) ρ)
    (hx' : chartAt (EuclideanSpace ℝ (Fin n)) x₀ x' ∈ ball (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x₀) ρ) :
    ∃ (h : M ≃ₜ M) (_ : (ContinuousMap.id M).Homotopy (h : C(M, M))) (_ : h x = x')
      (B : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin n)) x₀) x) (B' : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin n)) x₀) (h x)),
      B.chartClass C R ≫ localHomologyMapOfHomeomorph C R h x n = B'.chartClass C R := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with he
  have hρpos : 0 < ρ := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
  let χ : ContDiffBump (e x₀) := ⟨ρ, (ρ + ρ') / 2, hρpos, by linarith⟩
  have hχt : tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ (extChartAt (𝓡 n) x₀).target := by
    rw [χ.tsupport_eq, extChartAt_target_eq]
    exact (closedBall_subset_ball (by show (ρ + ρ') / 2 < ρ'; linarith)).trans hρ'
  have hχK : IsCompact (tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ)) := χ.hasCompactSupport
  set w : EuclideanSpace ℝ (Fin n) := e x' - e x with hw
  let Φ := SmoothIdentityIsotopy.ofVectorField (chartBumpField x₀ χ w) (contMDiff_chartBumpField χ.contDiff hχK hχt)
  let h : M ≃ₜ M := (Φ.1 1).toHomeomorph
  have hcont : Continuous fun p : M × ℝ => Φ.1 p.2 p.1 := Φ.contMDiff.continuous
  let H : (ContinuousMap.id M).Homotopy (h : C(M, M)) :=
    { toFun := fun q => Φ.1 (q.1 : ℝ) q.2
      continuous_toFun := hcont.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      map_zero_left := fun v => by show Φ.1 0 v = v; rw [Φ.map_zero]; rfl
      map_one_left := fun v => rfl }
  have hball : ball (extChartAt (𝓡 n) x₀ x₀) ρ ⊆ (extChartAt (𝓡 n) x₀).target := by
    rw [extChartAt_target_eq]; exact (ball_subset_ball hρρ'.le).trans hρ'
  have hχ1 : ∀ y ∈ ball (extChartAt (𝓡 n) x₀ x₀) ρ, (χ : EuclideanSpace ℝ (Fin n) → ℝ) y = 1 :=
    fun y hy => χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have htr : ∀ c, c ∈ ball (e x₀) ρ → c + w ∈ ball (e x₀) ρ → Φ.1 1 (e.symm c) = e.symm (c + w) := fun c hc hcw =>
    ofVectorField_chartBumpField_one_extChartAt_symm χ.contDiff hχK hχt hball hχ1 hc hcw
  have hx1 : h x = x' := by
    show Φ.1 1 x = x'
    have := htr (e x) hx (by rw [hw, add_sub_cancel]; exact hx')
    rw [e.left_inv hxs, hw, add_sub_cancel, e.left_inv hx's] at this
    exact this
  obtain ⟨r, hr, hrx, hrx'⟩ : ∃ r > 0, ball (e x) r ⊆ ball (e x₀) ρ ∧ ball (e x') r ⊆ ball (e x₀) ρ := by
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.isOpen_iff.1 isOpen_ball (e x) hx
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.1 isOpen_ball (e x') hx'
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans h₁, (ball_subset_ball (min_le_right _ _)).trans h₂⟩
  have htgt : ball (e x₀) ρ ⊆ e.target := (ball_subset_ball hρρ'.le).trans hρ'
  let B : BallInChartTarget e x := ⟨hxs, r, hr, hrx.trans htgt⟩
  have hx1s : h x ∈ e.source := by rw [hx1]; exact hx's
  let B' : BallInChartTarget e (h x) := ⟨hx1s, r, hr, by rw [hx1]; exact hrx'.trans htgt⟩
  have htrans : ∀ y ∈ B.ballPreimage, h y ∈ e.source ∧ e (h y) = e y + w := by
    intro y hy
    have hey : e y ∈ ball (e x₀) ρ := hrx hy.2
    have heyw : e y + w ∈ ball (e x₀) ρ := by
      apply hrx'
      rw [mem_ball, dist_eq_norm, hw]
      have : e y + (e x' - e x) - e x' = e y - e x := by abel
      rw [this, ← dist_eq_norm]; exact hy.2
    have hΦ : Φ.1 1 y = e.symm (e y + w) := by
      have := htr (e y) hey heyw; rwa [e.left_inv hy.1] at this
    have ht : e y + w ∈ e.target := htgt heyw
    refine ⟨?_, ?_⟩
    · show Φ.1 1 y ∈ e.source; rw [hΦ]; exact e.map_target ht
    · show e (Φ.1 1 y) = e y + w; rw [hΦ, e.right_inv ht]
  exact ⟨h, H, hx1, B, B', chartClass_comp_localHomologyMapOfHomeomorph C R B h B' rfl w htrans⟩

end

section

variable {l}

abbrev intModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

lemma eq_hom_one_smul_id (α : intModule ⟶ intModule) : α = (α.hom (1 : ℤ) : ℤ) • 𝟙 intModule := by
  ext
  simp

lemma isUnit_hom_one_of_isIso (α : intModule ⟶ intModule) [IsIso α] : IsUnit (α.hom (1 : ℤ)) := by
  have h1 : (α ≫ inv α).hom (1 : ℤ) = 1 := by simp
  rw [ModuleCat.comp_apply] at h1
  have h2 : (inv α).hom (α.hom 1) = (α.hom 1) * (inv α).hom 1 := by
    conv_lhs => rw [show α.hom (1 : ℤ) = α.hom 1 • (1 : ℤ) by simp]
    rw [map_smul, smul_eq_mul]
  rw [h2] at h1
  exact IsUnit.of_mul_eq_one _ h1

variable {e : OpenPartialHomeomorph (Sphere l) (EuclideanSpace ℝ (Fin (l + 1)))} {x : Sphere l}

instance instIsIsoChartClass (B : BallInChartTarget e x) : IsIso (B.chartClass (ModuleCat.{0} ℤ) intModule) := by
  unfold BallInChartTarget.chartClass; infer_instance

def generatorComparisonAut (B : BallInChartTarget e x) : intModule ⟶ intModule := localSphereGenerator (ModuleCat.{0} ℤ) intModule l x ≫ inv (B.chartClass (ModuleCat.{0} ℤ) intModule)

instance instIsIsoGeneratorComparisonAut (B : BallInChartTarget e x) : IsIso (generatorComparisonAut B) := by unfold generatorComparisonAut; infer_instance

def generatorSign (B : BallInChartTarget e x) : ℤ := (generatorComparisonAut B).hom (1 : ℤ)

theorem isUnit_generatorSign (B : BallInChartTarget e x) : IsUnit (generatorSign B) := isUnit_hom_one_of_isIso (generatorComparisonAut B)

theorem localSphereGenerator_eq_generatorSign_smul (B : BallInChartTarget e x) :
    localSphereGenerator (ModuleCat.{0} ℤ) intModule l x = generatorSign B • B.chartClass (ModuleCat.{0} ℤ) intModule := by
  have h : localSphereGenerator (ModuleCat.{0} ℤ) intModule l x = generatorComparisonAut B ≫ B.chartClass (ModuleCat.{0} ℤ) intModule := by
    rw [generatorComparisonAut, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [h, eq_hom_one_smul_id (generatorComparisonAut B), Preadditive.zsmul_comp, Category.id_comp]
  rfl

end

section

variable {l}
variable {e : OpenPartialHomeomorph (Sphere l) (EuclideanSpace ℝ (Fin (l + 1)))} {x y : Sphere l}

lemma generatorSign_eq_of_chartClass_eq (B : BallInChartTarget e x) (B' : BallInChartTarget e x)
    (h : B.chartClass (ModuleCat.{0} ℤ) intModule = B'.chartClass (ModuleCat.{0} ℤ) intModule) : generatorSign B = generatorSign B' := by
  unfold generatorSign generatorComparisonAut; simp_rw [h]

lemma generatorSign_eq_of_eq (B : BallInChartTarget e x) (B' : BallInChartTarget e y) (hxy : x = y) : generatorSign B = generatorSign B' := by
  subst hxy; exact generatorSign_eq_of_chartClass_eq B B' (chartClass_eq _ _ B B')

lemma eq_of_smul_eq_smul_of_isIso {A : ModuleCat.{0} ℤ} (φ : intModule ⟶ A) [IsIso φ] {a b : ℤ} (h : a • φ = b • φ) : a = b := by
  have := congrArg (· ≫ inv φ) h
  simp only [Preadditive.zsmul_comp, IsIso.hom_inv_id] at this
  have h1 := congrArg (fun ψ : intModule ⟶ intModule => ψ.hom (1 : ℤ)) this
  simpa using h1

lemma localSphereGenerator_comp_localHomologyMap (h : Sphere l ≃ₜ Sphere l) (H : (ContinuousMap.id (Sphere l)).Homotopy (h : C(Sphere l, Sphere l))) (x : Sphere l) :
    localSphereGenerator C R l x ≫ localHomologyMapOfHomeomorph C R h x (l + 1) = localSphereGenerator C R l (h x) := by
  rw [localSphereGenerator, localSphereGenerator, Category.assoc, localHomologyMapOfHomeomorph, relativeSingularHomologyMapOfMapsTo, toRelativeSingularHomology_naturality, ← Category.assoc]
  congr 1
  have hid : singularHomologyMap C R (TopCat.ofHom (h : C(Sphere l, Sphere l))) (l + 1) = 𝟙 _ := by
    rw [← singularHomologyMap_eq_of_homotopic C R ⟨H⟩ (l + 1)]
    exact singularHomologyMap_id C R _ (l + 1)
  show sphereGenerator C R l ≫ singularHomologyMap C R (TopCat.ofHom (h : C(Sphere l, Sphere l))) (l + 1) = sphereGenerator C R l
  rw [hid, Category.comp_id]

theorem generatorSign_eq_of_mem_chartAt_source (x₀ : Sphere l) {x x' : Sphere l}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source) (hx' : x' ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)
    (B : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x) (B' : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x') :
    generatorSign B = generatorSign B' := by
  have htgt : (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).target = univ := stereographic'_target (-x₀)
  obtain ⟨ρ, hxρ, hx'ρ⟩ : ∃ ρ, chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x ∈ ball (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x₀) ρ ∧
      chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x' ∈ ball (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x₀) ρ := by
    refine ⟨max (dist (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x₀))
        (dist (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x') (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ x₀)) + 1, ?_, ?_⟩
    · exact mem_ball.2 (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    · exact mem_ball.2 (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
  obtain ⟨h, H, hx1, B₁, B₁', hpush⟩ := exists_homeomorph_chartClass_comp_localHomologyMap_eq (ModuleCat.{0} ℤ) intModule x₀ (lt_add_one ρ) (by rw [htgt]; exact subset_univ _)
    hx hx' hxρ hx'ρ
  have h1 : generatorSign B₁ = generatorSign B₁' := by
    apply eq_of_smul_eq_smul_of_isIso (B₁'.chartClass (ModuleCat.{0} ℤ) intModule)
    rw [← localSphereGenerator_eq_generatorSign_smul B₁', ← localSphereGenerator_comp_localHomologyMap (ModuleCat.{0} ℤ) intModule h H x, localSphereGenerator_eq_generatorSign_smul B₁,
      Preadditive.zsmul_comp, hpush]
  rw [generatorSign_eq_of_eq B B₁ rfl, h1, generatorSign_eq_of_eq B₁' B' hx1]

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology
