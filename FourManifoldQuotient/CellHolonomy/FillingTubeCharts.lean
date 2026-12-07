import FourManifoldQuotient.CellHolonomy.UniversalHolonomy
import FourManifoldQuotient.CellHolonomy.CodimTwoHolonomyExtensionStatement
import FourManifoldQuotient.CellHolonomy.CodimTwoHolonomyExtensionHolds

open Set unitInterval Metric CategoryTheory

namespace FourManifoldQuotient

namespace FillingTubeCharts

variable {Y : Type} [TopologicalSpace Y]

lemma homotopic_of_universalHolonomy_eq [PathConnectedSpace Y] (z : Y) {a c : Y} (p1 p2 : Path a c)
    (h : (UniversalHolonomy.universalHolonomy z).toFun p1 = (UniversalHolonomy.universalHolonomy z).toFun p2) : p1.Homotopic p2 := by
  have h1 : UniversalHolonomy.loopOfPath z p1 = UniversalHolonomy.loopOfPath z p2 := inv_injective h
  have e : ∀ η : Path a c, UniversalHolonomy.pathClass η = inv (UniversalHolonomy.pathFromBase z a) ≫
      (UniversalHolonomy.loopOfPath z η : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z) ≫ UniversalHolonomy.pathFromBase z c := by
    intro η; simp [UniversalHolonomy.loopOfPath]
  have h2 : UniversalHolonomy.pathClass p1 = UniversalHolonomy.pathClass p2 := by rw [e p1, e p2, h1]
  exact Path.Homotopic.Quotient.eq.mp h2

def torusProdBallHomeomorph : CircleProdCircle × ↥(ball (0 : ℂ) 1) ≃ₜ ↥((univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1) where
  toFun p := ⟨(p.1, p.2), trivial, p.2.2⟩
  invFun q := (q.1.1, ⟨q.1.2, q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)

variable {b : CircleProdCircle × ℂ → Y} (hb : IsTorusTubeEmbedding b)

def tubeMap : C(CircleProdCircle × ↥(ball (0 : ℂ) 1), Y) :=
  ⟨fun p => b (p.1, p.2), hb.isOpenEmbedding_restrict_ball.continuous.comp torusProdBallHomeomorph.continuous⟩

include hb in
lemma tubeMap_apply (p : CircleProdCircle × ↥(ball (0 : ℂ) 1)) : tubeMap hb p = b (p.1, p.2) := rfl

lemma isOpenEmbedding_tubeMap : Topology.IsOpenEmbedding (tubeMap hb) :=
  hb.isOpenEmbedding_restrict_ball.comp torusProdBallHomeomorph.isOpenEmbedding

include hb in
lemma inj {t t' : CircleProdCircle} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h : b (t, z) = b (t', 0)) : z = 0 := by
  have := (isOpenEmbedding_tubeMap hb).injective (a₁ := (t, ⟨z, hz⟩)) (a₂ := (t', ⟨0, mem_ball_self one_pos⟩)) h
  exact congrArg Subtype.val (congrArg Prod.snd this)

include hb in
lemma mem_compl_zeroSectionTorus_of_ne_zero {t : CircleProdCircle} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0) : b (t, z) ∈ (zeroSectionTorus b)ᶜ := by
  rintro ⟨t', ht'⟩
  exact h0 (inj hb hz ht'.symm)

include hb in
lemma isClosed_zeroSectionTorus [T2Space Y] : IsClosed (zeroSectionTorus b) := by
  have : zeroSectionTorus b = range fun t : CircleProdCircle => tubeMap hb (t, ⟨0, mem_ball_self one_pos⟩) := rfl
  rw [this]
  exact (isCompact_range ((tubeMap hb).continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

include hb in
lemma dense_compl_zeroSectionTorus : Dense (zeroSectionTorus b)ᶜ := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨y, hy⟩
  by_cases hyC : y ∈ (zeroSectionTorus b)ᶜ
  · exact ⟨y, hy, hyC⟩
  obtain ⟨t, rfl⟩ := not_not.mp hyC
  let φ : C(↥(ball (0 : ℂ) 1), Y) :=
    (tubeMap hb).comp ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩
  have hφ : IsOpen (φ ⁻¹' O) := hO.preimage φ.continuous
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hφ ⟨0, mem_ball_self one_pos⟩ hy
  set r : ℝ := min ε 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by have := min_le_right ε 1; linarith
  have hrε : r < ε := by have := min_le_left ε 1; linarith
  have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  refine ⟨φ ⟨r, hmem⟩, hsub ?_,
    (mem_compl_zeroSectionTorus_of_ne_zero hb (t := t) (z := (r : ℂ)) hmem (by exact_mod_cast hr0.ne') : _)⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg hr0.le]
  exact hrε

end FillingTubeCharts

end FourManifoldQuotient
