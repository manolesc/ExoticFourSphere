import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.ExistenceNondegenerateFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open scoped Topology Manifold ContDiff
open Set Filter Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]
  {f f₁ : M → ℝ} {p q x : M} {a : ℝ}

omit [I.Boundaryless] in
lemma writtenInChart_eventuallyEq_add_const (h : f₁ =ᶠ[𝓝 x] fun y => f y + a) :
    writtenInChart I f₁ x =ᶠ[𝓝 (extChartAt I x x)] fun u => writtenInChart I f x u + a := by
  have : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)), f₁ y = f y + a := by
    rwa [extChartAt_to_inv]
  exact (continuousAt_extChartAt_symm x).eventually this

theorem isCriticalPoint_congr_add_const (hf₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) f₁ x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (h : f₁ =ᶠ[𝓝 x] fun y => f y + a) :
    IsCriticalPoint I f₁ x ↔ IsCriticalPoint I f x := by
  rw [isCriticalPoint_iff_fderiv_writtenInChart_self_eq_zero hf₁, isCriticalPoint_iff_fderiv_writtenInChart_self_eq_zero hf,
    (writtenInChart_eventuallyEq_add_const h).fderiv_eq, fderiv_add_const]

omit [I.Boundaryless] in
theorem secondDeriv_congr_add_const (h : f₁ =ᶠ[𝓝 x] fun y => f y + a) :
    secondDeriv I f₁ x = secondDeriv I f x := by
  have h1 : fderiv ℝ (writtenInChart I f₁ x) =ᶠ[𝓝 (extChartAt I x x)]
      fderiv ℝ (fun u => writtenInChart I f x u + a) := (writtenInChart_eventuallyEq_add_const h).fderiv
  have h2 : fderiv ℝ (fun u => writtenInChart I f x u + a) = fderiv ℝ (writtenInChart I f x) :=
    funext fun u => fderiv_add_const a
  rw [h2] at h1
  rw [secondDeriv_def, secondDeriv_def]
  change secondDerivInChart I f₁ x x = secondDerivInChart I f x x
  exact h1.fderiv_eq

lemma continuousOn_fderiv_writtenInChart [IsManifold I 1 M] (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (q : M) :
    ContinuousOn (fderiv ℝ (writtenInChart I f q)) (extChartAt I q).target :=
  (contDiffOn_comp_extChartAt_symm hf q).continuousOn_fderiv_of_isOpen
    (isOpen_extChartAt_target q) le_rfl

lemma differentiableAt_writtenInChart [IsManifold I 1 M] (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {u : E}
    (hu : u ∈ (extChartAt I q).target) : DifferentiableAt ℝ (writtenInChart I f q) u :=
  ((contDiffOn_comp_extChartAt_symm hf q).differentiableOn one_ne_zero).differentiableAt
    ((isOpen_extChartAt_target q).mem_nhds hu)

theorem isClosed_setOf_isCriticalPoint_family [IsManifold I 1 M] {P : Type*} [TopologicalSpace P]
    {F : P → M → ℝ} (hF : ∀ c, ContMDiff I 𝓘(ℝ, ℝ) 1 (F c))
    (hcont : ∀ q : M, ContinuousOn (fun z : P × E => fderiv ℝ (writtenInChart I (F z.1) q) z.2)
      (univ ×ˢ (extChartAt I q).target)) :
    IsClosed {z : P × M | IsCriticalPoint I (F z.1) z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨c₀, x₀⟩ h₀
  have hg : ContinuousOn (fun z : P × M => fderiv ℝ (writtenInChart I (F z.1) x₀) (extChartAt I x₀ z.2))
      (univ ×ˢ (extChartAt I x₀).source) :=
    (hcont x₀).comp (continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd
      fun z hz => hz.2)) fun z hz => ⟨trivial, (extChartAt I x₀).map_source hz.2⟩
  refine ⟨(univ ×ˢ (extChartAt I x₀).source) ∩ (fun z : P × M =>
      fderiv ℝ (writtenInChart I (F z.1) x₀) (extChartAt I x₀ z.2)) ⁻¹' {L | L ≠ 0}, ?_,
    hg.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_source x₀)) isOpen_ne, ?_⟩
  · rintro ⟨c, x⟩ ⟨⟨-, hx⟩, hne⟩ hcrit
    exact hne ((isCriticalPoint_iff_fderiv_writtenInChart_eq_zero (hF c x) hx).1 hcrit)
  · exact ⟨⟨trivial, mem_extChartAt_source x₀⟩, fun h => h₀
      ((isCriticalPoint_iff_fderiv_writtenInChart_eq_zero (hF c₀ x₀) (mem_extChartAt_source x₀)).2 h)⟩

theorem isClosed_setOf_isCriticalPoint [IsManifold I 1 M] (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    IsClosed {x : M | IsCriticalPoint I f x} := by
  have := isClosed_setOf_isCriticalPoint_family (I := I) (P := Unit) (F := fun _ => f) (fun _ => hf)
    fun q => (continuousOn_fderiv_writtenInChart hf q).comp continuousOn_snd fun z hz => hz.2
  exact this.preimage (continuous_const.prodMk continuous_id : Continuous fun x : M => ((), x))

lemma finrank_eq_finrank_dual [FiniteDimensional ℝ E] :
    Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
  (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
    (LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ))

lemma IsNondegenerate.exists_continuousLinearEquiv_coe_eq [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsNondegenerate B) : ∃ Φ : E ≃L[ℝ] (E →L[ℝ] ℝ), (Φ : E →L[ℝ] (E →L[ℝ] ℝ)) = B := by
  have hinj : Injective B := (injective_iff_map_eq_zero _).2 fun v hv =>
    hB v fun w => by rw [hv]; rfl
  exact ⟨(LinearMap.linearEquivOfInjective (B : E →ₗ[ℝ] (E →L[ℝ] ℝ)) hinj
    finrank_eq_finrank_dual).toContinuousLinearEquiv, by ext v w; rfl⟩

theorem eventually_eq_of_isCriticalPoint_of_isNondegenerate [IsManifold I 2 M] [FiniteDimensional ℝ E]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hp : IsCriticalPoint I f p) (hnd : IsNondegenerate (secondDeriv I f p)) :
    ∀ᶠ x in 𝓝 p, IsCriticalPoint I f x → x = p := by
  set g := writtenInChart I f p
  set u₀ := extChartAt I p p
  have hV : IsOpen (extChartAt I p).target := isOpen_extChartAt_target p
  have hg2 : ContDiffOn ℝ 2 g (extChartAt I p).target := contDiffOn_comp_extChartAt_symm hf p
  have hG : ContDiffAt ℝ 1 (fderiv ℝ g) u₀ :=
    (hg2.fderiv_of_isOpen (m := 1) hV (by norm_num)).contDiffAt
      (hV.mem_nhds (mem_extChartAt_target p))
  obtain ⟨Φ, hΦ⟩ := IsNondegenerate.exists_continuousLinearEquiv_coe_eq (isNondegenerate_secondDeriv_iff.1 hnd)
  have hstrict : HasStrictFDerivAt (fderiv ℝ g) (Φ : E →L[ℝ] (E →L[ℝ] ℝ)) u₀ := by
    rw [hΦ]; exact hG.hasStrictFDerivAt one_ne_zero
  have h00 : fderiv ℝ g u₀ = 0 :=
    (isCriticalPoint_iff_fderiv_writtenInChart_self_eq_zero ((hf p).mdifferentiableAt (by norm_num))).1 hp
  have hloc : ∀ᶠ u in 𝓝 u₀, fderiv ℝ g u = 0 → u = u₀ := by
    filter_upwards [hstrict.eventually_left_inverse] with u hu h0
    rw [← hu, h0, ← h00, hstrict.localInverse_apply_image]
  filter_upwards [(continuousAt_extChartAt p).eventually hloc, extChartAt_source_mem_nhds (I := I) p]
    with x hx hxs hcrit
  exact (extChartAt I p).injOn hxs (mem_extChartAt_source p)
    (hx ((isCriticalPoint_iff_fderiv_writtenInChart_eq_zero ((hf x).of_le one_le_two) hxs).1 hcrit))

theorem HasNondegenerateCriticalPoints.finite_setOf_isCriticalPoint [IsManifold I 2 M] [FiniteDimensional ℝ E]
    [CompactSpace M] (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hM : HasNondegenerateCriticalPoints I f) :
    {x : M | IsCriticalPoint I f x}.Finite := by
  have hc : IsCompact {x : M | IsCriticalPoint I f x} :=
    (isClosed_setOf_isCriticalPoint (hf.of_le one_le_two)).isCompact
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover (fun x => {y | IsCriticalPoint I f y → y = x})
    fun x hx => eventually_eq_of_isCriticalPoint_of_isNondegenerate hf hx (hM x hx)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
  rw [Finset.mem_coe, hyx hy]
  exact hxt

section

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

theorem HasNondegenerateCriticalPoints.exists_injOnCriticalPoints (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hM : HasNondegenerateCriticalPoints I f) :
    ∃ f' : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f' ∧ HasNondegenerateCriticalPoints I f' ∧
      HasNondegenerateCriticalPoints.InjOnCriticalPoints I f' ∧ (∀ x, IsCriticalPoint I f' x ↔ IsCriticalPoint I f x) ∧
      (∀ x, IsCriticalPoint I f x → secondDeriv I f' x = secondDeriv I f x) := by
  have hf2 : ContMDiff I 𝓘(ℝ, ℝ) 2 f := hf.of_le ENat.LEInfty.out
  have hf1 : ContMDiff I 𝓘(ℝ, ℝ) 1 f := hf.of_le ENat.LEInfty.out
  set S := {x : M | IsCriticalPoint I f x} with hS_def
  have hS : S.Finite := hM.finite_setOf_isCriticalPoint hf2
  have hρ : ∀ p : M, ∃ ρ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ x in 𝓝ˢ (S \ {p}), ρ x = 0) ∧ ∀ᶠ x in 𝓝 p, ρ x = 1 := by
    intro p
    obtain ⟨ρ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
      hS.diff.isClosed isClosed_singleton disjoint_sdiff_left
    exact ⟨ρ, h0, by rwa [nhdsSet_singleton] at h1⟩
  choose ρ hρ0 hρ1 using hρ
  obtain ⟨w, hw⟩ : ∃ w : M → ℝ, S.InjOn w := by
    haveI : Finite S := hS.to_subtype
    classical
    let e := Finite.equivFin S
    refine ⟨fun x => if h : x ∈ S then ((e ⟨x, h⟩ : ℕ) : ℝ) else 0, fun x hx y hy hxy => ?_⟩
    simp only [dif_pos hx, dif_pos hy, Nat.cast_inj] at hxy
    exact congrArg Subtype.val (e.injective (Fin.ext hxy))
  set T := hS.toFinset with hT
  set G : M → ℝ := fun x => ∑ p ∈ T, w p • ρ p x with hG_def
  have hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G :=
    ContMDiff.sum fun p _ =>
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun _ : M => w p).smul (ρ p).contMDiff
  have hG1 : ContMDiff I 𝓘(ℝ, ℝ) 1 G := hG.of_le ENat.LEInfty.out
  set F : ℝ → M → ℝ := fun c x => f x + c • G x with hF_def
  have hF : ∀ c, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F c) := fun c =>
    hf.add ((contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun _ : M => c).smul hG)
  have hF1 : ∀ c, ContMDiff I 𝓘(ℝ, ℝ) 1 (F c) := fun c => (hF c).of_le ENat.LEInfty.out
  have hF0 : F 0 = f := by funext x; simp [hF_def]
  have hC : IsClosed {z : ℝ × M | IsCriticalPoint I (F z.1) z.2} := by
    refine isClosed_setOf_isCriticalPoint_family hF1 fun q => ?_
    have heq : ∀ z ∈ univ ×ˢ (extChartAt I q).target, fderiv ℝ (writtenInChart I f q) z.2 +
        z.1 • fderiv ℝ (writtenInChart I G q) z.2 = fderiv ℝ (writtenInChart I (F z.1) q) z.2 := by
      rintro ⟨c, u⟩ ⟨-, hu⟩
      have hGu : DifferentiableAt ℝ (fun u => c • writtenInChart I G q u) u :=
        (differentiableAt_writtenInChart hG1 hu).const_smul c
      change _ = fderiv ℝ (fun u => writtenInChart I f q u + c • writtenInChart I G q u) u
      rw [fderiv_fun_add (differentiableAt_writtenInChart hf1 hu) hGu,
        fderiv_fun_const_smul (differentiableAt_writtenInChart hG1 hu)]
    refine ContinuousOn.congr ?_ fun z hz => (heq z hz).symm
    exact ((continuousOn_fderiv_writtenInChart hf1 q).comp continuousOn_snd fun z hz => hz.2).add
      (continuousOn_fst.smul ((continuousOn_fderiv_writtenInChart hG1 q).comp continuousOn_snd
        fun z hz => hz.2))
  set A : M → Set M := fun p => {x | ρ p x = 1 ∧ ∀ p' ∈ T, p' ≠ p → ρ p' x = 0} with hA_def
  have hA : ∀ p ∈ S, A p ∈ 𝓝 p := by
    intro p hp
    have h2 : ∀ᶠ x in 𝓝 p, ∀ p' ∈ T, p' ≠ p → ρ p' x = 0 := by
      refine (eventually_all_finset T).2 fun p' _ => ?_
      by_cases hne : p' = p
      · exact Eventually.of_forall fun x h => absurd hne h
      · have hmem : p ∈ S \ {p'} := ⟨hp, fun h => hne (mem_singleton_iff.1 h).symm⟩
        exact ((hρ0 p').filter_mono (nhds_le_nhdsSet hmem)).mono fun x hx _ => hx
    exact (hρ1 p).and h2
  have hGA : ∀ p ∈ S, ∀ x ∈ A p, G x = w p := by
    intro p hp x hx
    rw [hG_def]
    dsimp only
    rw [Finset.sum_eq_single p (fun p' hp' hne => by rw [hx.2 p' hp' hne, smul_zero])
      (fun h => (h (hS.mem_toFinset.2 hp)).elim), hx.1, smul_eq_mul, mul_one]
  set N : Set M := ⋃ p ∈ S, interior (A p) with hN_def
  have hNo : IsOpen N := isOpen_biUnion fun _ _ => isOpen_interior
  have hSN : S ⊆ N := fun p hp => mem_biUnion hp (mem_interior_iff_mem_nhds.2 (hA p hp))
  have hFN : ∀ c, ∀ x ∈ N, ∃ p ∈ S, F c =ᶠ[𝓝 x] fun y => f y + c • w p := by
    intro c x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    refine ⟨p, hp, ?_⟩
    filter_upwards [mem_of_superset (isOpen_interior.mem_nhds hxp) interior_subset] with y hy
    simp only [hF_def, hGA p hp y hy]
  have hK : IsCompact Nᶜ := hNo.isClosed_compl.isCompact
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ Nᶜ, ¬ IsCriticalPoint I (F c) x := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h0x : ((0 : ℝ), x) ∈ {z : ℝ × M | IsCriticalPoint I (F z.1) z.2}ᶜ := by
      intro h
      simp only [mem_setOf_eq, hF0] at h
      exact hx (hSN h)
    exact hC.isOpen_compl.mem_nhds h0x
  set B : Set ℝ := {c | ∃ p ∈ S, ∃ p' ∈ S, p ≠ p' ∧ f p + c * w p = f p' + c * w p'} with hB_def
  have hB : B.Finite := by
    refine Set.Finite.subset
      (s := ⋃ p ∈ S, ⋃ p' ∈ S, {c : ℝ | p ≠ p' ∧ f p + c * w p = f p' + c * w p'})
      (hS.biUnion fun p hp => hS.biUnion fun p' hp' => Set.Subsingleton.finite ?_) ?_
    · rintro c₁ ⟨hne, h₁⟩ c₂ ⟨-, h₂⟩
      have hw' : w p - w p' ≠ 0 := sub_ne_zero.2 fun h => hne (hw hp hp' h)
      apply mul_right_cancel₀ hw'
      linear_combination h₁ - h₂
    · rintro c ⟨p, hp, p', hp', hc⟩
      exact mem_biUnion hp (mem_biUnion hp' hc)
  obtain ⟨c, hcK, hcB⟩ : ∃ c, (∀ x ∈ Nᶜ, ¬ IsCriticalPoint I (F c) x) ∧ c ∉ B := by
    have hinf : {c : ℝ | ∀ x ∈ Nᶜ, ¬ IsCriticalPoint I (F c) x}.Infinite := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hsmall
      refine Set.Infinite.mono hball ?_
      rw [Real.ball_eq_Ioo]
      exact Ioo_infinite (by linarith)
    obtain ⟨c, hc⟩ := (hinf.diff hB).nonempty
    exact ⟨c, hc.1, hc.2⟩
  have hcrit : ∀ x, IsCriticalPoint I (F c) x ↔ IsCriticalPoint I f x := by
    intro x
    by_cases hx : x ∈ N
    · obtain ⟨p, -, hFp⟩ := hFN c x hx
      exact isCriticalPoint_congr_add_const ((hF c x).mdifferentiableAt (by simp))
        ((hf x).mdifferentiableAt (by simp)) hFp
    · exact iff_of_false (hcK x hx) fun h => hx (hSN h)
  have hhess : ∀ x, IsCriticalPoint I f x → secondDeriv I (F c) x = secondDeriv I f x := by
    intro x hx
    obtain ⟨p, -, hFp⟩ := hFN c x (hSN hx)
    exact secondDeriv_congr_add_const hFp
  refine ⟨F c, hF c, fun x hx => ?_, ?_, hcrit, hhess⟩
  · rw [hhess x ((hcrit x).1 hx)]
    exact hM x ((hcrit x).1 hx)
  · intro p hp p' hp' hval
    have hpS : p ∈ S := (hcrit p).1 hp
    have hp'S : p' ∈ S := (hcrit p').1 hp'
    by_contra hne
    refine hcB ⟨p, hpS, p', hp'S, hne, ?_⟩
    have hGp : G p = w p := hGA p hpS p (mem_of_mem_nhds (hA p hpS))
    have hGp' : G p' = w p' := hGA p' hp'S p' (mem_of_mem_nhds (hA p' hp'S))
    simpa [hF_def, hGp, hGp', smul_eq_mul] using hval

end

theorem exists_contMDiff_hasNondegenerateCriticalPoints_injOn [FiniteDimensional ℝ E]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasNondegenerateCriticalPoints I f ∧
      HasNondegenerateCriticalPoints.InjOnCriticalPoints I f := by
  obtain ⟨f, hf, hM⟩ := exists_contMDiff_hasNondegenerateCriticalPoints I (M := M)
  obtain ⟨f', hf', hM', hinj, -, -⟩ := hM.exists_injOnCriticalPoints hf
  exact ⟨f', hf', hM', hinj⟩

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
