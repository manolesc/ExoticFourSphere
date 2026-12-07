import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SameGermAlongZeros
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem isOpen_setOf_mk_mem {Ω : Set (ℝ × X)} (h : IsOpen Ω) (t : ℝ) : IsOpen {x : X | (t, x) ∈ Ω} :=
  h.preimage (continuous_const.prodMk continuous_id)

theorem hasSameGermAlongZeros_refl (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) :
    𝒢.HasSameGermAlongZeros R t 𝒢 R t where
  action_eq := rfl
  configurationAction_eq := rfl
  equationAction_eq := rfl
  gaugeFixingAction_eq := rfl
  expMap_eq := rfl
  actsTrivially_iff := fun _ => Iff.rfl
  orientation_eq := rfl
  exists_isOpen_invariant_germ_eq := ⟨{x | (t, x) ∈ 𝒢.domain}, isOpen_setOf_mk_mem hv.isOpen_domain t, fun x g hx => hv.act_mem_domain t x g hx,
    fun _ hx => ⟨hx, hx, rfl, rfl⟩, fun _ hx => hx.1, fun _ hx => hx.1⟩

theorem hasSameGermAlongZeros_restrictDomain (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ)
    (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) (hZ : 𝒢.zeroSetOn {t} ⊆ O) : 𝒢.HasSameGermAlongZeros R t (𝒢.restrictDomain O) R t where
  action_eq := rfl
  configurationAction_eq := rfl
  equationAction_eq := rfl
  gaugeFixingAction_eq := rfl
  expMap_eq := rfl
  actsTrivially_iff := fun _ => Iff.rfl
  orientation_eq := rfl
  exists_isOpen_invariant_germ_eq := ⟨{x | (t, x) ∈ 𝒢.domain ∩ O}, isOpen_setOf_mk_mem (hv.isOpen_domain.inter hO.1) t,
    fun x g hx => ⟨hv.act_mem_domain t x g hx.1, hO.2 t x g hx.2⟩,
    fun _ hx => ⟨hx.1, hx, rfl, rfl⟩, fun _ hx => ⟨hx.1, hZ ⟨hx, rfl⟩⟩, fun _ hx => hx.1⟩

variable {𝒢 𝒢' 𝒢'' : ParametrizedGaugeSystem X Y L L' G} {R R' R'' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0} {t t' t'' : ℝ}

theorem hasSameGermAlongZeros_symm (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t') : 𝒢'.HasSameGermAlongZeros R' t' 𝒢 R t := by
  obtain ⟨O, hO, hinv, hagree, hz, hz'⟩ := h.exists_isOpen_invariant_germ_eq
  refine ⟨h.action_eq.symm, h.configurationAction_eq.symm, h.equationAction_eq.symm, h.gaugeFixingAction_eq.symm, h.expMap_eq.symm, fun g => (h.actsTrivially_iff g).symm,
    h.orientation_eq.symm, ⟨O, hO, fun x g hx => ?_, fun x hx => ?_, hz', hz⟩⟩
  · have := hinv x g hx
    rwa [h.action_eq] at this
  · obtain ⟨a1, a2, a3, a4⟩ := hagree x hx
    exact ⟨a2, a1, a3.symm, a4.symm⟩

theorem mem_zeroSet_of_hasSameGermAlongZeros (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t') (x : X) (hx : (t, x) ∈ 𝒢.zeroSet) : (t', x) ∈ 𝒢'.zeroSet := by
  obtain ⟨O, -, -, hagree, hz, -⟩ := h.exists_isOpen_invariant_germ_eq
  have := hagree x (hz x hx)
  refine ⟨this.2.1, ?_⟩
  show 𝒢'.fieldEquation t' x = 0
  rw [← this.2.2.1]
  exact hx.2

theorem hasSameGermAlongZeros_trans (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t') (h' : 𝒢'.HasSameGermAlongZeros R' t' 𝒢'' R'' t'') :
    𝒢.HasSameGermAlongZeros R t 𝒢'' R'' t'' := by
  obtain ⟨O, hO, hinv, hagree, hz, hz'⟩ := h.exists_isOpen_invariant_germ_eq
  obtain ⟨O', hO', hinv', hagree', hw, hw'⟩ := h'.exists_isOpen_invariant_germ_eq
  refine ⟨h.action_eq.trans h'.action_eq, h.configurationAction_eq.trans h'.configurationAction_eq, h.equationAction_eq.trans h'.equationAction_eq, h.gaugeFixingAction_eq.trans h'.gaugeFixingAction_eq,
    h.expMap_eq.trans h'.expMap_eq, fun g => (h.actsTrivially_iff g).trans (h'.actsTrivially_iff g), h.orientation_eq.trans h'.orientation_eq,
    ⟨O ∩ O', hO.inter hO', fun x g hx => ⟨hinv x g hx.1, ?_⟩, fun x hx => ?_,
      fun x hx => ⟨hz x hx, hw x (mem_zeroSet_of_hasSameGermAlongZeros h x hx)⟩,
      fun x hx => ⟨hz' x (mem_zeroSet_of_hasSameGermAlongZeros (hasSameGermAlongZeros_symm h') x hx), hw' x hx⟩⟩⟩
  · rw [h.action_eq]
    exact hinv' x g hx.2
  · obtain ⟨a1, -, a3, a4⟩ := hagree x hx.1
    obtain ⟨-, b2, b3, b4⟩ := hagree' x hx.2
    exact ⟨a1, b2, a3.trans b3, a4.trans b4⟩

theorem linearizedEquation_eq_and_deformationOperator_eq (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t') (x : X) (hx : (t, x) ∈ 𝒢.zeroSet) :
    𝒢.linearizedEquation t x = 𝒢'.linearizedEquation t' x ∧ 𝒢.deformationOperator t x = 𝒢'.deformationOperator t' x := by
  obtain ⟨O, hO, -, hagree, hz, -⟩ := h.exists_isOpen_invariant_germ_eq
  have hxO := hz x hx
  have hev : 𝒢.fieldEquation t =ᶠ[𝓝 x] 𝒢'.fieldEquation t' :=
    Filter.eventually_of_mem (hO.mem_nhds hxO) fun y hy => (hagree y hy).2.2.1
  have hD : 𝒢.linearizedEquation t x = 𝒢'.linearizedEquation t' x := hev.fderiv_eq
  refine ⟨hD, ?_⟩
  unfold ParametrizedGaugeSystem.deformationOperator
  rw [hD, (hagree x hxO).2.2.2]

theorem mem_orbitZeroSetOn_iff {q : 𝒢.OrbitSpace} : q ∈ 𝒢.orbitZeroSetOn {t} ↔ ∃ x, (t, x) ∈ 𝒢.zeroSet ∧ 𝒢.toOrbitSpace (t, x) = q := by
  constructor
  · rintro ⟨⟨s, x⟩, ⟨hz, hs⟩, rfl⟩
    have hs' : s = t := hs
    subst hs'
    exact ⟨x, hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(t, x), ⟨hx, rfl⟩, rfl⟩

end SameGermAlongZeros
end MonopoleEquations
