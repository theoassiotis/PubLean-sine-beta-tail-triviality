module

public import CollisionNoncollision.Configuration
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UrysohnsLemma

/-! Vague topology facts used for the collision witness in (3.3)
and for the localized collision sets in Proposition 2.3. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- Gluing configurations is continuous for the vague topology. -/
theorem continuous_configurationAdd :
    Continuous (fun p : Configuration × Configuration => p.1.add p.2) := by
  change @Continuous (Configuration × Configuration) Configuration _
    SineBetaDLR.Configuration.vagueTopology _
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  have h (θ : Configuration) : Integrable f.val θ.measure :=
    f.property.1.integrable_of_hasCompactSupport f.property.2
  change Continuous (fun p : Configuration × Configuration => ∫ x, f.val x ∂(p.1.add p.2).measure)
  simp_rw [SineBetaDLR.Configuration.add, integral_add_measure (h _) (h _)]
  have hc := SineBetaDLR.Configuration.continuous_integral_test f.val f.property.1 f.property.2
  exact (hc.comp continuous_fst).add (hc.comp continuous_snd)

/-- If a configuration has at least two particles at `x`, every nonnegative
vague test sees at least twice its value at `x`. -/
theorem two_mul_le_integral_of_collisionAt (θ : Configuration) (x : ℝ)
    (hθ : 2 ≤ θ.measure {x}) (f : C(ℝ, ℝ)) (hc : HasCompactSupport f)
    (hn : ∀ y, 0 ≤ f y) : 2 * f x ≤ ∫ y, f y ∂θ.measure := by
  have hi : Integrable f θ.measure := f.continuous.integrable_of_hasCompactSupport hc
  have hfin : θ.measure {x} ≠ ⊤ := isCompact_singleton.measure_lt_top.ne
  have hreal : 2 ≤ (θ.measure {x}).toReal := by
    simpa using ENNReal.toReal_mono hfin hθ
  calc
    2 * f x ≤ (θ.measure {x}).toReal * f x :=
      mul_le_mul_of_nonneg_right hreal (hn x)
    _ = ∫ y in ({x} : Set ℝ), f y ∂θ.measure := by
      rw [integral_singleton]
      rfl
    _ ≤ ∫ y, f y ∂θ.measure := by
      simpa only [setIntegral_univ] using
        setIntegral_mono_set (t := univ) hi.integrableOn
          (Eventually.of_forall hn) (Eventually.of_forall (singleton_subset_iff.mpr (mem_univ x)))

/-- Simultaneous convergence of configurations and positions preserves a collision
at the limiting position. -/
theorem isClosed_collisionAt :
    IsClosed {p : Configuration × ℝ | 2 ≤ p.1.measure {p.2}} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨θ, x⟩ hp
  have hlt : θ.measure {x} < 2 := lt_of_not_ge hp
  obtain ⟨U, hxU, hU, hmass⟩ :=
    isCompact_singleton.exists_isOpen_lt_of_lt (μ := θ.measure) 2 hlt
  obtain ⟨f, hfx, hf0, hfc, hfI⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hxU)
  have hi : Integrable f θ.measure := f.continuous.integrable_of_hasCompactSupport hfc
  have : IsFiniteMeasure (θ.measure.restrict U) := ⟨by simpa using hmass.trans_le le_top⟩
  have hltI : (∫ y, f y ∂θ.measure) < 2 := by
    calc
      (∫ y, f y ∂θ.measure) = ∫ y in U, f y ∂θ.measure :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hf0 hy)).symm
      _ ≤ ∫ _y in U, (1 : ℝ) ∂θ.measure :=
        integral_mono hi.integrableOn (integrable_const _) (fun y => (hfI y).2)
      _ = (θ.measure U).toReal := by simp [Measure.real]
      _ < 2 := by
        simpa using (ENNReal.toReal_lt_toReal hmass.ne_top (by simp)).2 hmass
  let T : Set (Configuration × ℝ) :=
    {p | (∫ y, f y ∂p.1.measure) < 2 * f p.2}
  have hT : IsOpen T := isOpen_lt
    ((SineBetaDLR.Configuration.continuous_integral_test f f.continuous hfc).comp continuous_fst)
    (continuous_const.mul (f.continuous.comp continuous_snd))
  have hpT : (θ, x) ∈ T := by
    change (∫ y, f y ∂θ.measure) < 2 * f x
    rw [hfx (mem_singleton x)]
    simpa using hltI
  refine Filter.mem_of_superset (hT.mem_nhds hpT) ?_
  rintro ⟨γ, y⟩ hyT hy
  exact (not_lt_of_ge (two_mul_le_integral_of_collisionAt γ y hy f hfc (fun z => (hfI z).1))) hyT

/-- Projecting the joint collision set along compact collision locations. -/
theorem isClosed_collision_in_compact {K : Set ℝ} (hK : IsCompact K) :
    IsClosed {θ : Configuration | ∃ x ∈ K, 2 ≤ θ.measure {x}} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Set (Configuration × K) :=
    (fun p : Configuration × K => (p.1, (p.2 : ℝ))) ⁻¹'
      {p : Configuration × ℝ | 2 ≤ p.1.measure {p.2}}
  have hA : IsClosed A :=
    isClosed_collisionAt.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace A hA using 1
  ext θ
  constructor
  · rintro ⟨x, hx, hθ⟩
    exact ⟨⟨θ, ⟨x, hx⟩⟩, hθ, rfl⟩
  · rintro ⟨⟨γ, x⟩, hx, rfl⟩
    exact ⟨x, x.property, hx⟩

theorem collision_eq_iUnion_closed :
    collision = ⋃ n : ℕ, {θ : Configuration | ∃ x ∈ Icc (-(n : ℝ)) n, 2 ≤ θ.measure {x}} := by
  ext θ
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, x, abs_le.mp hn.le, hx⟩
  · intro h
    obtain ⟨n, x, _, hx⟩ := mem_iUnion.mp h
    exact ⟨x, hx⟩

theorem measurableSet_collision : MeasurableSet collision := by
  rw [collision_eq_iUnion_closed]
  exact MeasurableSet.iUnion fun _ => (isClosed_collision_in_compact isCompact_Icc).measurableSet

end

end CollisionNoncollision

end
