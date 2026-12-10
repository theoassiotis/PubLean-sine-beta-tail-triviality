module

public import CollisionNoncollision.ClosedLattice
public import Mathlib.Order.Interval.Set.Infinite
public import SineBetaDLR.VagueIntervalCount

/-! Continuous representatives and form density for the actual local core.
This verifies the second quasi-regularity condition in Chen–Fukushima,
Definition 1.3.8, used at the start of §4 of Assiotis–Suzuki. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set SineBetaDLR.Configuration
open scoped Classical ENNReal Topology

noncomputable section

private theorem exists_empty_endpoints (θ : Configuration) (r : ℝ) (hr : 0 < r) :
    ∃ a b : ℝ, a < -r ∧ r < b ∧ θ.measure {a} = 0 ∧ θ.measure {b} = 0 := by
  let J := Icc (-r - 2) (r + 2)
  let ξ := θ.restrict J measurableSet_Icc
  have hξ := θ.restrict_fibre (s := J) measurableSet_Icc (Metric.isBounded_Icc _ _)
  have hf := ξ.finite_support_of_inside measurableSet_Icc hξ.1 hξ.2
  have hasEmpty {d e : ℝ} (hde : d < e) (hsub : Ioo d e ⊆ J) :
      ∃ a ∈ Ioo d e, θ.measure {a} = 0 := by
    obtain ⟨a, ha, has⟩ := (Set.Ioo_infinite hde).exists_notMem_finset hf.toFinset
    have ha' : a ∉ ξ.measure.support := fun h => has (hf.mem_toFinset.mpr h)
    have hnull := measure_mono_null (singleton_subset_iff.mpr ha')
      (Measure.measure_compl_support (μ := ξ.measure))
    change θ.measure.restrict J {a} = 0 at hnull
    refine ⟨a, ha, ?_⟩
    rwa [Measure.restrict_apply (measurableSet_singleton a),
      inter_eq_left.mpr (singleton_subset_iff.mpr (hsub ha))] at hnull
  obtain ⟨a, ha, hza⟩ := hasEmpty (d := -r - 2) (e := -r - 1) (by linarith)
    (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
  obtain ⟨b, hb, hzb⟩ := hasEmpty (d := r + 1) (e := r + 2) (by linarith)
    (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
  exact ⟨a, b, by linarith [ha.2], by linarith [hb.1], hza, hzb⟩

private theorem continuousOn_fibre_localSmooth {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    (a b : ℝ) (n : ℕ) : Continuous (fun γ : fibre (Icc a b) n => f γ.val) := by
  apply (isQuotientMap_fibreTuple measurableSet_Icc isCompact_Icc n).continuous_iff.mpr
  let R := |a| + |b| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let z : Configuration := ofTuple (fun i : Fin 0 => Fin.elim0 i)
  have hz : (exterior R z).measure = 0 := by
    change (z.measure).restrict (window R)ᶜ = 0
    simp [z, ofTuple]
  have hE (x : Tuple n) : sectorRep R z f x = f (ofTuple x) := by
    unfold sectorRep
    congr 1
    apply ext_measure
    change (exterior R z).measure + (ofTuple x).measure = (ofTuple x).measure
    rw [hz, zero_add]
  have hC : ContinuousOn (fun x : Tuple n => f (ofTuple x)) (windowTuples R n) :=
    (hf.2.2 R hR z n).continuousOn.congr (fun x _ => (hE x).symm)
  let coeTuple (x : Fin n → Icc a b) : Tuple n := fun i => x i
  have hc : Continuous coeTuple :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hsub : MapsTo coeTuple univ (windowTuples R n) := by
    intro x _ i _
    have hl := (x i).2.1
    have hu := (x i).2.2
    change -R < ((x i : Icc a b) : ℝ) ∧ ((x i : Icc a b) : ℝ) < R
    dsimp [R]
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  exact continuousOn_univ.mp (hC.comp hc.continuousOn hsub)

/-- Smoothness in every labelled window and locality together imply vague
continuity, including at configurations with coincident particle labels. -/
theorem IsLocalSmooth.continuous {f : Configuration → ℝ} (hf : IsLocalSmooth f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  obtain ⟨r, hr, hloc⟩ := hf.1
  obtain ⟨a, b, ha, hb, hza, hzb⟩ := exists_empty_endpoints θ r hr
  let J := Icc a b
  have hsub : window r ⊆ J := fun x hx => ⟨(ha.trans hx.1).le, (hx.2.trans hb).le⟩
  let restrictJ (γ : Configuration) := γ.restrict J measurableSet_Icc
  have hEq (γ : Configuration) : f (restrictJ γ) = f γ := by
    apply eq_of_interior_eq hloc
    apply ext_measure
    change (γ.measure.restrict J).restrict (window r) = γ.measure.restrict (window r)
    rw [Measure.restrict_restrict (measurableSet_window r), inter_eq_left.mpr hsub]
  let n := θ.count J
  have hlim : Tendsto restrictJ (𝓝 θ) (𝓝 (restrictJ θ)) :=
    tendsto_restrict_Icc tendsto_id hza hzb
  have he : ∀ᶠ γ in 𝓝 θ, γ.count J = n :=
    eventually_count_Icc_eq tendsto_id hza hzb
  have hfibre (γ : Configuration) (hg : γ.count J = n) : restrictJ γ ∈ fibre J n := by
    simpa only [restrictJ, ← hg] using γ.restrict_fibre (s := J) measurableSet_Icc (Metric.isBounded_Icc _ _)
  let θJ : fibre J n := ⟨restrictJ θ, hfibre θ rfl⟩
  let G (γ : Configuration) : fibre J n :=
    if h : γ.count J = n then ⟨restrictJ γ, hfibre γ h⟩ else θJ
  have hG : Tendsto G (𝓝 θ) (𝓝 θJ) := by
    apply tendsto_subtype_rng.mpr
    exact hlim.congr' (he.mono fun γ hγ => by simp [G, hγ])
  have hfc := (continuousOn_fibre_localSmooth hf a b n).continuousAt.tendsto.comp hG
  change Tendsto (fun γ => f (G γ).val) (𝓝 θ) (𝓝 (f (restrictJ θ))) at hfc
  rw [hEq θ] at hfc
  exact hfc.congr' (he.mono fun γ hγ => by simpa [G, hγ] using hEq γ)

                                                                         
                                                                                  
theorem formDense_core {μ : Law} (hcl : Closable μ) : FormDense μ {f | IsCore μ f} := by
  intro f hf ε hε
  obtain ⟨e, hLp, _, u, huf, hu, _⟩ := hf
  have hε3 : 0 < ε / 3 := ENNReal.div_pos_iff.mpr ⟨ne_of_gt hε, by norm_num⟩
  obtain ⟨N, hN⟩ := hu (ε / 3) hε3
  have hsmall : ∀ᶠ n in atTop, l2DistanceSq μ (u n).val f < ε / 3 :=
    huf.eventually (gt_mem_nhds hε3)
  obtain ⟨n, hn, hLn⟩ := ((eventually_ge_atTop N).and hsmall).exists
  let g := (u n).val
  let v := fun m => coreDifference μ u (fun _ => u n) m
  have hc : EnergyCauchy μ (fun _ => u n) := by
    intro δ hδ
    refine ⟨0, fun _ _ _ _ => ?_⟩
    change preEnergy μ ((u n).val - (u n).val) < δ
    rwa [sub_self, preEnergy_zero]
  have hv : EnergyCauchy μ v := hu.sub hc
  have hvg : ApproximatesL2 μ v (f - g) := by
    have heq (m : ℕ) : l2DistanceSq μ (v m).val (f - g) = l2DistanceSq μ (u m).val f := by
      unfold l2DistanceSq
      congr 2
      funext θ
      change (u m).val θ - g θ - (f θ - g θ) = (u m).val θ - f θ
      ring
    simpa only [ApproximatesL2, heq] using huf
  obtain ⟨d, hd, hlim⟩ := hv.exists_finite_energy_limit
  have hdom : HasClosedEnergy μ (f - g) d := ⟨hLp.sub (u n).property.2.1, hd, v, hvg, hv, hlim⟩
  have hEd : d ≤ ε / 3 :=
    le_of_tendsto hlim ((eventually_ge_atTop N).mono fun m hm => (hN m n hm hn).le)
  have hLd : l2DistanceSq μ (f - g) 0 < ε / 3 := by
    unfold l2DistanceSq at hLn ⊢
    simp only [Pi.zero_apply]
    have hneg : (fun θ => (f - g) θ - 0) = -(fun θ => (u n).val θ - f θ) := by
      funext θ
      change f θ - g θ - 0 = -(g θ - f θ)
      ring
    rw [hneg, eLpNorm_neg]
    exact hLn
  refine ⟨g, (u n).property, ⟨_, hasClosedEnergy_of_isCore (u n).property⟩, ?_⟩
  rw [formNormSq, closedEnergy_eq_of_hasClosedEnergy hcl hdom]
  calc
    _ < d + ε / 3 := ENNReal.add_lt_add_left hd.ne hLd
    _ ≤ ε / 3 + ε / 3 := add_le_add hEd le_rfl
    _ = 2 * (ε / 3) := (two_mul _).symm
    _ ≤ 3 * (ε / 3) := mul_le_mul' (by norm_num) le_rfl
    _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

private theorem isNest_const_univ (μ : Law) : IsNest μ (fun _ => univ) := by
  refine ⟨monotone_const, fun _ => isClosed_univ, ?_⟩
  intro f hf ε hε
  refine ⟨f, ⟨0, by simp⟩, hf, ?_⟩
  rw [sub_self]
  have hzero : closedEnergy μ 0 = 0 := closedEnergy_const μ 0
  simpa [formNormSq, l2DistanceSq, hzero] using hε

theorem quasiContinuous_of_continuous {μ : Law} {f : Configuration → ℝ} (hf : Continuous f) :
    QuasiContinuous μ f :=
  ⟨fun _ => univ, isNest_const_univ μ, fun _ => hf.continuousOn⟩

/-- Continuous functions in the core supply a form-dense set of
quasi-continuous representatives. -/
theorem formDense_hasQuasiContinuousVersion {μ : Law} (hcl : Closable μ) :
    FormDense μ {f | HasQuasiContinuousVersion μ f} := by
  intro f hf ε hε
  obtain ⟨g, hg, hgd, hcost⟩ := formDense_core hcl f hf ε hε
  exact ⟨g, ⟨g, EventuallyEq.rfl, quasiContinuous_of_continuous hg.1.continuous⟩, hgd, hcost⟩

end

end CollisionNoncollision

end
