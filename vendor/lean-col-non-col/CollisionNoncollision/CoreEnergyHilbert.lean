module

public import CollisionNoncollision.ClosedEnergyAlgebra
public import CollisionNoncollision.ResolventGraph
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Completion

                                                                       
                                                                       
                                                                                

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

                                                                               
def coreEnergySubmodule (μ : Law) : Submodule ℝ (Configuration → ℝ) where
  carrier := {f | IsCore μ f}
  zero_mem' := isCore_zero μ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

                                                                        
                                                      
def EnergyCore (μ : Law) : Type := coreEnergySubmodule μ

instance (μ : Law) : AddCommGroup (EnergyCore μ) :=
  inferInstanceAs (AddCommGroup (coreEnergySubmodule μ))
instance (μ : Law) : Module ℝ (EnergyCore μ) :=
  inferInstanceAs (Module ℝ (coreEnergySubmodule μ))

namespace EnergyCore

@[simp] theorem coe_add {μ : Law} (f g : EnergyCore μ) :
    (f + g).val = f.val + g.val := rfl

@[simp] theorem coe_sub {μ : Law} (f g : EnergyCore μ) :
    (f - g).val = f.val - g.val := rfl

@[simp] theorem coe_smul {μ : Law} (c : ℝ) (f : EnergyCore μ) :
    (c • f).val = c • f.val := rfl

def ofCore {μ : Law} (f : Core μ) : EnergyCore μ := f

@[simp] theorem coe_ofCore {μ : Law} (f : Core μ) : (ofCore f).val = f.val := rfl

def toCore {μ : Law} (f : EnergyCore μ) : Core μ := f

def energy {μ : Law} (f : EnergyCore μ) : ℝ := (preEnergy μ f.val).toReal

theorem energy_nonneg {μ : Law} (f : EnergyCore μ) : 0 ≤ f.energy := ENNReal.toReal_nonneg

theorem energy_young {μ : Law} (f g : EnergyCore μ) {t : ℝ} (ht : 0 < t) :
    (f + g).energy ≤ (1 + t) * f.energy + (1 + 1 / t) * g.energy := by
  have hb := preEnergy_add_young μ f.property.1 g.property.1 ht
  have hfin : ENNReal.ofReal (1 + t) * preEnergy μ f.val +
      ENNReal.ofReal (1 + 1 / t) * preEnergy μ g.val ≠ ⊤ := by
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.property.2.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top g.property.2.2⟩).ne
  have hh := ENNReal.toReal_mono hfin hb
  simpa only [energy, coe_add, coe_sub, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.property.2.2.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g.property.2.2.ne), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + t),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + 1 / t)] using hh

theorem energy_smul {μ : Law} (c : ℝ) (f : EnergyCore μ) :
    (c • f).energy = c ^ 2 * f.energy := by
  change (preEnergy μ (c • f.val)).toReal = _
  rw [preEnergy_smul μ f.property.1 c, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c)]
  rfl

theorem energy_parallelogram {μ : Law} (f g : EnergyCore μ) :
    (f + g).energy + (f - g).energy = 2 * (f.energy + g.energy) := by
  have hh := congrArg ENNReal.toReal (preEnergy_parallelogram μ f.property.1 g.property.1)
  rw [ENNReal.toReal_add (f.property.add g.property).2.2.ne (f.property.sub g.property).2.2.ne,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) f.property.2.2.ne)
      (ENNReal.mul_ne_top (by norm_num) g.property.2.2.ne)] at hh
  simpa only [energy, coe_add, coe_sub, ENNReal.toReal_mul, ENNReal.toReal_ofNat, mul_add] using hh

private theorem sqrt_triangle_of_young {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (_hC : 0 ≤ C) (hy : ∀ t : ℝ, 0 < t → C ≤ (1 + t) * A + (1 + 1 / t) * B) :
    Real.sqrt C ≤ Real.sqrt A + Real.sqrt B := by
  have hbound : C ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    by_cases hAz : A = 0
    · have hCB : C ≤ B := by
        have ht : Tendsto (fun t : ℝ => (1 + t) * B) (𝓝[>] 0) (𝓝 B) := by
          have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hi).mul_const B
        apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hh := hy (1 / t) (one_div_pos.mpr ht)
        simpa [hAz, one_div] using hh
      simpa [hAz, Real.sq_sqrt hB] using hCB
    · by_cases hBz : B = 0
      · have hCA : C ≤ A := by
          have ht : Tendsto (fun t : ℝ => (1 + t) * A) (𝓝[>] 0) (𝓝 A) := by
            have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hi).mul_const A
          apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
          filter_upwards [self_mem_nhdsWithin] with t ht
          simpa [hBz] using hy t ht
        simpa [hBz, Real.sq_sqrt hA] using hCA
      · have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 (lt_of_le_of_ne hA (Ne.symm hAz))
        have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 (lt_of_le_of_ne hB (Ne.symm hBz))
        have hh := hy (Real.sqrt B / Real.sqrt A) (by positivity)
        have heq : (1 + Real.sqrt B / Real.sqrt A) * A +
            (1 + 1 / (Real.sqrt B / Real.sqrt A)) * B = (Real.sqrt A + Real.sqrt B) ^ 2 := by
          have halg (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
              (1 + y / x) * x ^ 2 + (1 + 1 / (y / x)) * y ^ 2 = (x + y) ^ 2 := by
            field_simp
            ring
          simpa only [Real.sq_sqrt hA, Real.sq_sqrt hB] using
            halg (Real.sqrt A) (Real.sqrt B) hsA.ne' hsB.ne'

        exact hh.trans_eq heq
  exact (Real.sqrt_le_iff).2 ⟨by positivity, hbound⟩

theorem sqrt_energy_add_le {μ : Law} (f g : EnergyCore μ) :
    Real.sqrt (f + g).energy ≤ Real.sqrt f.energy + Real.sqrt g.energy :=
  sqrt_triangle_of_young f.energy_nonneg g.energy_nonneg (f + g).energy_nonneg
    (fun _ ht => f.energy_young g ht)

/-- The square root of the exact pre-energy is a real seminorm on the core. -/
def energySeminorm (μ : Law) : Seminorm ℝ (EnergyCore μ) :=
  Seminorm.of (fun f => Real.sqrt f.energy) sqrt_energy_add_le fun c f => by
    rw [energy_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

instance (μ : Law) : SeminormedAddCommGroup (EnergyCore μ) :=
  (energySeminorm μ).toAddGroupSeminorm.toSeminormedAddCommGroup

instance (μ : Law) : NormedSpace ℝ (EnergyCore μ) where
  norm_smul_le c f := (map_smul_eq_mul (energySeminorm μ) c f).le

@[simp] theorem norm_eq_sqrt_energy {μ : Law} (f : EnergyCore μ) :
    ‖f‖ = Real.sqrt f.energy := rfl

@[simp] theorem norm_sq_eq_energy {μ : Law} (f : EnergyCore μ) :
    ‖f‖ ^ 2 = f.energy := Real.sq_sqrt f.energy_nonneg

end EnergyCore

/-- Quotient of the common core by its actual energy-null seminorm. -/
abbrev EnergyQuotient (μ : Law) := SeparationQuotient (EnergyCore μ)

theorem energyQuotient_parallelogram (μ : Law) (x y : EnergyQuotient μ) :
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨g, rfl⟩ := SeparationQuotient.surjective_mk y
  simp only [← SeparationQuotient.mk_add, ← SeparationQuotient.mk_sub,
    SeparationQuotient.norm_mk, ← pow_two, EnergyCore.norm_sq_eq_energy]
  exact EnergyCore.energy_parallelogram f g

instance (μ : Law) : InnerProductSpace ℝ (EnergyQuotient μ) :=
  InnerProductSpace.ofNorm ℝ (energyQuotient_parallelogram μ)

/-- The canonical Hilbert completion of the exact core pre-energy. -/
abbrev EnergyHilbert (μ : Law) := UniformSpace.Completion (EnergyQuotient μ)

/-- Canonical linear energy embedding; its kernel consists exactly of
energy-null common-core functions. It is not an embedding of pointwise functions. -/
def coreToEnergyHilbert (μ : Law) : EnergyCore μ →L[ℝ] EnergyHilbert μ :=
  UniformSpace.Completion.toComplL.comp (SeparationQuotient.mkCLM ℝ (EnergyCore μ))

@[simp] theorem norm_coreToEnergyHilbert_sq (μ : Law) (f : EnergyCore μ) :
    ‖coreToEnergyHilbert μ f‖ ^ 2 = (preEnergy μ f.val).toReal := by
  change ‖((SeparationQuotient.mk f : EnergyQuotient μ) : EnergyHilbert μ)‖ ^ 2 = _
  rw [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk, EnergyCore.norm_sq_eq_energy]
  rfl

@[simp] theorem ofReal_norm_coreToEnergyHilbert_sq (μ : Law) (f : EnergyCore μ) :
    ENNReal.ofReal (‖coreToEnergyHilbert μ f‖ ^ 2) = preEnergy μ f.val := by
  rw [norm_coreToEnergyHilbert_sq, ENNReal.ofReal_toReal f.property.2.2.ne]

/-- Energy differences are exactly squared Hilbert distances. -/
theorem norm_coreToEnergyHilbert_sub_sq (μ : Law) (f g : EnergyCore μ) :
    ‖coreToEnergyHilbert μ f - coreToEnergyHilbert μ g‖ ^ 2 =
      (preEnergy μ (f.val - g.val)).toReal := by
  rw [← map_sub, norm_coreToEnergyHilbert_sq, EnergyCore.coe_sub]



                                                                              
                                                       
def coreToL2 (μ : Law) : EnergyCore μ →ₗ[ℝ] Lp ℝ 2 (μ : Measure Configuration) where
  toFun f := f.property.2.1.toLp f.val
  map_add' f g := by
    simpa only [EnergyCore.coe_add] using f.property.2.1.toLp_add g.property.2.1
  map_smul' c f := by
    simpa only [EnergyCore.coe_smul, RingHom.id_apply] using f.property.2.1.toLp_const_smul c

/-- The exact common core and its canonical abstract energy vector form a
linear graph in the product of the configuration and energy Hilbert spaces. -/
def coreEnergyHilbertGraph (μ : Law) :
    Submodule ℝ (Lp ℝ 2 (μ : Measure Configuration) × EnergyHilbert μ) :=
  LinearMap.range ((coreToL2 μ).prod (coreToEnergyHilbert μ).toLinearMap)

/-- Closure of the exact common-core graph. -/
def closedEnergyHilbertGraph (μ : Law) :
    Submodule ℝ (Lp ℝ 2 (μ : Measure Configuration) × EnergyHilbert μ) :=
  (coreEnergyHilbertGraph μ).topologicalClosure

theorem isClosed_closedEnergyHilbertGraph (μ : Law) :
    IsClosed (↑(closedEnergyHilbertGraph μ) : Set (Lp ℝ 2 (μ : Measure Configuration) × EnergyHilbert μ)) :=
  (coreEnergyHilbertGraph μ).isClosed_topologicalClosure

                                                                         
theorem mem_closedEnergyHilbertGraph_iff {μ : Law}
    {f : Lp ℝ 2 (μ : Measure Configuration)} {v : EnergyHilbert μ} :
    (f, v) ∈ closedEnergyHilbertGraph μ ↔ ∃ u : ℕ → EnergyCore μ,
      Tendsto (fun j => coreToL2 μ (u j)) atTop (𝓝 f) ∧
      Tendsto (fun j => coreToEnergyHilbert μ (u j)) atTop (𝓝 v) := by
  change (f, v) ∈ closure (Set.range (fun u : EnergyCore μ =>
    (coreToL2 μ u, coreToEnergyHilbert μ u))) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨z, hz, hT⟩
    choose u hu using hz
    refine ⟨u, ?_, ?_⟩
    · simpa only [Function.comp_def, ← hu] using (continuous_fst.tendsto (f, v)).comp hT
    · simpa only [Function.comp_def, ← hu] using (continuous_snd.tendsto (f, v)).comp hT
  · rintro ⟨u, hf, hv⟩
    exact ⟨fun j => (coreToL2 μ (u j), coreToEnergyHilbert μ (u j)),
      fun j => mem_range_self (u j), hf.prodMk_nhds hv⟩

/-- The exact pre-energy difference equals squared Hilbert extended distance. -/
theorem edist_coreToEnergyHilbert_sq (μ : Law) (f g : EnergyCore μ) :
    edist (coreToEnergyHilbert μ f) (coreToEnergyHilbert μ g) ^ (2 : ℕ) =
      preEnergy μ (f.val - g.val) := by
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← map_sub,
    ofReal_norm_coreToEnergyHilbert_sq, EnergyCore.coe_sub]

/-- Energy-Cauchy common-core sequences converge in the canonical energy Hilbert space. -/
theorem exists_coreToEnergyHilbert_limit {μ : Law} (u : ℕ → Core μ) (hu : EnergyCauchy μ u) :
    ∃ v : EnergyHilbert μ, Tendsto (fun j => coreToEnergyHilbert μ (EnergyCore.ofCore (u j)))
      atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply EMetric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε ^ (2 : ℕ))
    (pos_iff_ne_zero.mpr (ENNReal.pow_ne_zero hε.ne' 2))
  refine ⟨N, fun j hj k hk => ?_⟩
  apply (ENNReal.rpow_lt_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, edist_coreToEnergyHilbert_sq]
  exact hN j k hj hk

                                                                             
                                        
theorem energyCauchy_of_coreToEnergyHilbert_tendsto {μ : Law} (u : ℕ → EnergyCore μ)
    {v : EnergyHilbert μ} (hv : Tendsto (fun j => coreToEnergyHilbert μ (u j)) atTop (𝓝 v)) :
    EnergyCauchy μ (fun j => (u j).toCore) := by
  intro ε hε
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hv.cauchySeq (min ε 1) (lt_min hε zero_lt_one)
  refine ⟨N, fun j k hj hk => ?_⟩
  have hd := hN j hj k hk
  have hd1 : edist (coreToEnergyHilbert μ (u j)) (coreToEnergyHilbert μ (u k)) ≤ 1 :=
    hd.le.trans (min_le_right _ _)
  change preEnergy μ ((u j).val - (u k).val) < ε
  rw [← edist_coreToEnergyHilbert_sq]
  calc
    _ ≤ edist (coreToEnergyHilbert μ (u j)) (coreToEnergyHilbert μ (u k)) := by
      rw [pow_two]
      exact (mul_le_mul_right hd1 _).trans_eq (mul_one _)
    _ < ε := hd.trans_le (min_le_left _ _)

private theorem edist_toL2_sq {μ : Law} (f : EnergyCore μ) {g : Configuration → ℝ}
    (hg : MemLp g 2 (μ : Measure Configuration)) :
    edist (coreToL2 μ f) (hg.toLp g) ^ (2 : ℕ) = l2DistanceSq μ f.val g := by
  change edist (f.property.2.1.toLp f.val) (hg.toLp g) ^ (2 : ℕ) = _
  rw [Lp.edist_toLp_toLp]
  rfl

private theorem pow_two_rpow_half (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

                                                                                  
theorem approximatesL2_iff_coreToL2_tendsto {μ : Law} (u : ℕ → EnergyCore μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration)) :
    ApproximatesL2 μ (fun j => (u j).toCore) f ↔
      Tendsto (fun j => coreToL2 μ (u j)) atTop (𝓝 (hf.toLp f)) := by
  constructor
  · intro hu
    apply tendsto_iff_edist_tendsto_0.mpr
    have ht := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hu
    have heq (j : ℕ) : (l2DistanceSq μ (u j).val f) ^ (1 / 2 : ℝ) =
        edist (coreToL2 μ (u j)) (hf.toLp f) := by
      rw [← edist_toL2_sq (u j) hf, pow_two_rpow_half]
    simpa only [Function.comp_def, EnergyCore.toCore, heq, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using ht
  · intro hu
    have ht := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
      (tendsto_iff_edist_tendsto_0.mp hu)
    simpa only [Function.comp_def, ENNReal.rpow_two, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      edist_toL2_sq, ApproximatesL2, EnergyCore.toCore] using ht

                                                                       
                                                                               
theorem hasClosedEnergy_iff_closedEnergyHilbertGraph {μ : Law}
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration)) {e : ℝ≥0∞} :
    HasClosedEnergy μ f e ↔ ∃ v : EnergyHilbert μ,
      (hf.toLp f, v) ∈ closedEnergyHilbertGraph μ ∧ e = ENNReal.ofReal (‖v‖ ^ 2) := by
  constructor
  · rintro ⟨_, _, u, huf, hu, hE⟩
    obtain ⟨v, hv⟩ := exists_coreToEnergyHilbert_limit u hu
    let w : ℕ → EnergyCore μ := fun j => EnergyCore.ofCore (u j)
    have hwf := (approximatesL2_iff_coreToL2_tendsto w hf).mp huf
    have hnorm := ENNReal.tendsto_ofReal ((hv.norm).pow (2 : ℕ))
    have hnorm' : Tendsto (fun j => preEnergy μ (u j).val) atTop (𝓝 (ENNReal.ofReal (‖v‖ ^ 2))) := by
      simpa only [ofReal_norm_coreToEnergyHilbert_sq, EnergyCore.coe_ofCore] using hnorm
    exact ⟨v, mem_closedEnergyHilbertGraph_iff.mpr ⟨w, hwf, hv⟩,
      tendsto_nhds_unique hE hnorm'⟩
  · rintro ⟨v, hGraph, rfl⟩
    obtain ⟨u, huf, hv⟩ := mem_closedEnergyHilbertGraph_iff.mp hGraph
    refine ⟨hf, ENNReal.ofReal_lt_top, (fun j => (u j).toCore),
      (approximatesL2_iff_coreToL2_tendsto u hf).mpr huf,
      energyCauchy_of_coreToEnergyHilbert_tendsto u hv, ?_⟩
    simpa only [ofReal_norm_coreToEnergyHilbert_sq, EnergyCore.toCore] using
      ENNReal.tendsto_ofReal ((hv.norm).pow (2 : ℕ))


/-- A graph element gives the actual closed energy of every supplied representative. -/
theorem closedEnergy_eq_energyHilbert_norm {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    {v : EnergyHilbert μ} (hGraph : (hf.toLp f, v) ∈ closedEnergyHilbertGraph μ) :
    closedEnergy μ f = ENNReal.ofReal (‖v‖ ^ 2) :=
  closedEnergy_eq_of_hasClosedEnergy hclos
    ((hasClosedEnergy_iff_closedEnergyHilbertGraph hf).mpr ⟨v, hGraph, rfl⟩)

                                                                             
theorem energyBilinear_eq_energyHilbert_inner {μ : Law} (hclos : Closable μ)
    {f g : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    (hg : MemLp g 2 (μ : Measure Configuration)) {v w : EnergyHilbert μ}
    (hF : (hf.toLp f, v) ∈ closedEnergyHilbertGraph μ)
    (hG : (hg.toLp g, w) ∈ closedEnergyHilbertGraph μ) :
    energyBilinear μ f g = inner ℝ v w := by
  have hAdd : ((hf.add hg).toLp (f + g), v + w) ∈ closedEnergyHilbertGraph μ := by
    rw [hf.toLp_add hg]
    exact (closedEnergyHilbertGraph μ).add_mem hF hG
  have hSub : ((hf.sub hg).toLp (f - g), v - w) ∈ closedEnergyHilbertGraph μ := by
    rw [hf.toLp_sub hg]
    exact (closedEnergyHilbertGraph μ).sub_mem hF hG
  rw [energyBilinear, closedEnergy_eq_energyHilbert_norm hclos (hf.add hg) hAdd,
    closedEnergy_eq_energyHilbert_norm hclos (hf.sub hg) hSub,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm w v]
  ring

/-- Actual real-function representatives have the usual integral `L²` pairing. -/
theorem inner_toLp_eq_integral_mul {μ : Law} {f g : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) (hg : MemLp g 2 (μ : Measure Configuration)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ θ, f θ * g θ ∂(μ : Measure Configuration) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with θ hθf hθg
  rw [hθf, hθg]
  simp [inner, mul_comm]

                                                                           
                                                                       
                                                                       
                                                                           
theorem exists_closedForm_variational_resolvent {μ : Law} (hclos : Closable μ)
    {a : ℝ} (ha : 0 < a) (f : Configuration → ℝ)
    (hf : MemLp f 2 (μ : Measure Configuration)) :
    ∃ u : Configuration → ℝ, Measurable u ∧ ClosedDomain μ u ∧
      ∀ v : Configuration → ℝ, ClosedDomain μ v →
        energyBilinear μ u v + a * (∫ θ, u θ * v θ ∂(μ : Measure Configuration)) =
          ∫ θ, f θ * v θ ∂(μ : Measure Configuration) := by
  obtain ⟨u, d, hud, heq⟩ := exists_closedGraph_variational (closedEnergyHilbertGraph μ)
    (isClosed_closedEnergyHilbertGraph μ) ha zero_lt_one (hf.toLp f)
  have huLp := Lp.memLp u
  have huGraph : (huLp.toLp (u : Configuration → ℝ), d) ∈ closedEnergyHilbertGraph μ := by
    rwa [Lp.toLp_coeFn]
  have huClosed : ClosedDomain μ (u : Configuration → ℝ) :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph huLp).mpr ⟨d, huGraph, rfl⟩⟩
  refine ⟨u, (Lp.stronglyMeasurable u).measurable, huClosed, ?_⟩
  intro v hv
  obtain ⟨e, hve⟩ := hv
  have hvLp := hve.1
  obtain ⟨w, hvGraph, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hvLp).mp hve
  have hpair := energyBilinear_eq_energyHilbert_inner hclos huLp hvLp huGraph hvGraph
  have htest := heq (hvLp.toLp v) w hvGraph
  rw [one_mul] at htest
  rw [hpair]
  rw [← inner_toLp_eq_integral_mul huLp hvLp, Lp.toLp_coeFn,
    ← inner_toLp_eq_integral_mul hf hvLp]
  linarith only [htest]


private theorem ofReal_norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ENNReal.ofReal (‖x + y‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) := by
  have hnorm := norm_add_le x y
  have hreal : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
  apply (ENNReal.ofReal_le_ofReal hreal).trans_eq
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

                                                                           
theorem ClosedDomain.add {μ : Law} {f g : Configuration → ℝ}
    (hf : ClosedDomain μ f) (hg : ClosedDomain μ g) : ClosedDomain μ (f + g) := by
  obtain ⟨e, hfe⟩ := hf
  obtain ⟨e', hge⟩ := hg
  obtain ⟨v, hF, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hfe.1).mp hfe
  obtain ⟨w, hG, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hge.1).mp hge
  have hGraph : ((hfe.1.add hge.1).toLp (f + g), v + w) ∈ closedEnergyHilbertGraph μ := by
    rw [hfe.1.toLp_add hge.1]
    exact (closedEnergyHilbertGraph μ).add_mem hF hG
  exact ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (hfe.1.add hge.1)).mpr
    ⟨v + w, hGraph, rfl⟩⟩

                                                                                  
theorem ClosedDomain.sub {μ : Law} {f g : Configuration → ℝ}
    (hf : ClosedDomain μ f) (hg : ClosedDomain μ g) : ClosedDomain μ (f - g) := by
  obtain ⟨e, hfe⟩ := hf
  obtain ⟨e', hge⟩ := hg
  obtain ⟨v, hF, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hfe.1).mp hfe
  obtain ⟨w, hG, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hge.1).mp hge
  have hGraph : ((hfe.1.sub hge.1).toLp (f - g), v - w) ∈ closedEnergyHilbertGraph μ := by
    rw [hfe.1.toLp_sub hge.1]
    exact (closedEnergyHilbertGraph μ).sub_mem hF hG
  exact ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (hfe.1.sub hge.1)).mpr
    ⟨v - w, hGraph, rfl⟩⟩

/-- The sum of two supplied witnesses has an actual finite-energy witness
with the usual two-term bound, without requiring closability. -/
theorem HasClosedEnergy.add {μ : Law} {f g : Configuration → ℝ} {e₁ e₂ : ℝ≥0∞}
    (hf : HasClosedEnergy μ f e₁) (hg : HasClosedEnergy μ g e₂) :
    ∃ e, e ≤ 2 * e₁ + 2 * e₂ ∧ HasClosedEnergy μ (f + g) e := by
  obtain ⟨v, hF, he₁⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hf.1).mp hf
  obtain ⟨w, hG, he₂⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hg.1).mp hg
  have hGraph : ((hf.1.add hg.1).toLp (f + g), v + w) ∈ closedEnergyHilbertGraph μ := by
    rw [hf.1.toLp_add hg.1]
    exact (closedEnergyHilbertGraph μ).add_mem hF hG
  refine ⟨ENNReal.ofReal (‖v + w‖ ^ 2), ?_,
    (hasClosedEnergy_iff_closedEnergyHilbertGraph (hf.1.add hg.1)).mpr ⟨v + w, hGraph, rfl⟩⟩
  rw [he₁, he₂]
  exact ofReal_norm_add_sq_le v w

/-- Difference version of the two-term witness bound. -/
theorem HasClosedEnergy.sub {μ : Law} {f g : Configuration → ℝ} {e₁ e₂ : ℝ≥0∞}
    (hf : HasClosedEnergy μ f e₁) (hg : HasClosedEnergy μ g e₂) :
    ∃ e, e ≤ 2 * e₁ + 2 * e₂ ∧ HasClosedEnergy μ (f - g) e := by
  obtain ⟨v, hF, he₁⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hf.1).mp hf
  obtain ⟨w, hG, he₂⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hg.1).mp hg
  have hGraph : ((hf.1.sub hg.1).toLp (f - g), v - w) ∈ closedEnergyHilbertGraph μ := by
    rw [hf.1.toLp_sub hg.1]
    exact (closedEnergyHilbertGraph μ).sub_mem hF hG
  refine ⟨ENNReal.ofReal (‖v - w‖ ^ 2), ?_,
    (hasClosedEnergy_iff_closedEnergyHilbertGraph (hf.1.sub hg.1)).mpr ⟨v - w, hGraph, rfl⟩⟩
  rw [he₁, he₂]
  simpa only [← sub_eq_add_neg, norm_neg] using ofReal_norm_add_sq_le v (-w)

theorem l2DistanceSq_zero_eq_ofReal_norm {μ : Law} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) :
    l2DistanceSq μ f 0 = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
  rw [← Lp.edist_toLp_zero f hf, edist_dist, dist_zero_right,
    ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- Actual closed energies satisfy the two-term bound under explicit closability. -/
theorem closedEnergy_add_le {μ : Law} (hclos : Closable μ) {f g : Configuration → ℝ}
    (hf : ClosedDomain μ f) (hg : ClosedDomain μ g) :
    closedEnergy μ (f + g) ≤ 2 * closedEnergy μ f + 2 * closedEnergy μ g := by
  obtain ⟨e₁, hfe⟩ := hf
  obtain ⟨e₂, hge⟩ := hg
  obtain ⟨e, he, hsum⟩ := hfe.add hge
  rw [closedEnergy_eq_of_hasClosedEnergy hclos hsum,
    closedEnergy_eq_of_hasClosedEnergy hclos hfe, closedEnergy_eq_of_hasClosedEnergy hclos hge]
  exact he

                                                                       
                                                   
theorem formNormSq_add_le {μ : Law} (hclos : Closable μ) {f g : Configuration → ℝ}
    (hf : ClosedDomain μ f) (hg : ClosedDomain μ g) :
    formNormSq μ (f + g) ≤ 2 * formNormSq μ f + 2 * formNormSq μ g := by
  have hfLp := hf.choose_spec.1
  have hgLp := hg.choose_spec.1
  have hmass : l2DistanceSq μ (f + g) 0 ≤ 2 * l2DistanceSq μ f 0 + 2 * l2DistanceSq μ g 0 := by
    rw [l2DistanceSq_zero_eq_ofReal_norm (hfLp.add hgLp),
      l2DistanceSq_zero_eq_ofReal_norm hfLp, l2DistanceSq_zero_eq_ofReal_norm hgLp, hfLp.toLp_add hgLp]
    exact ofReal_norm_add_sq_le _ _
  unfold formNormSq
  exact (add_le_add (closedEnergy_add_le hclos hf hg) hmass).trans_eq (by ring)

end
end CollisionNoncollision
