module

public import CollisionNoncollision.CoreEnergyHilbert
public import CollisionNoncollision.L2CoreDensity
public import Mathlib.Analysis.InnerProductSpace.Positive

                                                                                

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

def VariationalGraphSolution (μ : Law) (a : ℝ) (g : ConfigurationL2 μ)
    (p : ConfigurationL2 μ × EnergyHilbert μ) : Prop :=
  p ∈ closedEnergyHilbertGraph μ ∧
  ∀ q : ConfigurationL2 μ × EnergyHilbert μ, q ∈ closedEnergyHilbertGraph μ →
    a * ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ = ⟪g, q.1⟫

theorem exists_variationalGraphSolution (μ : Law) {a : ℝ} (ha : 0 < a)
    (g : ConfigurationL2 μ) : ∃ p, VariationalGraphSolution μ a g p := by
  obtain ⟨u, w, hm, he⟩ := exists_closedGraph_variational (closedEnergyHilbertGraph μ)
    (isClosed_closedEnergyHilbertGraph μ) ha zero_lt_one g
  exact ⟨(u, w), hm, fun q hq => by simpa only [one_mul] using he q.1 q.2 hq⟩

def resolventPair (μ : Law) {a : ℝ} (ha : 0 < a) (g : ConfigurationL2 μ) :
    ConfigurationL2 μ × EnergyHilbert μ :=
  (exists_variationalGraphSolution μ ha g).choose

private theorem resolventPair_spec (μ : Law) {a : ℝ} (ha : 0 < a) (g : ConfigurationL2 μ) :
    VariationalGraphSolution μ a g (resolventPair μ ha g) :=
  (exists_variationalGraphSolution μ ha g).choose_spec

private theorem eq_resolventPair {μ : Law} {a : ℝ} (ha : 0 < a)
    {g : ConfigurationL2 μ} {p : ConfigurationL2 μ × EnergyHilbert μ}
    (hp : VariationalGraphSolution μ a g p) : p = resolventPair μ ha g := by
  have hq := resolventPair_spec μ ha g
  exact closedGraph_variational_unique (closedEnergyHilbertGraph μ) ha zero_lt_one
    (f₁ := p.1) (v₁ := p.2) (f₂ := (resolventPair μ ha g).1) (v₂ := (resolventPair μ ha g).2) hp.1 hq.1
    (fun u v h => by simpa only [one_mul] using hp.2 (u, v) h)
    (fun u v h => by simpa only [one_mul] using hq.2 (u, v) h)

private theorem resolventPair_norm_fst_le (μ : Law) {a : ℝ} (ha : 0 < a) (g : ConfigurationL2 μ) :
    ‖(resolventPair μ ha g).1‖ ≤ ‖g‖ / a := by
  let p := resolventPair μ ha g
  have hp := resolventPair_spec μ ha g
  have hyy := hp.2 p hp.1
  change a * ⟪p.1, p.1⟫ + ⟪p.2, p.2⟫ = ⟪g, p.1⟫ at hyy
  rw [real_inner_self_eq_norm_sq] at hyy
  have hm : a * ‖p.1‖ ^ 2 ≤ ‖g‖ * ‖p.1‖ :=
    (le_add_of_nonneg_right (real_inner_self_nonneg (x := p.2))).trans (hyy.trans_le (real_inner_le_norm _ _))
  rcases eq_or_lt_of_le (norm_nonneg p.1) with hz | hz
  · rw [← hz]
    exact div_nonneg (norm_nonneg _) ha.le
  · apply (le_div_iff₀ ha).mpr
    rw [pow_two, ← mul_assoc] at hm
    simpa only [mul_comm] using le_of_mul_le_mul_right hm hz

/-- The variational resolvent of the original energy, as a bounded linear operator on L². -/
def formResolvent (μ : Law) {a : ℝ} (ha : 0 < a) :
    ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ := by
  let P := fun g => resolventPair μ ha g
  let L : ConfigurationL2 μ →ₗ[ℝ] ConfigurationL2 μ :=
    { toFun := fun g => (P g).1
      map_add' := by
        intro f g
        have h := eq_resolventPair ha (g := f + g) (p := P f + P g) (by
          have hf := resolventPair_spec μ ha f
          have hg := resolventPair_spec μ ha g
          refine ⟨(closedEnergyHilbertGraph μ).add_mem hf.1 hg.1, fun q hq => ?_⟩
          have he₁ := hf.2 q hq
          have he₂ := hg.2 q hq
          change a * ⟪(P f).1 + (P g).1, q.1⟫ + ⟪(P f).2 + (P g).2, q.2⟫ =
            ⟪f + g, q.1⟫
          simp only [inner_add_left]
          linarith only [he₁, he₂])
        exact congrArg Prod.fst h.symm
      map_smul' := by
        intro c g
        have h := eq_resolventPair ha (g := c • g) (p := c • P g) (by
          have hg := resolventPair_spec μ ha g
          refine ⟨(closedEnergyHilbertGraph μ).smul_mem c hg.1, fun q hq => ?_⟩
          have he := hg.2 q hq
          change a * ⟪c • (P g).1, q.1⟫ + ⟪c • (P g).2, q.2⟫ = ⟪c • g, q.1⟫
          have hV : ⟪c • (P g).2, q.2⟫ = c * ⟪(P g).2, q.2⟫ :=
            real_inner_smul_left (F := EnergyHilbert μ) (P g).2 q.2 c
          rw [hV, real_inner_smul_left, real_inner_smul_left]
          rw [show a * (c * ⟪(P g).1, q.1⟫) + c * ⟪(P g).2, q.2⟫ =
            c * (a * ⟪(P g).1, q.1⟫ + ⟪(P g).2, q.2⟫) by ring]
          rw [he])
        exact congrArg Prod.fst h.symm }
  exact L.mkContinuous a⁻¹ fun g => by
    change ‖(P g).1‖ ≤ a⁻¹ * ‖g‖
    simpa only [div_eq_mul_inv, mul_comm] using resolventPair_norm_fst_le μ ha g

private theorem formResolvent_apply (μ : Law) {a : ℝ} (ha : 0 < a) (g : ConfigurationL2 μ) :
    formResolvent μ ha g = (resolventPair μ ha g).1 := rfl

theorem formResolvent_norm_le (μ : Law) {a : ℝ} (ha : 0 < a) :
    ‖formResolvent μ ha‖ ≤ a⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
  intro g
  rw [formResolvent_apply]
  simpa only [div_eq_mul_inv, mul_comm] using resolventPair_norm_fst_le μ ha g

theorem formResolvent_variational (μ : Law) {a : ℝ} (ha : 0 < a) (g : ConfigurationL2 μ) :
    ∃ w : EnergyHilbert μ, (formResolvent μ ha g, w) ∈ closedEnergyHilbertGraph μ ∧
      ∀ u v, (u, v) ∈ closedEnergyHilbertGraph μ →
        a * ⟪formResolvent μ ha g, u⟫ + ⟪w, v⟫ = ⟪g, u⟫ := by
  have h := resolventPair_spec μ ha g
  exact ⟨(resolventPair μ ha g).2, h.1, fun u v hv => h.2 (u, v) hv⟩

theorem formResolvent_isSymmetric (μ : Law) {a : ℝ} (ha : 0 < a) :
    (formResolvent μ ha).IsSymmetric := by
  intro f g
  have hf := resolventPair_spec μ ha f
  have hg := resolventPair_spec μ ha g
  have h₁ := hf.2 _ hg.1
  have h₂ := hg.2 _ hf.1
  let p := resolventPair μ ha f
  let q := resolventPair μ ha g
  change ⟪p.1, g⟫ = ⟪f, q.1⟫
  calc
    _ = ⟪g, p.1⟫ := real_inner_comm _ _
    _ = a * ⟪q.1, p.1⟫ + ⟪q.2, p.2⟫ := h₂.symm
    _ = a * ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ :=
      congrArg₂ (· + ·) (congrArg (a * ·) (real_inner_comm p.1 q.1))
        (real_inner_comm (F := EnergyHilbert μ) p.2 q.2)
    _ = _ := h₁

theorem formResolvent_isPositive (μ : Law) {a : ℝ} (ha : 0 < a) :
    (formResolvent μ ha).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨formResolvent_isSymmetric μ ha, fun g => ?_⟩
  have hg := resolventPair_spec μ ha g
  have he := hg.2 _ hg.1
  let p := resolventPair μ ha g
  change 0 ≤ ⟪p.1, g⟫
  calc
    0 ≤ a * ⟪p.1, p.1⟫ + ⟪p.2, p.2⟫ :=
      add_nonneg (mul_nonneg ha.le (real_inner_self_nonneg (x := p.1))) (real_inner_self_nonneg (x := p.2))
    _ = ⟪g, p.1⟫ := he
    _ = _ := real_inner_comm _ _

/-- The exact resolvent identity, with the right-hand side applied in L². -/
theorem formResolvent_sub_apply (μ : Law) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : ConfigurationL2 μ) :
    formResolvent μ ha g - formResolvent μ hb g =
      (b - a) • formResolvent μ ha (formResolvent μ hb g) := by
  let p := resolventPair μ ha g
  let q := resolventPair μ hb g
  have hp := resolventPair_spec μ ha g
  have hq := resolventPair_spec μ hb g
  have he := eq_resolventPair ha (g := (b - a) • q.1) (p := p - q)
    ⟨(closedEnergyHilbertGraph μ).sub_mem hp.1 hq.1, fun z hz => by
      have h₁ := hp.2 z hz
      have h₂ := hq.2 z hz
      change a * ⟪p.1 - q.1, z.1⟫ + ⟪p.2 - q.2, z.2⟫ = ⟪(b - a) • q.1, z.1⟫
      simp only [inner_sub_left, real_inner_smul_left]
      linarith only [h₁, h₂]⟩
  change p.1 - q.1 = _
  have hpq : p.1 - q.1 = formResolvent μ ha ((b - a) • q.1) := congrArg Prod.fst he
  rw [hpq, map_smul]
  rfl

                                                                       
                                                      
theorem toLp_eq_formResolvent_of_variational {μ : Law} (hcl : Closable μ)
    {a : ℝ} (ha : 0 < a) {f u : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration))
    (huLp : MemLp u 2 (μ : Measure Configuration)) (hu : ClosedDomain μ u)
    (heq : ∀ v, ClosedDomain μ v →
      energyBilinear μ u v + a * (∫ θ, u θ * v θ ∂(μ : Measure Configuration)) =
        ∫ θ, f θ * v θ ∂(μ : Measure Configuration)) :
    huLp.toLp u = formResolvent μ ha (hf.toLp f) := by
  obtain ⟨w, hw, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph huLp).mp hu.choose_spec
  change huLp.toLp u = (resolventPair μ ha (hf.toLp f)).1
  refine congrArg Prod.fst (eq_resolventPair ha (p := (huLp.toLp u, w)) ⟨hw, fun q hq => ?_⟩)
  let v := (q.1 : Configuration → ℝ)
  have hv := Lp.memLp q.1
  have hqp : (hv.toLp v, q.2) ∈ closedEnergyHilbertGraph μ := by
    rw [Lp.toLp_coeFn]
    exact hq
  have hd : ClosedDomain μ v := ⟨_,
    (hasClosedEnergy_iff_closedEnergyHilbertGraph hv).mpr ⟨q.2, hqp, rfl⟩⟩
  have hE := energyBilinear_eq_energyHilbert_inner hcl huLp hv hw hqp
  have hU := inner_toLp_eq_integral_mul huLp hv
  have hF := inner_toLp_eq_integral_mul hf hv
  rw [Lp.toLp_coeFn] at hU hF
  change a * ⟪huLp.toLp u, q.1⟫ + ⟪w, q.2⟫ = ⟪hf.toLp f, q.1⟫
  rw [hU, ← hE, hF, add_comm]
  exact heq v hd

/-- The dense original core makes the actual variational resolvent injective. -/
theorem formResolvent_injective (μ : Law) {a : ℝ} (ha : 0 < a) :
    Function.Injective (formResolvent μ ha) := by
  suffices h : ∀ f, formResolvent μ ha f = 0 → f = 0 by
    intro f g hfg
    exact sub_eq_zero.mp (h (f - g) (by rw [map_sub, hfg, sub_self]))
  intro f h
  obtain ⟨w, hgraph, heq⟩ := formResolvent_variational μ ha f
  rw [h] at hgraph heq
  have hw : w = 0 := by
    have hh := heq 0 w hgraph
    apply (inner_self_eq_zero (𝕜 := ℝ) (E := EnergyHilbert μ)).mp
    simpa only [inner_zero_right, inner_zero_left, mul_zero, zero_add] using hh
  have hCore : ∀ x ∈ coreL2Set μ, ⟪f, x⟫ = 0 := by
    rintro _ ⟨u, rfl⟩
    let v := EnergyCore.ofCore u
    have hv : (coreToL2 μ v, coreToEnergyHilbert μ v) ∈ closedEnergyHilbertGraph μ :=
      (coreEnergyHilbertGraph μ).le_topologicalClosure ⟨v, rfl⟩
    simpa [coreRepresentativeToL2, hw] using (heq _ _ hv).symm
  have hClosed : IsClosed {x : ConfigurationL2 μ | ⟪f, x⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hs : coreL2Set μ ⊆ {x : ConfigurationL2 μ | ⟪f, x⟫ = 0} := fun x hx => hCore x hx
  have hSub := closure_minimal hs hClosed
  rw [(coreL2Set_dense μ).closure_eq] at hSub
  exact inner_self_eq_zero.mp (hSub (mem_univ f))

end

end CollisionNoncollision

end
