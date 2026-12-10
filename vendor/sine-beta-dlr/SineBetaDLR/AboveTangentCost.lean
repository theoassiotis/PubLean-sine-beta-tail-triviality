module

public import SineBetaDLR.CompactDomainMoreauConvex
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace SineBetaDLR

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Bregman cost with the first argument as the point of tangency. -/
def aboveTangentCost (V : E → ℝ) (p : E × E) : ℝ :=
  V p.2 - V p.1 - ⟪gradient V p.1, p.2 - p.1⟫

theorem aboveTangentCost_nonneg {U : Set E} {V : E → ℝ}
    (hV : ConvexOn ℝ U V) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hd : DifferentiableAt ℝ V x) :
    0 ≤ aboveTangentCost V (x, y) := by
  let line (t : ℝ) := x + t • (y - x)
  have hMap : MapsTo line (Icc (0 : ℝ) 1) U := by
    intro t ht
    have hEq : line t = (1-t) • x + t • y := by dsimp [line]; module
    rw [hEq]
    exact hV.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hC : ConvexOn ℝ (Icc (0 : ℝ) 1) (V ∘ line) := by
    refine ⟨convex_Icc _ _, fun a ha b hb c d hc hd hcd => ?_⟩
    have hEq : line (c • a + d • b) = c • line a + d • line b := by
      simp only [line, smul_eq_mul]
      rw [show d = 1-c by linarith]
      module
    rw [Function.comp_apply, hEq]
    exact hV.2 (hMap ha) (hMap hb) hc hd hcd
  have hD : HasDerivAt line (y - x) 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hG : HasDerivAt (V ∘ line) ⟪gradient V x, y - x⟫ 0 := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      hd.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hD (by simp [line])
  have hs := hC.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hG
  have h₀ : line 0 = x := by simp [line]
  have h₁ : line 1 = y := by simp [line]
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, h₀, h₁, sub_zero, div_one] at hs
  exact sub_nonneg.mpr hs

theorem continuousOn_aboveTangentCost {U : Set E} {V : E → ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) :
    ContinuousOn (aboveTangentCost V) (U ×ˢ U) := by
  have hG : ContinuousOn (gradient V) U := by
    change ContinuousOn (fun w => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V w)) U
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hV.continuousOn_fderiv_of_isOpen hU le_rfl)
  have hFst : MapsTo Prod.fst (U ×ˢ U) U := fun _ hp => hp.1
  have hSnd : MapsTo Prod.snd (U ×ˢ U) U := fun _ hp => hp.2
  exact ((hV.continuousOn.comp continuous_snd.continuousOn hSnd).sub
    (hV.continuousOn.comp continuous_fst.continuousOn hFst)).sub
      ((hG.comp continuous_fst.continuousOn hFst).inner
        (continuous_snd.sub continuous_fst).continuousOn)

/-- The restricted cost uses the finite potential on the open support and
the value zero elsewhere. -/
theorem measurable_restricted_aboveTangentCost [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {U : Set E} {V : E → ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) :
    Measurable ((U ×ˢ U).indicator (aboveTangentCost V)) := by
  classical
  have h : Measurable ((U ×ˢ U).piecewise (aboveTangentCost V) (fun _ => (0 : ℝ))) :=
    (continuousOn_aboveTangentCost hU hV).measurable_piecewise
      continuous_const.continuousOn (hU.prod hU).measurableSet
  convert h using 1
  funext p
  by_cases hp : p ∈ U ×ˢ U <;> simp [hp]

/-- Compact-interior convergence of both the potentials and their gradients
implies compact-interior convergence of the associated costs. -/
theorem tendstoUniformlyOn_aboveTangentCost
    {U : Set E} {V : E → ℝ} {W : ℕ → E → ℝ}
    (hV : ∀ A : Set E, IsCompact A → A ⊆ U → TendstoUniformlyOn W V atTop A)
    (hG : ∀ A : Set E, IsCompact A → A ⊆ U →
      TendstoUniformlyOn (fun n => gradient (W n)) (gradient V) atTop A)
    {K : Set (E × E)} (hK : IsCompact K) (hKU : K ⊆ U ×ˢ U) :
    TendstoUniformlyOn (fun n => aboveTangentCost (W n))
      ((U ×ˢ U).indicator (aboveTangentCost V)) atTop K := by
  have hF₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hF₂ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hU₁ : Prod.fst '' K ⊆ U := by rintro x ⟨p,hp,rfl⟩; exact (hKU hp).1
  have hU₂ : Prod.snd '' K ⊆ U := by rintro y ⟨p,hp,rfl⟩; exact (hKU hp).2
  have hR : ∃ R : ℝ, 0 < R ∧ ∀ p ∈ K, ‖p.2 - p.1‖ ≤ R := by
    obtain ⟨r, hr⟩ := (hK.image (continuous_snd.sub continuous_fst)).isBounded.exists_norm_le
    exact ⟨max 1 r, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p hp =>
      (hr _ (mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  obtain ⟨R, hR₀, hRB⟩ := hR
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hV _ hF₁ hU₁) (ε/3) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp (hV _ hF₂ hU₂) (ε/3) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp (hG _ hF₁ hU₁) (ε/(3*R)) (by positivity)] with n h₁ h₂ h₃
  intro p hp
  have hx := h₁ p.1 (mem_image_of_mem _ hp)
  have hy := h₂ p.2 (mem_image_of_mem _ hp)
  have hg := h₃ p.1 (mem_image_of_mem _ hp)
  rw [dist_eq_norm] at hg
  rw [Real.dist_eq] at hx hy ⊢
  rw [indicator_of_mem (hKU hp)]
  rw [abs_sub_comm] at hx hy ⊢
  rw [norm_sub_rev] at hg
  have he : aboveTangentCost (W n) p - aboveTangentCost V p =
      (W n p.2 - V p.2) - (W n p.1 - V p.1) -
        ⟪gradient (W n) p.1 - gradient V p.1, p.2 - p.1⟫ := by
    simp only [aboveTangentCost, inner_sub_left]
    ring
  rw [he]
  have hI : |⟪gradient (W n) p.1 - gradient V p.1, p.2 - p.1⟫| < ε/3 := by
    apply (abs_real_inner_le_norm _ _).trans_lt
    calc
      _ ≤ ‖gradient (W n) p.1 - gradient V p.1‖ * R :=
        mul_le_mul_of_nonneg_left (hRB p hp) (norm_nonneg _)
      _ < (ε/(3*R))*R := mul_lt_mul_of_pos_right hg hR₀
      _ = _ := by field_simp
  have hVdiff := abs_sub (W n p.2 - V p.2) (W n p.1 - V p.1)
  exact (abs_sub _ _).trans_lt (by linarith only [hy, hx, hI, hVdiff])

omit [CompleteSpace E] in
/-- The real envelopes converge uniformly on compact subsets of the finite
region, by monotonicity and Dini's theorem. -/
theorem CompactDomainPotential.tendstoUniformlyOn_realEnvelope_compact
    {V : E → EReal} {K U A : Set E} {M : ℝ} {u : E → ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {z | V z ≠ ⊤} (fun z => (V z).toReal))
    (hVu : ∀ z ∈ U, V z = (u z : EReal)) (hu : ContinuousOn u U)
    (hA : IsCompact A) (hAU : A ⊆ U) :
    TendstoUniformlyOn (fun n : ℕ => compactMoreauRealEnvelope V ((n : ℝ) + 1)) u atTop A := by
  apply Monotone.tendstoUniformlyOn_of_forall_tendsto hA
  · intro n
    exact (contDiff_one_envelope hV hC (by positivity : 0 < (n : ℝ) + 1)).continuous.continuousOn
  · intro x _ i j hij
    apply EReal.coe_le_coe_iff.mp
    rw [← hV.envelope_eq_coe_real (by positivity), ← hV.envelope_eq_coe_real (by positivity)]
    exact compactMoreauEnvelope_monotone V x (add_le_add_left (Nat.cast_le.mpr hij) 1)
  · exact hu.mono hAU
  · intro x hx
    have h := hV.tendsto_envelope_nat x
    rw [hVu x (hAU hx)] at h
    have he := (EReal.tendsto_toReal (EReal.coe_ne_top (u x))
      (EReal.coe_ne_bot (u x))).comp h
    rw [EReal.toReal_coe] at he
    exact he

end
end SineBetaDLR
end
