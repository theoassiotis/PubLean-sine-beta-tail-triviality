module

public import SineBetaDLR.CompactDomainMoreau
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

open Set Filter
open scoped Classical Topology RealInnerProductSpace

namespace SineBetaDLR
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- Real objective at points in the finite domain of the potential. -/
def moreauRealObjective (V : E → EReal) (m : ℝ) (z w : E) : ℝ :=
  (V w).toReal+(m/2)*‖z-w‖^2

/-- The real representative of the everywhere finite envelope. -/
def compactMoreauRealEnvelope (V : E → EReal) (m : ℝ) (z : E) : ℝ :=
  (compactMoreauEnvelope V m z).toReal

theorem CompactDomainPotential.objective_eq_coe_real {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M) (m : ℝ) (z w : E) (hw : V w ≠ ⊤) :
    moreauObjective V m z w = (moreauRealObjective V m z w : EReal) := by
  have hb : V w ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hV.lower_bound w)
  rw [moreauObjective,← EReal.coe_toReal hw hb,← EReal.coe_add]
  rfl

theorem CompactDomainPotential.envelope_eq_coe_real {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 ≤ m) (z : E) :
    compactMoreauEnvelope V m z = (compactMoreauRealEnvelope V m z : EReal) := by
  obtain ⟨v,hv⟩ := hV.envelope_finite hm z
  simp only [compactMoreauRealEnvelope,hv,EReal.toReal_coe]

theorem CompactDomainPotential.realEnvelope_le_objective {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 ≤ m) (z w : E) (hw : V w ≠ ⊤) :
    compactMoreauRealEnvelope V m z ≤ moreauRealObjective V m z w := by
  have h := compactMoreauEnvelope_le V m z w
  rw [hV.envelope_eq_coe_real hm,hV.objective_eq_coe_real m z w hw] at h
  exact_mod_cast h

theorem CompactDomainPotential.prox_finite {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 ≤ m) (z : E) : V (hV.prox m z) ≠ ⊤ := by
  intro hp
  have he := hV.objective_prox_eq m z
  rw [moreauObjective,hp,EReal.top_add_coe,hV.envelope_eq_coe_real hm] at he
  exact (EReal.coe_ne_top _).symm he

theorem CompactDomainPotential.realObjective_prox_eq {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 ≤ m) (z : E) :
    moreauRealObjective V m z (hV.prox m z) = compactMoreauRealEnvelope V m z := by
  have h := hV.objective_prox_eq m z
  rw [hV.objective_eq_coe_real m z _ (hV.prox_finite hm z),hV.envelope_eq_coe_real hm] at h
  exact_mod_cast h

variable [InnerProductSpace ℝ E]

private theorem moreau_midpoint_norm_identity (z p q : E) :
    ‖z-((1/2 : ℝ) • p+(1/2 : ℝ) • q)‖^2 =
      (‖z-p‖^2+‖z-q‖^2)/2-‖p-q‖^2/4 := by
  have he : z-((1/2 : ℝ) • p+(1/2 : ℝ) • q) =
      (1/2 : ℝ) • ((z-p)+(z-q)) := by module
  have hd : (z-p)-(z-q) = -(p-q) := by abel
  have h := parallelogram_law_with_norm ℝ (z-p) (z-q)
  rw [hd,norm_neg] at h
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  nlinarith

/-- Midpoint strong convexity of the real objective on the finite domain. -/
theorem moreauRealObjective_midpoint_le {V : E → EReal} {m : ℝ}
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (_hm : 0 ≤ m)
    (z p q : E) (hp : V p ≠ ⊤) (hq : V q ≠ ⊤) :
    moreauRealObjective V m z ((1/2 : ℝ) • p+(1/2 : ℝ) • q) ≤
      (moreauRealObjective V m z p+moreauRealObjective V m z q)/2-(m/8)*‖p-q‖^2 := by
  have h : (V ((1/2 : ℝ) • p+(1/2 : ℝ) • q)).toReal ≤
      (1/2 : ℝ)*(V p).toReal+(1/2 : ℝ)*(V q).toReal :=
    hC.2 hp hq (by norm_num) (by norm_num) (by norm_num)
  simp only [moreauRealObjective,moreau_midpoint_norm_identity]
  nlinarith

/-- A midpoint argument gives a quantitative quadratic growth estimate
about the proximal minimizer. -/
theorem CompactDomainPotential.objective_growth {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 ≤ m)
    (z q : E) (hq : V q ≠ ⊤) :
    compactMoreauRealEnvelope V m z+(m/4)*‖hV.prox m z-q‖^2 ≤ moreauRealObjective V m z q := by
  have hp := hV.prox_finite hm z
  have hr : V ((1/2 : ℝ) • hV.prox m z+(1/2 : ℝ) • q) ≠ ⊤ :=
    hC.1 hp hq (by norm_num) (by norm_num) (by norm_num)
  have hmin := hV.realEnvelope_le_objective hm z _ hr
  have hmid := moreauRealObjective_midpoint_le hC hm z (hV.prox m z) q hp hq
  rw [hV.realObjective_prox_eq hm] at hmid
  nlinarith

/-- Convexity of the finite potential makes the attained minimizer unique. -/
theorem CompactDomainPotential.minimizer_unique {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m)
    {z q : E} (hq : moreauObjective V m z q = compactMoreauEnvelope V m z) :
    q = hV.prox m z := by
  have hqfinite : V q ≠ ⊤ := by
    intro htop
    rw [moreauObjective,htop,EReal.top_add_coe,hV.envelope_eq_coe_real hm.le] at hq
    exact (EReal.coe_ne_top _).symm hq
  have hqreal : moreauRealObjective V m z q = compactMoreauRealEnvelope V m z := by
    rw [hV.objective_eq_coe_real m z q hqfinite,hV.envelope_eq_coe_real hm.le] at hq
    exact_mod_cast hq
  have hg := hV.objective_growth hC hm.le z q hqfinite
  rw [hqreal] at hg
  have hprod : (m/4)*‖hV.prox m z-q‖^2 ≤ 0 := by linarith
  have hsq : ‖hV.prox m z-q‖^2 ≤ 0 :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < m/4)).mp (by simpa only [mul_zero] using hprod)
  have hn : ‖hV.prox m z-q‖=0 := by nlinarith [norm_nonneg (hV.prox m z-q)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

private theorem moreau_cross_norm_identity (z y p q : E) :
    ‖z-q‖^2+‖y-p‖^2-‖z-p‖^2-‖y-q‖^2 = 2*⟪z-y,p-q⟫ := by
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

/-- A sufficient global Lipschitz estimate for the proximal map. The sharp
constant one is unnecessary for the subsequent differentiability proof. -/
theorem CompactDomainPotential.prox_lipschitz_bound {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) (z y : E) :
    ‖hV.prox m z-hV.prox m y‖ ≤ 2*‖z-y‖ := by
  let p := hV.prox m z
  let q := hV.prox m y
  have hz := hV.objective_growth hC hm.le z q (hV.prox_finite hm.le y)
  have hy := hV.objective_growth hC hm.le y p (hV.prox_finite hm.le z)
  rw [← hV.realObjective_prox_eq hm.le z] at hz
  rw [← hV.realObjective_prox_eq hm.le y] at hy
  simp only [moreauRealObjective] at hz hy
  have hnorm : ‖q-p‖=‖p-q‖ := norm_sub_rev _ _
  rw [hnorm] at hy
  have hc := moreau_cross_norm_identity z y p q
  have hmul : m*(‖p-q‖^2/2) ≤ m*⟪z-y,p-q⟫ := by nlinarith
  have hsq : ‖p-q‖^2/2 ≤ ⟪z-y,p-q⟫ := (mul_le_mul_iff_right₀ hm).mp hmul
  have hi : ⟪z-y,p-q⟫ ≤ ‖z-y‖*‖p-q‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (z-y) (p-q))
  change ‖p-q‖ ≤ 2*‖z-y‖
  nlinarith [norm_nonneg (p-q),norm_nonneg (z-y)]

/-- The envelope has a quadratic first-order remainder around every point. -/
theorem CompactDomainPotential.envelope_remainder_bound {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) (z h : E) :
    |compactMoreauRealEnvelope V m (z+h)-compactMoreauRealEnvelope V m z-
      m*⟪z-hV.prox m z,h⟫| ≤ 2*m*‖h‖^2 := by
  let p := hV.prox m z
  let q := hV.prox m (z+h)
  have hp := hV.prox_finite hm.le z
  have hq := hV.prox_finite hm.le (z+h)
  have hnorm (w : E) : ‖z+h-w‖^2 = ‖z-w‖^2+2*⟪z-w,h⟫+‖h‖^2 := by
    rw [show z+h-w = (z-w)+h by abel,norm_add_sq_real]
  have hupper : compactMoreauRealEnvelope V m (z+h)-compactMoreauRealEnvelope V m z-
      m*⟪z-p,h⟫ ≤ (m/2)*‖h‖^2 := by
    have hu := hV.realEnvelope_le_objective hm.le (z+h) p hp
    have he := hV.realObjective_prox_eq hm.le z
    simp only [moreauRealObjective] at hu he
    rw [hnorm] at hu
    nlinarith
  have hinner : ⟪z-q,h⟫ = ⟪z-p,h⟫+⟪p-q,h⟫ := by
    rw [← inner_add_left]
    congr 1
    abel
  have hlower : m*⟪p-q,h⟫+(m/2)*‖h‖^2 ≤
      compactMoreauRealEnvelope V m (z+h)-compactMoreauRealEnvelope V m z-m*⟪z-p,h⟫ := by
    have hl := hV.realEnvelope_le_objective hm.le z q hq
    have he := hV.realObjective_prox_eq hm.le (z+h)
    simp only [moreauRealObjective] at hl he
    rw [hnorm,hinner] at he
    nlinarith
  have hlip : ‖p-q‖ ≤ 2*‖h‖ := by
    simpa only [show z-(z+h) = -h by abel,norm_neg] using hV.prox_lipschitz_bound hC hm z (z+h)
  have hi : |⟪p-q,h⟫| ≤ ‖p-q‖*‖h‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (p-q) h
  have hi' : -(2*‖h‖^2) ≤ ⟪p-q,h⟫ := by
    nlinarith [(abs_le.mp hi).1,mul_le_mul_of_nonneg_right hlip (norm_nonneg h)]
  have hiM := mul_le_mul_of_nonneg_left hi' hm.le
  change |compactMoreauRealEnvelope V m (z+h)-compactMoreauRealEnvelope V m z-m*⟪z-p,h⟫| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hm.le (sq_nonneg ‖h‖)]

/-- The Fréchet derivative is the linear functional represented by
`m (z-prox(z))`, with exactly the normalization of (72). -/
theorem CompactDomainPotential.hasFDerivAt_envelope {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) (z : E) :
    HasFDerivAt (compactMoreauRealEnvelope V m) (m • innerSL ℝ (z-hV.prox m z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : E => compactMoreauRealEnvelope V m (z+h)-compactMoreauRealEnvelope V m z-
      (m • innerSL ℝ (z-hV.prox m z)) h) =O[𝓝 0] (fun h : E => ‖h‖^2) := by
    apply Asymptotics.IsBigO.of_bound (2*m)
    apply Eventually.of_forall
    intro h
    simpa only [smul_apply,innerSL_apply_apply,smul_eq_mul,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖h‖)] using hV.envelope_remainder_bound hC hm z h
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by decide : 1 < 2))

/-- The gradient identity on real Hilbert space. -/
theorem CompactDomainPotential.hasGradientAt_envelope [CompleteSpace E]
    {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) (z : E) :
    HasGradientAt (compactMoreauRealEnvelope V m) (m • (z-hV.prox m z)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hV.hasFDerivAt_envelope hC hm z using 1
  ext h
  simp

theorem CompactDomainPotential.gradient_envelope [CompleteSpace E]
    {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) (z : E) :
    gradient (compactMoreauRealEnvelope V m) z = m • (z-hV.prox m z) :=
  (hV.hasGradientAt_envelope hC hm z).gradient

/-- The proximal map converges to the basepoint also when the basepoint
moves. The penalty and spatial variables may approach their limits jointly. -/
theorem CompactDomainPotential.tendsto_prox_joint {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) {x : E} (hx : V x ≠ ⊤) :
    Tendsto (fun q : ℝ × E => hV.prox q.1 q.2) ((atTop : Filter ℝ) ×ˢ 𝓝 x) (𝓝 x) := by
  have hxb : V x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hV.lower_bound x)
  have hp := (hV.tendsto_prox (EReal.coe_toReal hx hxb).symm).comp
    (tendsto_fst : Tendsto (Prod.fst : ℝ × E → ℝ) (atTop ×ˢ 𝓝 x) atTop)
  have hpn : Tendsto (fun q : ℝ × E => ‖hV.prox q.1 x-x‖) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,norm_zero] using
      (hp.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ × E => x) (atTop ×ˢ 𝓝 x) (𝓝 x))).norm
  have hzn : Tendsto (fun q : ℝ × E => ‖q.2-x‖) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((tendsto_snd : Tendsto (Prod.snd : ℝ × E → E) (atTop ×ˢ 𝓝 x) (𝓝 x)).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ × E => x) (atTop ×ˢ 𝓝 x) (𝓝 x))).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Tendsto (fun q : ℝ × E => 2*‖q.2-x‖+‖hV.prox q.1 x-x‖)
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by simpa using (hzn.const_mul 2).add hpn
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hu
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  calc
    _ ≤ ‖hV.prox q.1 q.2-hV.prox q.1 x‖+‖hV.prox q.1 x-x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (hV.prox q.1 q.2-hV.prox q.1 x) (hV.prox q.1 x-x)
    _ ≤ _ := add_le_add (hV.prox_lipschitz_bound hC hq q.2 x) le_rfl

/-- At a proximal minimizer in a differentiable finite region, the Moreau
gradient equals the original potential's gradient at that minimizer. -/
theorem CompactDomainPotential.prox_gradient_eq [CompleteSpace E]
    {V : E → EReal} {K U : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 < m) (hU : IsOpen U)
    {u : E → ℝ} {G : E → E} (hVu : ∀ w ∈ U, V w = (u w : EReal))
    (hGrad : ∀ w ∈ U, HasGradientAt u (G w) w) (z : E) (hpU : hV.prox m z ∈ U) :
    m • (z-hV.prox m z) = G (hV.prox m z) := by
  let p := hV.prox m z
  have hloc : IsLocalMin (fun w : E => u w+(m/2)*‖z-w‖^2) p := by
    filter_upwards [hU.mem_nhds hpU] with w hw
    have hwf : V w ≠ ⊤ := by rw [hVu w hw]; exact EReal.coe_ne_top _
    have h := hV.realEnvelope_le_objective hm.le z w hwf
    rw [← hV.realObjective_prox_eq hm.le z] at h
    change (V p).toReal+(m/2)*‖z-p‖^2 ≤ (V w).toReal+(m/2)*‖z-w‖^2 at h
    simpa only [hVu p hpU,hVu w hw,EReal.toReal_coe] using h
  have hquad : HasFDerivAt (fun w : E => (m/2)*‖z-w‖^2) (m • innerSL ℝ (p-z)) p := by
    have h := ((hasStrictFDerivAt_norm_sq (p-z)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const z)).const_mul (m/2)
    convert h using 1
    · funext w
      simp only [Function.comp_apply,id_eq]
      rw [norm_sub_rev]
    · ext w
      simp only [smul_apply,innerSL_apply_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul]
      ring
  have he := hloc.hasFDerivAt_eq_zero ((hGrad p hpU).hasFDerivAt.add hquad)
  have hto : InnerProductSpace.toDual ℝ E (p-z) = innerSL ℝ (p-z) := by
    ext w
    simp
  have hd : InnerProductSpace.toDual ℝ E (G p+m • (p-z)) = 0 := by
    simpa only [map_add,map_smul,hto] using he
  have hv : G p+m • (p-z) = 0 := (InnerProductSpace.toDual ℝ E).injective (by simpa using hd)
  have hneg : m • (p-z) = -(m • (z-p)) := by module
  rw [hneg,← sub_eq_add_neg] at hv
  exact (sub_eq_zero.mp hv).symm

/-- Moreau gradients converge locally uniformly to the gradient of a C¹
potential on any open finite region. The hypotheses spell out C¹ regularity
as a continuous gradient together with its derivative identity. -/
theorem CompactDomainPotential.tendstoLocallyUniformlyOn_gradient_envelope [CompleteSpace E]
    {V : E → EReal} {K U : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hU : IsOpen U)
    {u : E → ℝ} {G : E → E} (hVu : ∀ w ∈ U, V w = (u w : EReal))
    (hGrad : ∀ w ∈ U, HasGradientAt u (G w) w) (hG : ContinuousOn G U) :
    TendstoLocallyUniformlyOn (fun m : ℝ => gradient (compactMoreauRealEnvelope V m)) G atTop U := by
  apply hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hxf : V x ≠ ⊤ := by rw [hVu x hx]; exact EReal.coe_ne_top _
  have hp := hV.tendsto_prox_joint hC hxf
  have hGc : ContinuousAt G x := hG.continuousAt (hU.mem_nhds hx)
  have hGp := hGc.tendsto.comp hp
  have hGz := hGc.tendsto.comp
    (tendsto_snd : Tendsto (Prod.snd : ℝ × E → E) (atTop ×ˢ 𝓝 x) (𝓝 x))
  have henv : Tendsto (fun q : ℝ × E => gradient (compactMoreauRealEnvelope V q.1) q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (G x)) := by
    apply hGp.congr'
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
      hp.eventually (hU.mem_nhds hx)] with q hq hpq
    rw [hV.gradient_envelope hC hq]
    exact (hV.prox_gradient_eq hq hU hVu hGrad q.2 hpq).symm
  exact (hGz.prodMk_nhds henv).mono_right (nhds_le_uniformity (G x))

private theorem norm_sq_convex_combination_le (p q : E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ‖a • p+b • q‖^2 ≤ a*‖p‖^2+b*‖q‖^2 := by
  have he : ‖a • p+b • q‖^2 = a*‖p‖^2+b*‖q‖^2-a*b*‖p-q‖^2 := by
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ha,abs_of_nonneg hb,real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real]
    have hb' : b=1-a := by linarith
    rw [hb']
    ring
  rw [he]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖p-q‖)]

/-- Infimal convolution preserves convexity of the finite potential. -/
theorem CompactDomainPotential.convexOn_realEnvelope {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 ≤ m) :
    ConvexOn ℝ univ (compactMoreauRealEnvelope V m) := by
  refine ⟨convex_univ,?_⟩
  intro z _ y _ a b ha hb hab
  let p := hV.prox m z
  let q := hV.prox m y
  have hp := hV.prox_finite hm z
  have hq := hV.prox_finite hm y
  have hr : V (a • p+b • q) ≠ ⊤ := hC.1 hp hq ha hb hab
  have hv : (V (a • p+b • q)).toReal ≤ a*(V p).toReal+b*(V q).toReal := hC.2 hp hq ha hb hab
  have hmin := hV.realEnvelope_le_objective hm (a • z+b • y) (a • p+b • q) hr
  have hnorm := norm_sq_convex_combination_le (z-p) (y-q) ha hb hab
  have he : (a • z+b • y)-(a • p+b • q) = a • (z-p)+b • (y-q) := by module
  rw [← hV.realObjective_prox_eq hm z,← hV.realObjective_prox_eq hm y]
  simp only [moreauRealObjective,smul_eq_mul] at hmin ⊢
  rw [he] at hmin
  nlinarith [mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ m/2)]

/-- The proximal map is continuous for each positive penalty. -/
theorem CompactDomainPotential.continuous_prox {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) :
    Continuous (hV.prox m) := by
  have h : LipschitzWith 2 (hV.prox m) := LipschitzWith.of_dist_le_mul (fun z y => by
    simpa only [dist_eq_norm,NNReal.coe_ofNat] using hV.prox_lipschitz_bound hC hm z y)
  exact h.continuous

/-- The regularized gradient is globally continuous. -/
theorem CompactDomainPotential.continuous_gradient_envelope [CompleteSpace E]
    {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) :
    Continuous (gradient (compactMoreauRealEnvelope V m)) := by
  have he : gradient (compactMoreauRealEnvelope V m) = (fun z => m • (z-hV.prox m z)) :=
    funext (hV.gradient_envelope hC hm)
  rw [he]
  exact continuous_const.smul (continuous_id.sub (hV.continuous_prox hC hm))

/-- A quantitative global bound on the regularized gradient. -/
theorem CompactDomainPotential.gradient_lipschitz_bound [CompleteSpace E]
    {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) (z y : E) :
    ‖gradient (compactMoreauRealEnvelope V m) z-gradient (compactMoreauRealEnvelope V m) y‖ ≤
      (3*m)*‖z-y‖ := by
  rw [hV.gradient_envelope hC hm z,hV.gradient_envelope hC hm y,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hm,
    show (z-hV.prox m z)-(y-hV.prox m y) = (z-y)-(hV.prox m z-hV.prox m y) by abel]
  have h := norm_sub_le (z-y) (hV.prox m z-hV.prox m y)
  have hp := hV.prox_lipschitz_bound hC hm z y
  nlinarith [mul_le_mul_of_nonneg_left h hm.le,mul_le_mul_of_nonneg_left hp hm.le]

/-- The Moreau envelope is globally C¹ for every positive penalty. -/
theorem CompactDomainPotential.contDiff_one_envelope {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m) :
    ContDiff ℝ 1 (compactMoreauRealEnvelope V m) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨(fun z => m • innerSL ℝ (z-hV.prox m z)),?_,hV.hasFDerivAt_envelope hC hm⟩
  have hi : Continuous (fun z => innerSL ℝ (z-hV.prox m z)) :=
    (innerSL ℝ).continuous.comp (continuous_id.sub (hV.continuous_prox hC hm))
  exact (continuous_const : Continuous (fun _ : E => (m : ℝ))).smul hi

/-- Standard `ContDiffOn` form of local uniform gradient convergence on
the open region where the extended potential agrees with a C¹ real function. -/
theorem CompactDomainPotential.tendstoLocallyUniformlyOn_gradient_of_contDiffOn [CompleteSpace E]
    {V : E → EReal} {K U : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hU : IsOpen U)
    {u : E → ℝ} (hVu : ∀ w ∈ U, V w = (u w : EReal)) (hu : ContDiffOn ℝ 1 u U) :
    TendstoLocallyUniformlyOn (fun m : ℝ => gradient (compactMoreauRealEnvelope V m))
      (gradient u) atTop U := by
  apply hV.tendstoLocallyUniformlyOn_gradient_envelope hC hU hVu
  · intro w hw
    exact (hu.differentiableOn_one.differentiableAt (hU.mem_nhds hw)).hasGradientAt
  · change ContinuousOn (fun w => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u w)) U
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- Pointwise gradient convergence inside a C¹ finite region. -/
theorem CompactDomainPotential.tendsto_gradient_of_contDiffOn [CompleteSpace E]
    {V : E → EReal} {K U : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hU : IsOpen U)
    {u : E → ℝ} (hVu : ∀ w ∈ U, V w = (u w : EReal)) (hu : ContDiffOn ℝ 1 u U)
    {z : E} (hz : z ∈ U) :
    Tendsto (fun m : ℝ => gradient (compactMoreauRealEnvelope V m) z) atTop (𝓝 (gradient u z)) :=
  (hV.tendstoLocallyUniformlyOn_gradient_of_contDiffOn hC hU hVu hu).tendsto_at hz

/-- The gradient approximation is uniform on every compact subset of the
open C¹ finite region. -/
theorem CompactDomainPotential.tendstoUniformlyOn_gradient_compact [CompleteSpace E]
    {V : E → EReal} {K U A : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M)
    (hC : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hU : IsOpen U)
    {u : E → ℝ} (hVu : ∀ w ∈ U, V w = (u w : EReal)) (hu : ContDiffOn ℝ 1 u U)
    (hA : IsCompact A) (hAU : A ⊆ U) :
    TendstoUniformlyOn (fun m : ℝ => gradient (compactMoreauRealEnvelope V m)) (gradient u) atTop A :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).mp
    ((hV.tendstoLocallyUniformlyOn_gradient_of_contDiffOn hC hU hVu hu).mono hAU)

end
end SineBetaDLR
end
