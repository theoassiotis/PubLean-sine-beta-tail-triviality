module

public import SineBetaMom.SecularCouplingAssembly
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The genus-one factor of the regularized determinant at a real zero. -/
noncomputable def genusOneFactor (x : ℝ) (z : ℂ) : ℂ :=
  (1 - z / (x : ℂ)) * Complex.exp (z / (x : ℂ))

private theorem one_add_genusOneFactor_sub_one (x : ℝ) (z : ℂ) :
    1 + (genusOneFactor x z - 1) = genusOneFactor x z := by ring

private theorem norm_genusOneFactor_sub_one_aux {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) * Complex.exp w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le hw
  have he := Complex.norm_exp_sub_one_le hw
  have heq : (1 - w) * Complex.exp w - 1 =
      (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) := by ring
  have hle : ‖w * (Complex.exp w - 1)‖ ≤ ‖w‖ * (2 * ‖w‖) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add h hle).trans_eq (by ring))

private theorem norm_genusOneFactor_sub_one_le {x M : ℝ} {z : ℂ}
    (hM : 0 ≤ M) (hz : ‖z‖ ≤ M) (hx : M < |x|) :
    ‖genusOneFactor x z - 1‖ ≤ (3 * M ^ 2) * (x⁻¹) ^ 2 := by
  have hw : ‖z / (x : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ (hM.trans_lt hx), one_mul]
    exact hz.trans hx.le
  refine (norm_genusOneFactor_sub_one_aux hw).trans ?_
  rw [div_eq_mul_inv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, ← abs_inv, sq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by norm_num)) (sq_nonneg _)

private theorem finite_closedWindowSubtype {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (R : ℝ) :
    {x : points | |(x : ℝ)| ≤ R}.Finite := by
  have h := (hLocal R).preimage
    (Subtype.val_injective (p := (· ∈ points))).injOn
  refine h.subset ?_
  intro x hx
  exact ⟨x.2, abs_le.mp hx⟩

private theorem finite_openWindowSubtype {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (R : ℝ) :
    {x : points | |(x : ℝ)| < R}.Finite := by
  apply (finite_closedWindowSubtype hLocal R).subset
  intro x hx
  change |(x : ℝ)| ≤ R
  exact le_of_lt hx

private noncomputable def symmetricSubtypeTruncation (points : Set ℝ)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (R : ℝ) : Finset points :=
  (finite_openWindowSubtype hLocal R).toFinset

private theorem mem_symmetricSubtypeTruncation {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (R : ℝ) (x : points) :
    x ∈ symmetricSubtypeTruncation points hLocal R ↔ |(x : ℝ)| < R :=
  (finite_openWindowSubtype hLocal R).mem_toFinset

private theorem tendsto_symmetricSubtypeTruncation {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) :
    Tendsto (symmetricSubtypeTruncation points hLocal) atTop atTop := by
  refine tendsto_atTop.mpr fun F => ?_
  obtain ⟨M, hM⟩ := (F.finite_toSet.image (fun x : points => |(x : ℝ)|)).bddAbove
  filter_upwards [eventually_gt_atTop M] with R hR
  intro x hx
  exact (mem_symmetricSubtypeTruncation hLocal R x).mpr ((hM ⟨x, hx, rfl⟩).trans_lt hR)

private theorem map_symmetricSubtypeTruncation {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (R : ℝ) :
    (symmetricSubtypeTruncation points hLocal R).map (Function.Embedding.subtype _) =
      symmetricTruncation points R := by
  have hF : (points ∩ {x : ℝ | |x| < R}).Finite := (hLocal R).subset fun x hx =>
    ⟨hx.1, abs_le.mp (le_of_lt hx.2)⟩
  rw [symmetricTruncation, dite_eq_left hF]
  ext x
  rw [Finset.mem_map, hF.mem_toFinset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, (mem_symmetricSubtypeTruncation hLocal R y).mp hy⟩
  · intro hx
    exact ⟨⟨x, hx.1⟩, (mem_symmetricSubtypeTruncation hLocal R ⟨x, hx.1⟩).mpr hx.2, rfl⟩

/-- Square-summable reciprocals make the genus-one factors converge uniformly
on each compact set. Symmetric truncations are cofinal among finite products. -/
theorem genusOneProduct_tendstoLocallyUniformly {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun x : points => (((x : ℝ)⁻¹) ^ 2))) :
    TendstoLocallyUniformly
      (fun R : ℝ => fun z : ℂ => ∏ x ∈ symmetricTruncation points R, genusOneFactor x z)
      (fun z : ℂ => ∏' x : points, genusOneFactor (x : ℝ) z) atTop := by
  classical
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left ..
  have hTail := (finite_closedWindowSubtype hLocal M).eventually_cofinite_notMem
  have hMajor : ∀ᶠ x : points in cofinite, ∀ z ∈ K,
      ‖genusOneFactor (x : ℝ) z - 1‖ ≤ (3 * M ^ 2) * ((x : ℝ)⁻¹) ^ 2 := by
    filter_upwards [hTail] with x hx z hz
    exact norm_genusOneFactor_sub_one_le hM ((hM₀ z hz).trans (le_max_right ..)) (lt_of_not_ge hx)
  have hCts (x : points) : Continuous (fun z : ℂ => genusOneFactor (x : ℝ) z - 1) := by
    unfold genusOneFactor
    fun_prop
  have hProd := Summable.hasProdUniformlyOn_one_add hK (hSquare.mul_left (3 * M ^ 2)) hMajor
    (fun x => (hCts x).continuousOn)
  have hF : (fun (x : points) (z : ℂ) => 1 + (genusOneFactor (x : ℝ) z - 1)) =
      (fun (x : points) (z : ℂ) => genusOneFactor (x : ℝ) z) := by
    funext x z
    exact one_add_genusOneFactor_sub_one _ _
  rw [hF] at hProd
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff] at hProd
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_symmetricSubtypeTruncation hLocal).eventually (hProd ε hε)] with R hR z hz
  rw [← map_symmetricSubtypeTruncation hLocal R, Finset.prod_map]
  simpa only [Function.Embedding.subtype_apply, one_add_genusOneFactor_sub_one] using hR z hz

/-- Adapter from the pointwise regularized determinant formula of Li–Valkó
equation (15) and its Hilbert–Schmidt reciprocal spectrum. -/
theorem hasNormalizedGenusOneProduct_of_pointwise {points : Set ℝ} {f : ℂ → ℂ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun x : points => (((x : ℝ)⁻¹) ^ 2)))
    (γ : ℝ) (hf : ∀ z, f z = Complex.exp (-(γ : ℂ) * z) *
      ∏' x : points, genusOneFactor (x : ℝ) z) : HasNormalizedGenusOneProduct f points := by
  refine ⟨γ, ?_⟩
  have hProd := genusOneProduct_tendstoLocallyUniformly hLocal hSquare
  let e : ℂ → ℂ := fun z => Complex.exp (-(γ : ℂ) * z)
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have hc : TendstoLocallyUniformly (fun _ : ℝ => e) e atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have hLimit : Continuous (fun z : ℂ => ∏' x : points, genusOneFactor (x : ℝ) z) := by
    apply hProd.continuous
    exact (Eventually.of_forall fun R => by
      apply continuous_finsetProd
      intro x _
      unfold genusOneFactor
      fun_prop).frequently
  have h := hc.mul₀ hProd he hLimit
  have hF : e * (fun z : ℂ => ∏' x : points, genusOneFactor (x : ℝ) z) = f := by
    funext z
    exact (hf z).symm
  rw [hF] at h
  exact h

private theorem differentiable_genusOneProduct {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun x : points => (((x : ℝ)⁻¹) ^ 2))) :
    Differentiable ℂ (fun z : ℂ => ∏' x : points, genusOneFactor (x : ℝ) z) := by
  have h := (genusOneProduct_tendstoLocallyUniformly hLocal hSquare).tendstoLocallyUniformlyOn
    (s := (univ : Set ℂ))
  apply differentiableOn_univ.mp (h.differentiableOn ?_ isOpen_univ)
  exact Eventually.of_forall fun R => by
    apply Differentiable.differentiableOn
    apply Differentiable.fun_finsetProd
    intro x _
    unfold genusOneFactor
    fun_prop

private theorem summable_norm_genusOneFactor_sub_one {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun x : points => (((x : ℝ)⁻¹) ^ 2))) (z : ℂ) :
    Summable (fun x : points => ‖genusOneFactor (x : ℝ) z - 1‖) := by
  apply (hSquare.mul_left (3 * ‖z‖ ^ 2)).of_norm_bounded_eventually
  filter_upwards [(finite_closedWindowSubtype hLocal ‖z‖).eventually_cofinite_notMem] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_genusOneFactor_sub_one_le (norm_nonneg z) le_rfl (lt_of_not_ge hx)

private theorem genusOneProduct_ne_zero {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun x : points => (((x : ℝ)⁻¹) ^ 2))) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' points) :
    (∏' x : points, genusOneFactor (x : ℝ) z) ≠ 0 := by
  have hN (x : points) : 1 + (genusOneFactor (x : ℝ) z - 1) ≠ 0 := by
    rw [one_add_genusOneFactor_sub_one, genusOneFactor]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
    intro he
    have hx : (x : ℂ) ≠ 0 := by
      intro h
      rw [h, div_zero] at he
      exact one_ne_zero he
    exact hz ⟨(x : ℝ), x.2, by simpa only [one_mul] using ((div_eq_iff hx).mp he.symm).symm⟩
  simpa only [one_add_genusOneFactor_sub_one] using
    tprod_one_add_ne_zero_of_summable hN (summable_norm_genusOneFactor_sub_one hLocal hSquare z)

private theorem mem_symmetricTruncation_of_local {points : Set ℝ} {R t : ℝ}
    (hLocal : (points ∩ Icc (-R) R).Finite) :
    t ∈ symmetricTruncation points R ↔ t ∈ points ∧ |t| < R := by
  have hF : (points ∩ {x : ℝ | |x| < R}).Finite := hLocal.subset fun x hx =>
    ⟨hx.1, abs_le.mp (le_of_lt hx.2)⟩
  rw [symmetricTruncation, dite_eq_left hF]
  exact hF.mem_toFinset

private theorem genusOneProduct_split {points : Set ℝ} {x : ℝ} (hx : x ∈ points)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hLocalT : ∀ R : ℝ, ((points \ {x}) ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun t : points => (((t : ℝ)⁻¹) ^ 2)))
    (hSquareT : Summable (fun t : (points \ {x} : Set ℝ) => (((t : ℝ)⁻¹) ^ 2))) (z : ℂ) :
    (∏' t : points, genusOneFactor (t : ℝ) z) =
      genusOneFactor x z * ∏' t : (points \ {x} : Set ℝ), genusOneFactor (t : ℝ) z := by
  classical
  have h := ((genusOneProduct_tendstoLocallyUniformly hLocal hSquare).tendstoLocallyUniformlyOn
    (s := (univ : Set ℂ))).tendsto_at (mem_univ z)
  have hT := ((genusOneProduct_tendstoLocallyUniformly hLocalT hSquareT).tendstoLocallyUniformlyOn
    (s := (univ : Set ℂ))).tendsto_at (mem_univ z)
  refine tendsto_nhds_unique h ((hT.const_mul (genusOneFactor x z)).congr' ?_)
  filter_upwards [eventually_gt_atTop |x|] with R hR
  have heq : symmetricTruncation points R = insert x (symmetricTruncation (points \ {x}) R) := by
    ext t
    rw [Finset.mem_insert, mem_symmetricTruncation_of_local (hLocal R),
      mem_symmetricTruncation_of_local (hLocalT R)]
    by_cases htx : t = x
    · subst t
      simp [hx, hR]
    · simp [htx]
  have hout : x ∉ symmetricTruncation (points \ {x}) R := by
    rw [mem_symmetricTruncation_of_local (hLocalT R)]
    simp
  change genusOneFactor x z * (∏ x ∈ symmetricTruncation (points \ {x}) R, genusOneFactor x z) =
    ∏ x ∈ symmetricTruncation points R, genusOneFactor x z
  rw [heq, Finset.prod_insert hout]

private theorem deriv_mul_linear_ne_zero {x : ℂ} {h : ℂ → ℂ} (hx₀ : x ≠ 0)
    (hh : DifferentiableAt ℂ h x) (hh₀ : h x ≠ 0) :
    deriv (fun z => (1 - z / x) * h z) x ≠ 0 := by
  have hLinear : HasDerivAt (fun z : ℂ => 1 - z / x) (-(1 : ℂ) / x) x := by
    simpa only [id, zero_sub, neg_div] using
      (hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_id x).div_const x)
  rw [(hLinear.fun_mul hh.hasDerivAt).deriv, div_self hx₀, sub_self, zero_mul, add_zero]
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hx₀) hh₀

/-- The pointwise real-zero determinant has a simple zero at every indexed point.
The omitted canonical product is holomorphic and nonzero at that point. -/
theorem simpleZeros_of_pointwise_genusOneProduct {points : Set ℝ} {f : ℂ → ℂ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun x : points => (((x : ℝ)⁻¹) ^ 2)))
    (hZero : 0 ∉ points) (γ : ℝ) (hf : ∀ z, f z = Complex.exp (-(γ : ℂ) * z) *
      ∏' x : points, genusOneFactor (x : ℝ) z) :
    ∀ x ∈ points, deriv f (x : ℂ) ≠ 0 := by
  intro x hx
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun he => hZero (he ▸ hx))
  let T : Set ℝ := points \ {x}
  have hLocalT (R : ℝ) : (T ∩ Icc (-R) R).Finite := (hLocal R).subset fun t ht =>
    ⟨ht.1.1, ht.2⟩
  let e (t : T) : points := ⟨t.1, t.2.1⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun y : points => (y : ℝ)) h)
  have hSquareT : Summable (fun t : T => (((t : ℝ)⁻¹) ^ 2)) := by
    have hComp := hSquare.comp_injective (i := e) he
    exact hComp.congr fun _ => rfl
  let g (z : ℂ) := ∏' t : T, genusOneFactor (t : ℝ) z
  let h (z : ℂ) := Complex.exp (-(γ : ℂ) * z) * Complex.exp (z / (x : ℂ)) * g z
  have hg : Differentiable ℂ g := differentiable_genusOneProduct hLocalT hSquareT
  have hExp : Differentiable ℂ (fun z : ℂ =>
      Complex.exp (-(γ : ℂ) * z) * Complex.exp (z / (x : ℂ))) := by
    fun_prop
  have hh : Differentiable ℂ h := hExp.fun_mul hg
  have hg₀ : g (x : ℂ) ≠ 0 := by
    apply genusOneProduct_ne_zero hLocalT hSquareT
    rintro ⟨t, ht, heq⟩
    exact ht.2 (Set.mem_singleton_iff.mpr (Complex.ofReal_injective heq))
  have hh₀ : h (x : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hg₀
  have hEq : f = fun z => (1 - z / (x : ℂ)) * h z := by
    funext z
    calc
      f z = Complex.exp (-(γ : ℂ) * z) * (genusOneFactor x z * g z) :=
        (hf z).trans (congrArg (fun t : ℂ => Complex.exp (-(γ : ℂ) * z) * t)
          (genusOneProduct_split hx hLocal hLocalT hSquare hSquareT z))
      _ = (1 - z / (x : ℂ)) * h z := by
        rw [genusOneFactor]
        dsimp only [h]
        ac_rfl
  rw [hEq]
  exact deriv_mul_linear_ne_zero hx₀ (hh (x : ℂ)) hh₀

/-- Positive-tilt reference input in the pointwise determinant form.
The finite coupling is Corollary 15 of Li–Valkó. The square-summable reciprocal
spectrum and pointwise product come from the Hilbert–Schmidt resolvent in (15). -/
def LiValkoPointwiseDeterminantReference : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 < δ →
    ∃ (Q : PhaseModel) (ξ : Q.Sample → ℂ → ℂ),
      IsPhaseModel Q β δ ∧ Nonempty (JacobiSecularCoupling β δ Q ξ) ∧
        (∀ᵐ ω ∂Q.law, Summable (fun x : phasePoints Q ω => (((x : ℝ)⁻¹) ^ 2)) ∧
          ∃ γ : ℝ, ∀ z, ξ ω z = Complex.exp (-(γ : ℂ) * z) *
            ∏' x : phasePoints Q ω, genusOneFactor (x : ℝ) z)

/-- Checking the canonical determinant's compact-uniform convergence and
simplicity upgrades the pointwise reference to the secular product input. -/
theorem liValkoSecularReference_of_pointwiseDeterminant
    (hRef : LiValkoPointwiseDeterminantReference) : LiValkoSecularReference := by
  intro β δ hβ hδ
  obtain ⟨Q, ξ, hQ, ⟨C⟩, hPointwise⟩ := hRef β δ hβ hδ
  refine ⟨Q, ξ, hQ, ⟨C⟩, ?_⟩
  rcases hQ with ⟨_, _, _, _, _, _, _, hLocal⟩
  have hBoth : ∀ᵐ ω ∂Q.law, (∀ x ∈ phasePoints Q ω, deriv (ξ ω) (x : ℂ) ≠ 0) ∧
      HasNormalizedGenusOneProduct (ξ ω) (phasePoints Q ω) := by
    filter_upwards [hPointwise, secular_at_zero_ae C, C.zeros, hLocal] with ω hDet h₀ hZeros hL
    obtain ⟨hSquare, γ, hFact⟩ := hDet
    have hNoZero : 0 ∉ phasePoints Q ω := by
      intro h
      have hm : (0 : ℂ) ∈ Complex.ofReal '' phasePoints Q ω := ⟨0, h, Complex.ofReal_zero⟩
      rw [← hZeros] at hm
      exact one_ne_zero (h₀.symm.trans hm)
    exact ⟨simpleZeros_of_pointwise_genusOneProduct hL.2 hSquare hNoZero γ hFact,
      hasNormalizedGenusOneProduct_of_pointwise hL.2 hSquare γ hFact⟩
  exact ⟨hBoth.mono fun _ h => h.1, hBoth.mono fun _ h => h.2⟩

/-- The arbitrary-realization zeta coupling from the pointwise operator
determinant and the real-zero Cartwright factorization. -/
theorem jacobiZetaCouplingExistence_of_liValkoPointwiseDeterminantReference
    (hRef : LiValkoPointwiseDeterminantReference) (hLevin : RealZeroCartwrightFactorization)
    (hUnique : phaseCountLawUnique) (hsharp : theorem2_11) : jacobiZetaCouplingExistence :=
  jacobiZetaCouplingExistence_of_liValkoSecularReference
    (liValkoSecularReference_of_pointwiseDeterminant hRef) hLevin hUnique hsharp

end SineBetaMom

end
