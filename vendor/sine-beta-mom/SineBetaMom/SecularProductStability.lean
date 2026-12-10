module

public import SineBetaMom.SecularProductStabilityBounds
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem norm_mul_ofReal_sq (z : ℂ) (r : ℝ) :
    ‖z * (r : ℂ)‖^2 = ‖z‖^2 * r^2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For any indexed square-summable real reciprocal list, the genus-one
product converges uniformly on each compact set. -/
theorem hasProdUniformlyOn_reciprocalGenusOneFactor {ι : Type*} (r : ι → ℝ)
    (hSquare : Summable (fun i => (r i)^2)) {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z => reciprocalGenusOneFactor (r i) z)
      (fun z => ∏' i, reciprocalGenusOneFactor (r i) z) K := by
  obtain ⟨M₀,hM₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let M := max 0 M₀
  have hBound (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ M := (hM₀ z hz).trans (le_max_right ..)
  have hSmall : ∀ᶠ i : ι in cofinite, M^2 * (r i)^2 ≤ 1 :=
    ((hSquare.mul_left (M^2)).tendsto_cofinite_zero.eventually_le_const zero_lt_one)
  have hMajor : ∀ᶠ i : ι in cofinite, ∀ z ∈ K,
      ‖reciprocalGenusOneFactor (r i) z - 1‖ ≤ (3*M^2) * (r i)^2 := by
    filter_upwards [hSmall] with i hi z hz
    have hS : ‖z * (r i : ℂ)‖^2 ≤ M^2 * (r i)^2 := by
      rw [norm_mul_ofReal_sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBound z hz) 2) (sq_nonneg _)
    have hArg : ‖z * (r i : ℂ)‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      (by simpa only [one_pow] using hS.trans hi)
    exact (norm_primaryFactor_sub_one_le hArg).trans <|
      (mul_le_mul_of_nonneg_left hS (by norm_num)).trans_eq (by ring)
  have hCts (i : ι) : ContinuousOn (fun z => reciprocalGenusOneFactor (r i) z - 1) K := by
    unfold reciprocalGenusOneFactor
    fun_prop
  have hProd := Summable.hasProdUniformlyOn_one_add hK (hSquare.mul_left (3*M^2)) hMajor hCts
  have he (i : ι) (z : ℂ) :
      1 + (reciprocalGenusOneFactor (r i) z - 1) = reciprocalGenusOneFactor (r i) z := by ring
  simpa only [he] using hProd

theorem multipliable_reciprocalGenusOneFactor {ι : Type*} (r : ι → ℝ)
    (hSquare : Summable (fun i => (r i)^2)) (z : ℂ) :
    Multipliable (fun i => reciprocalGenusOneFactor (r i) z) :=
  ((hasProdUniformlyOn_reciprocalGenusOneFactor r hSquare isCompact_singleton).hasProd
    (mem_singleton z)).multipliable

theorem reciprocalGenusOneProduct_finset_tendstoLocallyUniformly {ι : Type*} (r : ι → ℝ)
    (hSquare : Summable (fun i => (r i)^2)) :
    TendstoLocallyUniformly
      (fun F : Finset ι => fun z => ∏ i ∈ F, reciprocalGenusOneFactor (r i) z)
      (fun z => ∏' i, reciprocalGenusOneFactor (r i) z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  exact fun K hK => (hasProdUniformlyOn_reciprocalGenusOneFactor r hSquare hK).tendstoUniformlyOn

theorem continuous_reciprocalGenusOneProduct {ι : Type*} (r : ι → ℝ)
    (hSquare : Summable (fun i => (r i)^2)) :
    Continuous (fun z => ∏' i, reciprocalGenusOneFactor (r i) z) := by
  apply (reciprocalGenusOneProduct_finset_tendstoLocallyUniformly r hSquare).continuous
  exact (Eventually.of_forall fun _ => by
    apply continuous_finsetProd
    intro i _
    unfold reciprocalGenusOneFactor
    fun_prop).frequently

theorem differentiable_reciprocalGenusOneProduct {ι : Type*} (r : ι → ℝ)
    (hSquare : Summable (fun i => (r i)^2)) :
    Differentiable ℂ (fun z => ∏' i, reciprocalGenusOneFactor (r i) z) := by
  have h := (reciprocalGenusOneProduct_finset_tendstoLocallyUniformly r hSquare).tendstoLocallyUniformlyOn
    (s := (univ : Set ℂ))
  apply differentiableOn_univ.mp (h.differentiableOn ?_ isOpen_univ)
  exact Eventually.of_forall fun F => by
    apply Differentiable.differentiableOn
    apply Differentiable.fun_finsetProd
    intro i _
    unfold reciprocalGenusOneFactor
    fun_prop

theorem summable_sq_sub_of_summable_sq {ι : Type*} {r s : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) (hs : Summable (fun i => (s i)^2)) :
    Summable (fun i => (r i - s i)^2) :=
  ((hr.mul_left 2).add (hs.mul_left 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => by nlinarith [sq_nonneg (r i + s i)])

private theorem norm_reciprocalGenusOneProduct_sub_le {ι : Type*} {r s : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) (hs : Summable (fun i => (s i)^2))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hrB : (∑' i, (r i)^2) ≤ B) (hsB : (∑' i, (s i)^2) ≤ B)
    (hSmall : M^2 * ∑' i, (r i - s i)^2 ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ M) :
    ‖(∏' i, reciprocalGenusOneFactor (r i) z) - (∏' i, reciprocalGenusOneFactor (s i) z)‖ ≤
      (Real.exp (M^2*B) * (Real.exp (M*√B) * (2+M*√B) * M^2) * √(4*B)) *
        √(∑' i, (r i - s i)^2) := by
  classical
  let P (i : ι) := |r i|+|s i|
  let Q (i : ι) := |r i-s i|
  let E := ∑' i, (r i-s i)^2
  let L := Real.exp (M*√B) * (2+M*√B)
  let C (i : ι) := (M^2/2) * ((r i)^2 + (s i)^2)
  let A (i : ι) : ℂ := z * (r i : ℂ)
  let D (i : ι) : ℂ := z * (s i : ℂ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hd := summable_sq_sub_of_summable_sq hr hs
  have hNorm {p : ι → ℝ} (hp : Summable (fun i => (p i)^2))
      (hpB : (∑' i, (p i)^2) ≤ B) (i : ι) :
      ‖z*(p i : ℂ)‖ ≤ M*√B := by
    have hValue : (p i)^2 ≤ B := (hp.le_tsum i (fun j _ => sq_nonneg (p j))).trans hpB
    have hAbs : |p i| ≤ √B := (Real.le_sqrt (abs_nonneg _) hB).mpr
      (by simpa only [sq_abs] using hValue)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hz hAbs (abs_nonneg _) hM
  have hSub (i : ι) : A i-D i = z*((r i-s i : ℝ):ℂ) := by
    dsimp [A,D]
    push_cast
    ring
  have hBoundSmall (i : ι) : ‖A i-D i‖ ≤ 1 := by
    have hi : (r i-s i)^2 ≤ E := hd.le_tsum i (fun j _ => sq_nonneg _)
    have h : ‖A i-D i‖^2 ≤ 1 := by
      rw [hSub, norm_mul_ofReal_sq]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) hi
        (sq_nonneg _) (sq_nonneg _)).trans hSmall
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h)
  have hDiff (i : ι) :
      ‖reciprocalGenusOneFactor (r i) z - reciprocalGenusOneFactor (s i) z‖ ≤
        (L*M^2)*(P i*Q i) := by
    change ‖(1-A i)*Complex.exp (A i) - (1-D i)*Complex.exp (D i)‖ ≤ _
    refine (norm_primaryFactor_sub_le (hNorm hr hrB i) (hNorm hs hsB i) (hBoundSmall i)).trans ?_
    change L*((‖A i‖+‖D i‖)*‖A i-D i‖) ≤ _
    rw [hSub]
    simp only [A,D,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ = (L*‖z‖^2)*(P i*Q i) := by dsimp [P,Q]; ring
      _ ≤ _ := by gcongr
  have hFactor {p : ι → ℝ} (hp : ∀ i, (p i)^2 ≤ (r i)^2+(s i)^2) (i : ι) :
      ‖reciprocalGenusOneFactor (p i) z‖ ≤ Real.exp (C i) := by
    refine (norm_primaryFactor_le_exp_sq_half _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul_ofReal_sq]
    dsimp [C]
    have h := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) (hp i)
      (sq_nonneg _) (sq_nonneg M)
    linarith only [h]
  have hFinset (F : Finset ι) :
      ‖(∏ i ∈ F, reciprocalGenusOneFactor (r i) z) -
          (∏ i ∈ F, reciprocalGenusOneFactor (s i) z)‖ ≤
        (Real.exp (M^2*B) * (L*M^2) * √(4*B)) * √E := by
    have hrF := (hr.sum_le_tsum F fun _ _ => sq_nonneg _).trans hrB
    have hsF := (hs.sum_le_tsum F fun _ _ => sq_nonneg _).trans hsB
    have hSumC : (∑ i ∈ F, C i) ≤ M^2*B := by
      simp only [C, ← Finset.mul_sum, Finset.sum_add_distrib]
      calc
        _ ≤ (M^2/2)*(2*B) := mul_le_mul_of_nonneg_left (by linarith only [hrF,hsF]) (by positivity)
        _ = _ := by ring
    have hSumP : (∑ i ∈ F, (P i)^2) ≤ 4*B := by
      calc
        _ ≤ ∑ i ∈ F, (2*(r i)^2 + 2*(s i)^2) := by
          apply Finset.sum_le_sum
          intro i _
          dsimp [P]
          nlinarith only [sq_nonneg (|r i|-|s i|), sq_abs (r i), sq_abs (s i)]
        _ = 2*(∑ i ∈ F, (r i)^2)+2*(∑ i ∈ F, (s i)^2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by linarith only [hrF,hsF]
    have hSumQ : (∑ i ∈ F, (Q i)^2) ≤ E := by
      dsimp [Q]
      simp only [sq_abs]
      exact hd.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hPQ : (∑ i ∈ F, P i*Q i) ≤ √(4*B)*√E :=
      (Real.sum_mul_le_sqrt_mul_sqrt F P Q).trans (mul_le_mul (Real.sqrt_le_sqrt hSumP)
        (Real.sqrt_le_sqrt hSumQ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hSumDiff :
        (∑ i ∈ F, ‖reciprocalGenusOneFactor (r i) z - reciprocalGenusOneFactor (s i) z‖) ≤
          (L*M^2)*(√(4*B)*√E) := by
      calc
        _ ≤ ∑ i ∈ F, (L*M^2)*(P i*Q i) := Finset.sum_le_sum fun i _ => hDiff i
        _ = (L*M^2)*(∑ i ∈ F, P i*Q i) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hPQ (by positivity)
    have hMain := norm_finsetProd_sub_finsetProd_le_exp_sum_mul_sum F
      (fun i => reciprocalGenusOneFactor (r i) z) (fun i => reciprocalGenusOneFactor (s i) z) C
      (fun i _ => by dsimp [C]; positivity)
      (fun i _ => hFactor (fun j => le_add_of_nonneg_right (sq_nonneg (s j))) i)
      (fun i _ => hFactor (fun j => le_add_of_nonneg_left (sq_nonneg (r j))) i)
    calc
      _ ≤ _ := hMain
      _ ≤ Real.exp (M^2*B) * ((L*M^2)*(√(4*B)*√E)) :=
        mul_le_mul (Real.exp_le_exp.mpr hSumC) hSumDiff
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by ring
  have hR := (multipliable_reciprocalGenusOneFactor r hr z).hasProd
  have hS := (multipliable_reciprocalGenusOneFactor s hs z).hasProd
  exact le_of_tendsto ((hR.sub hS).norm) (Eventually.of_forall hFinset)

/-- Convergence of indexed reciprocal spectra in squared ℓ² distance gives
compact-uniform convergence of their genus-one products. -/
theorem reciprocalGenusOneProduct_tendstoLocallyUniformly {ι κ : Type*} {l : Filter κ}
    {r : κ → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ n, Summable (fun i => (r n i)^2)) (hs : Summable (fun i => (s i)^2))
    (h₂ : Tendsto (fun n => ∑' i, (r n i-s i)^2) l (𝓝 0)) :
    TendstoLocallyUniformly (fun n z => ∏' i, reciprocalGenusOneFactor (r n i) z)
      (fun z => ∏' i, reciprocalGenusOneFactor (s i) z) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨M₀,hM₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left ..
  let A := ∑' i, (s i)^2
  have hA : 0 ≤ A := tsum_nonneg (fun _ => sq_nonneg _)
  let B := 2*(1+A)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A ≤ B := by dsimp [B]; linarith only [hA]
  let E (n : κ) := ∑' i, (r n i-s i)^2
  have h_rB : ∀ᶠ n in l, (∑' i, (r n i)^2) ≤ B := by
    filter_upwards [h₂.eventually_le_const zero_lt_one] with n hn
    have hD := summable_sq_sub_of_summable_sq (hr n) hs
    have h := (hr n).tsum_le_tsum (fun i => by
      show (r n i)^2 ≤ 2*(r n i-s i)^2 + 2*(s i)^2
      nlinarith only [sq_nonneg ((r n i-s i)-s i)]) ((hD.mul_left 2).add (hs.mul_left 2))
    rw [Summable.tsum_add (hD.mul_left 2) (hs.mul_left 2), tsum_mul_left, tsum_mul_left] at h
    exact h.trans (by dsimp [B,A]; linarith only [hn])
  have h_small : ∀ᶠ n in l, M^2*E n ≤ 1 := by
    have h : Tendsto (fun n => M^2*E n) l (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h₂
    exact h.eventually_le_const zero_lt_one
  let C := Real.exp (M^2*B) * (Real.exp (M*√B) * (2+M*√B) * M^2) * √(4*B)
  have hLimit : Tendsto (fun n => C*√(E n)) l (𝓝 0) := by
    have hS : Tendsto (fun n => √(E n)) l (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h₂
    simpa only [mul_zero] using tendsto_const_nhds.mul hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h_rB, h_small, hLimit.eventually_lt_const hε] with n hn hSmall hnε z hz
  rw [dist_comm, dist_eq_norm]
  exact (norm_reciprocalGenusOneProduct_sub_le (hr n) hs hB hM hn hAB hSmall
    ((hM₀ z hz).trans (le_max_right ..))).trans_lt hnε

/-- Li–Valkó's secular normalization in terms of an arbitrary indexed
reciprocal spectrum and real integral trace. -/
noncomputable def normalizedReciprocalSecular {ι : Type*} (r : ι → ℝ) (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ)*z) * ∏' i, reciprocalGenusOneFactor (r i) z

private theorem traceExp_tendstoLocallyUniformly {κ : Type*} {l : Filter κ}
    {γ : κ → ℝ} {g : ℝ} (hγ : Tendsto γ l (𝓝 g)) :
    TendstoLocallyUniformly (fun n (z : ℂ) => Complex.exp (-(γ n : ℂ)*z))
      (fun z => Complex.exp (-(g : ℂ)*z)) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hLinear : TendstoUniformlyOn (fun n (z : ℂ) => -(γ n : ℂ)*z)
      (fun z => -(g : ℂ)*z) l K := by
    have hScalar : Tendsto (fun n => |γ n - g| * M) l (𝓝 0) := by
      have hDiff : Tendsto (fun n => γ n-g) l (𝓝 0) := by
        simpa only [sub_self] using (hγ.sub_const g)
      simpa only [Function.comp_def, abs_zero, zero_mul] using
        (continuous_abs.continuousAt.tendsto.comp hDiff).mul_const M
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hScalar.eventually_lt_const hε] with n hn z hz
    rw [dist_eq_norm, show -(g:ℂ)*z - -(γ n:ℂ)*z = ((γ n-g : ℝ):ℂ)*z by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg _)).trans_lt hn
  have hUpper : BddAbove ((fun z : ℂ => (-(g : ℂ)*z).re) '' K) := by
    refine ⟨|g| * M, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg _)
  exact hLinear.comp_cexp hUpper

/-- The qualitative compact-open consequence of Li–Valkó Proposition 2.
It applies after the reciprocal spectral comparison and integral trace
convergence have been established. -/
theorem normalizedReciprocalSecular_tendstoLocallyUniformly {ι κ : Type*} {l : Filter κ}
    {r : κ → ι → ℝ} {s : ι → ℝ} {γ : κ → ℝ} {g : ℝ}
    (hr : ∀ n, Summable (fun i => (r n i)^2)) (hs : Summable (fun i => (s i)^2))
    (h₂ : Tendsto (fun n => ∑' i, (r n i-s i)^2) l (𝓝 0))
    (hTrace : Tendsto γ l (𝓝 g)) :
    TendstoLocallyUniformly (fun n => normalizedReciprocalSecular (r n) (γ n))
      (normalizedReciprocalSecular s g) l := by
  exact (traceExp_tendstoLocallyUniformly hTrace).mul₀
    (reciprocalGenusOneProduct_tendstoLocallyUniformly hr hs h₂) (by fun_prop)
    (continuous_reciprocalGenusOneProduct s hs)

@[simp] theorem normalizedReciprocalSecular_zero {ι : Type*} (r : ι → ℝ) (γ : ℝ) :
    normalizedReciprocalSecular r γ 0 = 1 := by simp [normalizedReciprocalSecular, reciprocalGenusOneFactor]

theorem differentiable_normalizedReciprocalSecular {ι : Type*} (r : ι → ℝ)
    (hSquare : Summable (fun i => (r i)^2)) (γ : ℝ) :
    Differentiable ℂ (normalizedReciprocalSecular r γ) := by
  unfold normalizedReciprocalSecular
  exact Differentiable.mul (by fun_prop) (differentiable_reciprocalGenusOneProduct r hSquare)

theorem normalizedReciprocalSecular_im_ofReal {ι : Type*} (r : ι → ℝ)
    (hSquare : Summable (fun i => (r i)^2)) (γ x : ℝ) :
    (normalizedReciprocalSecular r γ (x : ℂ)).im = 0 := by
  have hP := (multipliable_reciprocalGenusOneFactor r hSquare (x : ℂ)).hasProd
  have hT := (Complex.continuous_im.continuousAt.tendsto).comp hP
  have hf : (Complex.im ∘ fun F : Finset ι => ∏ i ∈ F, reciprocalGenusOneFactor (r i) (x : ℂ)) =
      fun _ => 0 := by
    funext F
    change (∏ i ∈ F, reciprocalGenusOneFactor (r i) (x : ℂ)).im = 0
    have hC : (∏ i ∈ F, reciprocalGenusOneFactor (r i) (x : ℂ)) =
        ((∏ i ∈ F, (1-x*r i)*Real.exp (x*r i) : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_exp]
      rfl
    rw [hC, Complex.ofReal_im]
  rw [hf] at hT
  have hReal : (∏' i, reciprocalGenusOneFactor (r i) (x : ℂ)).im = 0 :=
    tendsto_nhds_unique hT tendsto_const_nhds
  have hExp : (Complex.exp (-(γ : ℂ)*(x : ℂ))).im = 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_im]
  rw [normalizedReciprocalSecular, Complex.mul_im, hReal, hExp, mul_zero, zero_mul, add_zero]

/-- Reindex the reciprocal list by the actual zero set, when the spectrum
is simple and has a chosen enumeration. -/
theorem normalizedReciprocalSecular_eq_genusOnePointwise {ι : Type*} {points : Set ℝ}
    (e : ι ≃ points) (γ : ℝ) (z : ℂ) :
    normalizedReciprocalSecular (fun i => (((e i : points) : ℝ)⁻¹)) γ z =
      Complex.exp (-(γ : ℂ)*z) * ∏' x : points, genusOneFactor (x : ℝ) z := by
  unfold normalizedReciprocalSecular
  simp only [reciprocalGenusOneFactor_inv_eq_genusOneFactor]
  exact congrArg (Complex.exp (-(γ : ℂ)*z) * ·) (e.tprod_eq fun x : points => genusOneFactor (x : ℝ) z)

theorem hasNormalizedGenusOneProduct_normalizedReciprocalSecular {ι : Type*} {points : Set ℝ}
    (e : ι ≃ points) (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hSquare : Summable (fun i => (((e i : points) : ℝ)⁻¹)^2)) (γ : ℝ) :
    HasNormalizedGenusOneProduct (normalizedReciprocalSecular (fun i => (((e i : points) : ℝ)⁻¹)) γ)
      points := by
  have hSquare' : Summable (fun x : points => (((x : ℝ)⁻¹)^2)) := by
    simpa only [Function.comp_def, e.apply_symm_apply] using hSquare.comp_injective e.symm.injective
  exact hasNormalizedGenusOneProduct_of_pointwise hLocal hSquare' γ
    (normalizedReciprocalSecular_eq_genusOnePointwise e γ)

end SineBetaMom

end
