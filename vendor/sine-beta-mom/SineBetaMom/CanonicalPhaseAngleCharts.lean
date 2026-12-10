module

public import SineBetaMom.CanonicalPhaseAngleDifferential

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

noncomputable def canonicalPhaseAngleLeft (p : ℝ × ℝ) : ℝ := canonicalPhaseAngle p + 2 * Real.pi
noncomputable def canonicalPhaseAngleVerticalUpper (p : ℝ × ℝ) : ℝ := canonicalPhaseAngleVertical p + 2 * Real.pi

theorem canonicalPhaseAngleLeft_eq_two_arg {p : ℝ × ℝ} (hA : p.1 < 0) (hB : p.2 ≤ 0) :
    canonicalPhaseAngleLeft p = 2 * Complex.arg (canonicalPhaseStructure p) := by
  let q : ℝ × ℝ := (-p.1,-p.2)
  have h := canonicalPhaseAngle_eq_two_arg (p := q) (by dsimp [q]; linarith)
  have hQ : canonicalPhaseAngle q = canonicalPhaseAngle p := by simp [canonicalPhaseAngle,q]
  have hS : canonicalPhaseStructure q = -canonicalPhaseStructure p := by
    apply Complex.ext <;> simp [canonicalPhaseStructure,q]
  rw [hQ,hS] at h
  have hArg : Complex.arg (-canonicalPhaseStructure p) = Complex.arg (canonicalPhaseStructure p) - Real.pi := by
    apply Complex.arg_neg_eq_arg_sub_pi_iff.mpr
    by_cases hB₀ : p.2 = 0
    · exact Or.inr ⟨by simp [canonicalPhaseStructure,hB₀], hA⟩
    · exact Or.inl (by change 0 < -p.2; exact neg_pos.mpr (lt_of_le_of_ne hB hB₀))
  rw [hArg] at h
  unfold canonicalPhaseAngleLeft
  linarith

theorem canonicalPhaseAngleLeft_eq_two_arg_add_four_pi {p : ℝ × ℝ} (hA : p.1 < 0) (hB : 0 < p.2) :
    canonicalPhaseAngleLeft p = 2 * Complex.arg (canonicalPhaseStructure p) + 4 * Real.pi := by
  let q : ℝ × ℝ := (-p.1,-p.2)
  have h := canonicalPhaseAngle_eq_two_arg (p := q) (by dsimp [q]; linarith)
  have hQ : canonicalPhaseAngle q = canonicalPhaseAngle p := by simp [canonicalPhaseAngle,q]
  have hS : canonicalPhaseStructure q = -canonicalPhaseStructure p := by
    apply Complex.ext <;> simp [canonicalPhaseStructure,q]
  rw [hQ,hS,Complex.arg_neg_eq_arg_add_pi_of_im_neg (by change -p.2 < 0; linarith)] at h
  unfold canonicalPhaseAngleLeft
  linarith

theorem canonicalPhaseAngleVertical_eq_two_arg {p : ℝ × ℝ} (hB : 0 < p.2) :
    canonicalPhaseAngleVertical p = 2 * Complex.arg (canonicalPhaseStructure p) := by
  let z := canonicalPhaseStructure p
  have hz : z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    change -p.2 = 0 at hi
    linarith
  have hArgNeg : Complex.arg z < 0 := Complex.arg_neg_iff.mpr (by change -p.2 < 0; linarith)
  have hMul := Complex.arg_mul hz Complex.I_ne_zero (show Complex.arg z + Complex.arg Complex.I ∈ Ioc (-Real.pi) Real.pi by
    rw [Complex.arg_I]
    constructor <;> linarith [Complex.neg_pi_lt_arg z,Real.pi_pos])
  have hRe : 0 < (z * Complex.I).re := by simpa [z,canonicalPhaseStructure] using hB
  have hAbs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe)
  have hAtan := Real.arctan_tan (abs_lt.mp hAbs).1 (abs_lt.mp hAbs).2
  rw [Complex.tan_arg] at hAtan
  have hAtan' : Real.arctan (p.1 / p.2) = Complex.arg (z * Complex.I) := by
    simpa [z,canonicalPhaseStructure] using hAtan
  unfold canonicalPhaseAngleVertical
  rw [hAtan',hMul,Complex.arg_I]
  dsimp [z]
  ring

theorem canonicalPhaseAngleVerticalUpper_eq_two_arg {p : ℝ × ℝ} (hB : p.2 < 0) :
    canonicalPhaseAngleVerticalUpper p = 2 * Complex.arg (canonicalPhaseStructure p) := by
  let z := canonicalPhaseStructure p
  have hz : z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    change -p.2 = 0 at hi
    linarith
  have hArgNonneg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (by change 0 ≤ -p.2; linarith)
  have hMul := Complex.arg_mul hz (neg_ne_zero.mpr Complex.I_ne_zero)
    (show Complex.arg z + Complex.arg (-Complex.I) ∈ Ioc (-Real.pi) Real.pi by
      rw [Complex.arg_neg_I]
      constructor <;> linarith [Complex.arg_le_pi z,Real.pi_pos])
  have hRe : 0 < (z * (-Complex.I)).re := by simpa [z,canonicalPhaseStructure] using (neg_pos.mpr hB)
  have hAbs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe)
  have hAtan := Real.arctan_tan (abs_lt.mp hAbs).1 (abs_lt.mp hAbs).2
  rw [Complex.tan_arg] at hAtan
  have hAtan' : Real.arctan (p.1 / p.2) = Complex.arg (z * (-Complex.I)) := by
    simpa [z,canonicalPhaseStructure] using hAtan
  unfold canonicalPhaseAngleVerticalUpper canonicalPhaseAngleVertical
  rw [hAtan',hMul,Complex.arg_neg_I]
  dsimp [z]
  ring

theorem hasFDerivAt_canonicalPhaseAngleVertical {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    HasFDerivAt canonicalPhaseAngleVertical (canonicalPhaseAngleDifferential p) p := by
  have hX : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hY : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hInv := (hasDerivAt_inv hB).comp_hasFDerivAt p hY
  have h := (((hX.mul hInv).arctan).const_mul 2).sub_const Real.pi
  have hR : p.1 ^ (2 : ℕ) + p.2 ^ (2 : ℕ) ≠ 0 := (canonicalPhaseRadiusSq_pos_of_snd hB).ne'
  convert h using 1 <;> ext v <;>
    simp [canonicalPhaseAngleVertical, canonicalPhaseAngleDifferential, canonicalPhaseAngleGradient,
      canonicalPhaseRadiusSq, smul_eq_mul, div_eq_mul_inv] <;>
    field_simp [hB,hR] <;> ring

theorem hasFDerivAt_canonicalPhaseAngleLeft {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    HasFDerivAt canonicalPhaseAngleLeft (canonicalPhaseAngleDifferential p) p :=
  (hasFDerivAt_canonicalPhaseAngle hA).add_const _

theorem hasFDerivAt_canonicalPhaseAngleVerticalUpper {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    HasFDerivAt canonicalPhaseAngleVerticalUpper (canonicalPhaseAngleDifferential p) p :=
  (hasFDerivAt_canonicalPhaseAngleVertical hB).add_const _

theorem sin_canonicalPhaseAngleVertical {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    Real.sin (canonicalPhaseAngleVertical p) = -2 * p.1 * p.2 / canonicalPhaseRadiusSq p := by
  have hChart : canonicalPhaseAngleVertical p = -(canonicalPhaseAngle p.swap) - Real.pi := by
    unfold canonicalPhaseAngleVertical canonicalPhaseAngle
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  rw [hChart,Real.sin_sub,Real.sin_neg,Real.sin_pi,Real.cos_pi, sin_canonicalPhaseAngle hB]
  unfold canonicalPhaseRadiusSq
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

theorem cos_canonicalPhaseAngleVertical {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    Real.cos (canonicalPhaseAngleVertical p) = (p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ)) / canonicalPhaseRadiusSq p := by
  have hChart : canonicalPhaseAngleVertical p = -(canonicalPhaseAngle p.swap) - Real.pi := by
    unfold canonicalPhaseAngleVertical canonicalPhaseAngle
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  rw [hChart,Real.cos_sub,Real.cos_neg,Real.sin_pi,Real.cos_pi,cos_canonicalPhaseAngle hB]
  unfold canonicalPhaseRadiusSq
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

theorem contDiffAt_canonicalPhaseAngleVertical {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    ContDiffAt ℝ 2 canonicalPhaseAngleVertical p := by
  have h : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => 2 * Real.arctan (q.1 / q.2)) p := by
    simpa only [smul_eq_mul, Pi.div_apply] using!
      ContDiffAt.const_smul (2 : ℝ) ((contDiffAt_fst.div contDiffAt_snd hB).arctan)
  convert h.sub (contDiffAt_const (c := Real.pi)) using 1 <;> rfl

theorem contDiffAt_canonicalPhaseAngleLeft {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    ContDiffAt ℝ 2 canonicalPhaseAngleLeft p := by
  convert (contDiffAt_canonicalPhaseAngle hA).add (contDiffAt_const (c := 2 * Real.pi)) using 1 <;> rfl

theorem contDiffAt_canonicalPhaseAngleVerticalUpper {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    ContDiffAt ℝ 2 canonicalPhaseAngleVerticalUpper p := by
  convert (contDiffAt_canonicalPhaseAngleVertical hB).add (contDiffAt_const (c := 2 * Real.pi)) using 1 <;> rfl

@[simp] theorem sin_canonicalPhaseAngleLeft (p : ℝ × ℝ) :
    Real.sin (canonicalPhaseAngleLeft p) = Real.sin (canonicalPhaseAngle p) := by
  exact Real.sin_add_two_pi _

@[simp] theorem cos_canonicalPhaseAngleLeft (p : ℝ × ℝ) :
    Real.cos (canonicalPhaseAngleLeft p) = Real.cos (canonicalPhaseAngle p) := by
  exact Real.cos_add_two_pi _

@[simp] theorem sin_canonicalPhaseAngleVerticalUpper (p : ℝ × ℝ) :
    Real.sin (canonicalPhaseAngleVerticalUpper p) = Real.sin (canonicalPhaseAngleVertical p) := by
  exact Real.sin_add_two_pi _

@[simp] theorem cos_canonicalPhaseAngleVerticalUpper (p : ℝ × ℝ) :
    Real.cos (canonicalPhaseAngleVerticalUpper p) = Real.cos (canonicalPhaseAngleVertical p) := by
  exact Real.cos_add_two_pi _

theorem canonicalPhase_chart_cover {p : ℝ × ℝ} (hp : p ≠ 0) : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
  by_contra h
  push_neg at h
  exact hp (Prod.ext h.1 h.2)

theorem canonicalPhaseRadiusSq_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < canonicalPhaseRadiusSq p := by
  rcases canonicalPhase_chart_cover hp with hA | hB
  · exact canonicalPhaseRadiusSq_pos_of_fst hA
  · exact canonicalPhaseRadiusSq_pos_of_snd hB

end SineBetaMom

end
