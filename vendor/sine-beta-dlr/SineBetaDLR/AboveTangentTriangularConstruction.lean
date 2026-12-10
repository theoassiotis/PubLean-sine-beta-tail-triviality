module

public import SineBetaDLR.AboveTangentTriangularBox

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR

noncomputable section

private def boxHeadMarginal {X : Type*} {n : ℕ} (a b : ℝ)
    (f : X → (Fin (n + 1) → ℝ) → ℝ) (p : X) (x : ℝ) : ℝ :=
  ∫ y, f p (Fin.cons x y) ∂transportBoxVolume n a b

private theorem continuous_boxHeadMarginal {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] {n : ℕ} {a b : ℝ}
    {f : X → (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (boxHeadMarginal a b f)) := by
  change Continuous (fun p : X × ℝ =>
    ∫ y in transportBox n a b, f p.1 (Fin.cons p.2 y))
  apply continuous_parametric_integral_of_continuous _ (isCompact_transportBox n a b)
  exact hf.comp (continuous_fst.fst.prodMk
    (continuous_transportCons continuous_fst.snd continuous_snd))

private theorem boxHeadMarginal_pos {X : Type*} [TopologicalSpace X]
    {n : ℕ} {a b : ℝ} (hab : a < b) {f : X → (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hfp : ∀ p x, 0 < f p x) (p : X) (x : ℝ) :
    0 < boxHeadMarginal a b f p x :=
  integral_transportBoxVolume_pos hab
    (((hf.uncurry_left p).comp (continuous_transportCons continuous_const continuous_id)).continuousOn)
    (fun _ _ => hfp p _)

private theorem transportBoxVolume_zero_eq_dirac {a b : ℝ} (x : Fin 0 → ℝ) :
    transportBoxVolume 0 a b = Measure.dirac x := by
  rw [transportBoxVolume_eq_pi, Measure.pi_of_empty _ x]

universe u

/-- Finite products of scalar CDF rearrangements on conditional densities.
The two marginals and the product of diagonal derivatives are exact. -/
theorem nonempty_boxDensityTriangularTransport (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ {X : Type u} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
      {f g : X → (Fin n → ℝ) → ℝ},
      Continuous (Function.uncurry f) → Continuous (Function.uncurry g) →
      (∀ p x, 0 < f p x) → (∀ p x, 0 < g p x) →
      (∀ p, (∫ x, f p x ∂transportBoxVolume n a b) =
        ∫ x, g p x ∂transportBoxVolume n a b) →
      Nonempty (BoxDensityTriangularTransport a b f g) := by
  induction n with
  | zero =>
      intro X _ _ _ f g hf hg hfp hgp hm
      have heq (p : X) (x : Fin 0 → ℝ) : f p x = g p x := by
        simpa only [transportBoxVolume_zero_eq_dirac x,
          integral_dirac] using hm p
      exact ⟨⟨fun _ x => x, fun _ _ _ => 1, continuous_snd, continuous_const,
        fun _ _ hx => hx, fun _ _ _ i => Fin.elim0 i, fun _ _ _ i => Fin.elim0 i,
        fun _ _ _ i => Fin.elim0 i, fun p x _ => by simp [heq p x], fun p H _ => by simp_rw [heq p]⟩⟩
  | succ n ih =>
      intro X _ _ _ f g hf hg hfp hgp hm
      let F := boxHeadMarginal a b f
      let G := boxHeadMarginal a b g
      have hF : Continuous (Function.uncurry F) := continuous_boxHeadMarginal hf
      have hG : Continuous (Function.uncurry G) := continuous_boxHeadMarginal hg
      have hFp : ∀ p x, 0 < F p x := boxHeadMarginal_pos hab hf hfp
      have hGp : ∀ p x, 0 < G p x := boxHeadMarginal_pos hab hg hgp
      have hMass (p : X) : (∫ x in a..b, F p x) = ∫ x in a..b, G p x := by
        rw [intervalIntegral_eq_transportBoxCoordinate hab.le,
          intervalIntegral_eq_transportBoxCoordinate hab.le]
        exact (integral_transportBoxVolume_cons (hf.uncurry_left p).continuousOn).symm.trans
          ((hm p).trans (integral_transportBoxVolume_cons (hg.uncurry_left p).continuousOn))
      let t (p : X) : ℝ ≃o ℝ := intervalDensityTransport hab.le
        (hF.uncurry_left p).continuousOn (hG.uncurry_left p).continuousOn
        (fun x _ => hFp p x) (fun x _ => hGp p x)
      have ht : Continuous (fun p : X × ℝ => t p.1 p.2) :=
        continuous_densityTransport_parametric hab.le hF hG (fun p x _ => hFp p x)
          (fun p x _ => hGp p x)
      have ht₁ (p : X) : t p a = a := intervalDensityTransport_left
      have ht₂ (p : X) : t p b = b := intervalDensityTransport_right (hMass p)
      have htBox (p : X) : MapsTo (t p) (Icc a b) (Icc a b) := by
        intro x hx
        exact ⟨by simpa only [ht₁ p] using (t p).monotone hx.1,
          by simpa only [ht₂ p] using (t p).monotone hx.2⟩
      let f' (p : X × ℝ) (y : Fin n → ℝ) := f p.1 (Fin.cons p.2 y) / F p.1 p.2
      let g' (p : X × ℝ) (y : Fin n → ℝ) := g p.1 (Fin.cons (t p.1 p.2) y) / G p.1 (t p.1 p.2)
      have hf' : Continuous (Function.uncurry f') := by
        apply Continuous.div
        · exact hf.comp (continuous_fst.fst.prodMk (continuous_transportCons continuous_fst.snd continuous_snd))
        · exact hF.comp continuous_fst
        · exact fun p => (hFp p.1.1 p.1.2).ne'
      have hg' : Continuous (Function.uncurry g') := by
        apply Continuous.div
        · exact hg.comp (continuous_fst.fst.prodMk
            (continuous_transportCons (ht.comp continuous_fst) continuous_snd))
        · exact hG.comp (continuous_fst.fst.prodMk (ht.comp continuous_fst))
        · exact fun p => (hGp p.1.1 _).ne'
      have hf'p (p : X × ℝ) (y : Fin n → ℝ) : 0 < f' p y :=
        div_pos (hfp p.1 _) (hFp p.1 p.2)
      have hg'p (p : X × ℝ) (y : Fin n → ℝ) : 0 < g' p y :=
        div_pos (hgp p.1 _) (hGp p.1 _)
      have hf'Norm (p : X × ℝ) : (∫ y, f' p y ∂transportBoxVolume n a b) = 1 := by
        rw [show f' p = _ from rfl, integral_div]
        exact div_self (hFp p.1 p.2).ne'
      have hg'Norm (p : X × ℝ) : (∫ y, g' p y ∂transportBoxVolume n a b) = 1 := by
        rw [show g' p = _ from rfl, integral_div]
        exact div_self (hGp p.1 _).ne'
      obtain ⟨S⟩ := ih hf' hg' hf'p hg'p (fun p => (hf'Norm p).trans (hg'Norm p).symm)
      let T (p : X) (x : Fin (n+1) → ℝ) :=
        Fin.cons (α := fun _ => ℝ) (t p (x 0)) (S.toFun (p, x 0) (Fin.tail x))
      let D (p : X) (x : Fin (n+1) → ℝ) :=
        Fin.cons (α := fun _ => ℝ) (F p (x 0) / G p (t p (x 0))) (S.diagonal (p, x 0) (Fin.tail x))
      let head (s : X × (Fin (n+1) → ℝ)) := (s.1, s.2 0)
      let tail (s : X × (Fin (n+1) → ℝ)) := (head s, Fin.tail s.2)
      have hHead : Continuous head := continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
      have hTailValue : Continuous (fun s : X × (Fin (n+1) → ℝ) => Fin.tail s.2) := by
        apply continuous_pi
        intro i
        change Continuous ((fun x : Fin (n+1) → ℝ => x i.succ) ∘ Prod.snd)
        exact (continuous_apply i.succ).comp continuous_snd
      have hTail : Continuous tail := hHead.prodMk hTailValue
      have htL := ht.comp hHead
      have htR := S.continuous_toFun.comp hTail
      have hFL := hF.comp hHead
      have hGL := hG.comp (continuous_fst.prodMk htL)
      have hdL := hFL.div hGL (fun s => (hGp s.1 _).ne')
      have hdR := S.continuous_diagonal.comp hTail
      have hT := continuous_transportCons htL htR
      have hD := continuous_transportCons hdL hdR
      change Continuous (Function.uncurry T) at hT
      change Continuous (Function.uncurry D) at hD
      refine ⟨⟨T, D, hT, hD, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro p x hx
        exact mem_transportBox_cons.mpr ⟨htBox p (mem_transportBox.mp hx 0),
          S.mapsTo_box (p, x 0) (mem_transportBox.mpr fun i => mem_transportBox.mp hx i.succ)⟩
      · intro p x hx i hi
        refine Fin.cases ?_ (fun j => ?_) i hi
        · intro hend
          change t p (x 0) = x 0
          rcases hend with he | he
          · rw [he, ht₁ p]
          · rw [he, ht₂ p]
        · intro hend
          exact S.endpoint (p, x 0) (Fin.tail x)
            (mem_transportBox.mpr fun j => mem_transportBox.mp hx j.succ) _ hend
      · intro p x hx i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact div_pos (hFp p _) (hGp p _)
        · exact S.diagonal_pos (p, x 0) (Fin.tail x)
            (mem_transportBox.mpr fun j => mem_transportBox.mp hx j.succ) _
      · intro p x hx i hi
        refine Fin.cases ?_ (fun j => ?_) i hi
        · intro _hxi
          have hd := hasDerivAt_intervalDensityTransport
            (hf := (hF.uncurry_left p).continuousOn) (hg := (hG.uncurry_left p).continuousOn)
            (hfp := fun x _ => hFp p x) (hgp := fun x _ => hGp p x) (hab := hab.le) (x 0)
          rw [intervalDensityExtension_eq (mem_transportBox.mp hx 0),
            intervalDensityExtension_eq (htBox p (mem_transportBox.mp hx 0))] at hd
          change HasDerivAt (fun z => t p ((Function.update x 0 z) 0))
            (F p (x 0) / G p (t p (x 0))) (x 0)
          simpa only [Function.update_self] using hd
        · intro hj
          have hd := S.hasDerivAt_diagonal (p, x 0) (Fin.tail x)
            (mem_transportBox.mpr fun k => mem_transportBox.mp hx k.succ) j hj
          change HasDerivAt
            (fun z => S.toFun (p, (Function.update x j.succ z) 0)
              (Fin.tail (Function.update x j.succ z)) j)
            (S.diagonal (p, x 0) (Fin.tail x) j) (x j.succ)
          simpa only [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail] using hd
      · intro p x hx
        have hc := S.density_identity (p, x 0) (Fin.tail x)
          (mem_transportBox.mpr fun j => mem_transportBox.mp hx j.succ)
        change g p (T p x) / G p (t p (x 0)) *
            (∏ j, S.diagonal (p, x 0) (Fin.tail x) j) =
          f p (Fin.cons (x 0) (Fin.tail x)) / F p (x 0) at hc
        rw [Fin.cons_self_tail] at hc
        rw [Fin.prod_univ_succ]
        simp only [D, Fin.cons_zero, Fin.cons_succ]
        calc
          _ = F p (x 0) * (g p (T p x) / G p (t p (x 0)) *
              (∏ j, S.diagonal (p, x 0) (Fin.tail x) j)) := by ring
          _ = f p x := by rw [hc, mul_div_cancel₀ _ (hFp p _).ne']
      · intro p H hH
        let J (x : ℝ) := (∫ y, H (Fin.cons x y) * g p (Fin.cons x y)
          ∂transportBoxVolume n a b) / G p x
        have hJ : Continuous J := by
          apply Continuous.div _ (hG.uncurry_left p) (fun x => (hGp p x).ne')
          apply continuous_parametric_integral_of_continuous _ (isCompact_transportBox n a b)
          exact (hH.mul (hg.uncurry_left p)).comp
            (continuous_transportCons continuous_fst continuous_snd)
        have hPull (x : ℝ) : (∫ y, H (T p (Fin.cons x y)) * f p (Fin.cons x y)
            ∂transportBoxVolume n a b) = J (t p x) * F p x := by
          have hI := S.integral_transport (p, x) (fun y => H (Fin.cons (t p x) y))
            (hH.comp (continuous_transportCons continuous_const continuous_id))
          have hI' : (∫ y, H (T p (Fin.cons x y)) * f p (Fin.cons x y)
            ∂transportBoxVolume n a b) / F p x = J (t p x) := by
            simpa only [T, J, f', g', Fin.cons_zero, Fin.tail_cons, ← mul_div_assoc,
              integral_div] using hI
          exact (div_eq_iff (hFp p x).ne').mp hI'
        have hA : Continuous (fun x => H (T p x) * f p x) :=
          (hH.comp (hT.uncurry_left p)).mul (hf.uncurry_left p)
        have hB : Continuous (fun x => H x * g p x) := hH.mul (hg.uncurry_left p)
        rw [integral_transportBoxVolume_cons hA.continuousOn,
          integral_transportBoxVolume_cons hB.continuousOn]
        simp_rw [hPull]
        rw [← intervalIntegral_eq_transportBoxCoordinate hab.le (fun x => J (t p x) * F p x),
          intervalDensityTransport_integral (hMass p) hJ.continuousOn,
          intervalIntegral_eq_transportBoxCoordinate hab.le]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          div_mul_cancel₀ _ (hGp p x).ne'

end

end SineBetaDLR

end
