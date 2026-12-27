module

public import Torus.Matter

@[expose] public section

/-! In the basis of opposite charges, J conjugates each component and
reverses its indices. Each symplectic index contributes a sign. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.VI
set_option maxHeartbeats 1000000

def rev : Components ≃ Components :=
  Equiv.sumCongr ((barEquiv 4).prodCongr (barEquiv 3))
    ((barEquiv 4).prodCongr ((barEquiv 4).prodCongr (barEquiv 4)))

def phase : Components → ℂ
| .inl (p,_) => sign true p
| .inr (p,q,r) => sign true p * sign true q * sign true r

theorem phase_rev (i : Components) : phase (rev i) = -phase i := by
  rcases i with (⟨p,q⟩|⟨p,q,r⟩) <;> simp [rev,phase,sign_bar]

theorem phase_sq (i : Components) : phase i * phase i = 1 := by
  rcases i with (⟨p,q⟩|⟨p,q,r⟩)
  · simp [phase]
  · simp only [phase, mul_mul_mul_comm (sign true p * sign true q) (sign true r),
      mul_mul_mul_comm (sign true p) (sign true q), sign_mul_sign, mul_one]

theorem phase_conj (i : Components) : conj (phase i) = phase i := by
  rcases i with (⟨p,q⟩|⟨p,q,r⟩) <;> simp [phase]

def jThree (x : Three) (p q r : P) :=
  sign true p * sign true q * sign true r * conj (x (barIdx p) (barIdx q) (barIdx r))

theorem primitive_j {x : Three} (h : Primitive x) : Primitive (jThree x) := by
  refine ⟨⟨?_,?_⟩,fun r => ?_⟩
  · intro p q r
    unfold jThree
    rw [h.1.1 (barIdx p) (barIdx q),map_neg]; ring
  · intro p q r
    unfold jThree
    rw [h.1.2 (barIdx p) (barIdx q),map_neg]; ring
  · have e : contract (jThree x) r = sign true r * conj (contract x (barIdx r)) := by
      simp only [contract,jThree,map_sum,map_mul,conj_sign,Finset.mul_sum]
      refine Fintype.sum_equiv (barEquiv 4) _ _ ?_
      intro p
      simp only [barEquiv_apply, ← mul_assoc, sign_mul_sign, one_mul]
      ring
    rw [e,h.2,map_zero,mul_zero]

def jval (x : Matter) : Matter :=
  field (fun p q => sign true p * conj (Q x (barIdx p) (barIdx q)))
    (jThree (Phi x)) (primitive_j (primitive_phi x))

theorem jval_entry (x : Matter) (i : Components) :
    (jval x).val i = phase i * conj (x.val (rev i)) := by
  rcases i with (⟨_,_⟩|⟨_,_,_⟩) <;> rfl

def J : Matter →ₗ[ℝ] Matter where
  toFun := jval
  map_add' := by
    intros
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp [jval_entry,mul_add]
  map_smul' := by
    intros
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp [jval_entry,Complex.real_smul]
    ring

theorem J_entry (x : Matter) (i : Components) :
    (J x).val i = phase i * conj (x.val (rev i)) := jval_entry _ _

theorem J_sq (x : Matter) : J (J x) = -x := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have h : rev (rev i) = i := by
    rcases i with (⟨_,_⟩|⟨_,_,_⟩) <;> simp [rev]
  simp [J_entry,phase_rev,phase_conj,h,← mul_assoc,phase_sq]

theorem J_anti (c : ℂ) (x : Matter) : J (c • x) = conj c • J x := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  simp [J_entry]
  ring

theorem J_iso (x y : Matter) : ⟪J x,J y⟫ = ⟪x,y⟫ := by
  have h : inner ℂ (J x) (J y) = conj (inner ℂ x y) := by
    simp only [Submodule.coe_inner,PiLp.inner_apply,RCLike.inner_apply,J_entry,map_sum]
    refine Fintype.sum_equiv rev _ _ ?_
    intro i
    simp only [map_mul,phase_conj,starRingEnd_self_apply,mul_mul_mul_comm (phase i)
      (conj (y.val (rev i))),phase_sq,one_mul]
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ x,h]
  exact Complex.conj_re _

theorem J_skew (x y : Matter) : ⟪J x,y⟫ = -⟪x,J y⟫ := by
  rw [← J_iso x (J y), J_sq, inner_neg_right, neg_neg]

private theorem Jsum {n : ℕ} {sp : Bool} (a : Gauge n sp) (p : I n)
    (f : I n → ℂ) (c : ℂ) :
    ∑ i, a.val p i * (sign sp i * c * conj (f (barIdx i))) =
      sign sp p * c * conj (∑ i, a.val (barIdx p) i * f i) := by
  simp only [map_sum,map_mul,Finset.mul_sum]
  refine Fintype.sum_equiv (barEquiv n) _ _ ?_
  intro i
  rw [barEquiv_apply, ← mul_assoc, ← mul_assoc, gauge_real]
  ring

theorem J_act (a : GroupAlg) (x : Matter) : act a (J x) = J (act a x) := by
  apply matter_ext
  · intro p q
    change onTwo a.fst.val a.snd.val (fun i j => sign true i * conj (Q x (barIdx i) (barIdx j))) p q =
       sign true p * conj (onTwo a.fst.val a.snd.val (Q x) (barIdx p) (barIdx q))
    have h1 := Jsum a.fst p (fun i => Q x i (barIdx q)) 1
    have h2 := Jsum a.snd q (Q x (barIdx p)) (sign true p)
    simp only [mul_one] at h1
    simp only [show ∀ i : S, sign false i = 1 from fun _ => rfl,one_mul] at h2
    rw [onTwo,h1,h2,onTwo,map_add,mul_add]
  · intro p q r
    change onThree a.fst.val (jThree (Phi x)) p q r =
      jThree (onThree a.fst.val (Phi x)) p q r
    have h1 := Jsum a.fst p (fun i => Phi x i (barIdx q) (barIdx r)) (sign true q * sign true r)
    have h2 := Jsum a.fst q (fun i => Phi x (barIdx p) i (barIdx r)) (sign true p * sign true r)
    have h3 := Jsum a.fst r (Phi x (barIdx p) (barIdx q)) (sign true p * sign true q)
    simp only [jThree,onThree,map_add,mul_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (by simpa only [mul_assoc] using h1)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h2))
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h3)

end Torus.VI
