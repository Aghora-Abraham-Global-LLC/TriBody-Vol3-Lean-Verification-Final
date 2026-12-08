import TriBodyVol3.Core

namespace TriBodyVol3

@[simp] def saliSq (u v : Vec4 Rat) : Rat :=
  minRat (sqNorm4 (add4 u v)) (sqNorm4 (sub4 u v))

theorem vec4_parallelogram_identity {R : Type u} [Lean.Grind.CommRing R] (u v : Vec4 R) :
    sqNorm4 (add4 u v) + sqNorm4 (sub4 u v) = 2 * (sqNorm4 u + sqNorm4 v) := by
  unfold sqNorm4 dot4 add4 sub4; grind

theorem sqNorm4_nonneg (u : Vec4 Rat) : 0 ≤ sqNorm4 u := by
  unfold sqNorm4 dot4
  have h1 := rat_sq_nonneg u.u1
  have h2 := rat_sq_nonneg u.u2
  have h3 := rat_sq_nonneg u.u3
  have h4 := rat_sq_nonneg u.u4
  grind

theorem sqNorm4_eq_zero_iff (u : Vec4 Rat) : sqNorm4 u = 0 ↔ u = zero4 := by
  constructor
  · intro h
    unfold sqNorm4 dot4 at h
    have h1 := rat_sq_nonneg u.u1
    have h2 := rat_sq_nonneg u.u2
    have h3 := rat_sq_nonneg u.u3
    have h4 := rat_sq_nonneg u.u4
    have z1 : u.u1 * u.u1 = 0 := by grind
    have z2 : u.u2 * u.u2 = 0 := by grind
    have z3 : u.u3 * u.u3 = 0 := by grind
    have z4 : u.u4 * u.u4 = 0 := by grind
    apply Vec4.ext
    · exact rat_sq_eq_zero z1
    · exact rat_sq_eq_zero z2
    · exact rat_sq_eq_zero z3
    · exact rat_sq_eq_zero z4
  · rintro rfl; decide +kernel

theorem sub4_eq_zero_iff (u v : Vec4 Rat) : sub4 u v = zero4 ↔ u = v := by
  constructor
  · intro h
    apply Vec4.ext
    · have := congrArg Vec4.u1 h; simp [sub4, zero4] at this; grind
    · have := congrArg Vec4.u2 h; simp [sub4, zero4] at this; grind
    · have := congrArg Vec4.u3 h; simp [sub4, zero4] at this; grind
    · have := congrArg Vec4.u4 h; simp [sub4, zero4] at this; grind
  · rintro rfl; apply Vec4.ext <;> simp [sub4, zero4] <;> grind

theorem sali_parallelogram_bounds (u v : Vec4 Rat)
    (hu : sqNorm4 u = 1) (hv : sqNorm4 v = 1) :
    (0 ≤ saliSq u v ∧ saliSq u v ≤ 2) ∧
    (saliSq u v = 0 ↔ u = v ∨ add4 u v = zero4) ∧
    (saliSq u v = 2 ↔ dot4 u v = 0) := by
  unfold sqNorm4 dot4 at hu hv
  have hp : sqNorm4 (add4 u v) = 2 + 2 * dot4 u v := by
    unfold sqNorm4 dot4 add4; grind
  have hm : sqNorm4 (sub4 u v) = 2 - 2 * dot4 u v := by
    unfold sqNorm4 dot4 sub4; grind
  have hnnP := sqNorm4_nonneg (add4 u v)
  have hnnM := sqNorm4_nonneg (sub4 u v)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold saliSq minRat; split <;> assumption
  · unfold saliSq minRat
    by_cases h : sqNorm4 (add4 u v) ≤ sqNorm4 (sub4 u v) <;> simp only [h, ↓reduceIte] <;> grind
  · have hzero : saliSq u v = 0 ↔ sqNorm4 (add4 u v) = 0 ∨ sqNorm4 (sub4 u v) = 0 := by
      unfold saliSq minRat
      by_cases h : sqNorm4 (add4 u v) ≤ sqNorm4 (sub4 u v) <;> simp only [h, ↓reduceIte] <;> grind
    rw [hzero, sqNorm4_eq_zero_iff, sqNorm4_eq_zero_iff, sub4_eq_zero_iff]
    exact ⟨fun | .inl h => .inr h | .inr h => .inl h,
           fun | .inl h => .inr h | .inr h => .inl h⟩
  · unfold saliSq minRat
    rw [hp, hm]
    by_cases h : 2 + 2 * dot4 u v ≤ 2 - 2 * dot4 u v <;>
      simp only [h, ↓reduceIte] <;> constructor <;> intro hg <;> grind

theorem sali_ortho_345_certified :
    saliSq ⟨3 / 5, 4 / 5, 0, 0⟩ ⟨-4 / 5, 3 / 5, 0, 0⟩ = 2 := by
  decide +kernel

/-- Official TriBodyVol3 Contract #1 (Table 5.2): Rational SALI parallelogram bounds & collapse. -/
theorem sali_tangency_exponential_collapse (u v : Vec4 Rat)
    (hu : sqNorm4 u = 1) (hv : sqNorm4 v = 1) :
    (sqNorm4 (add4 u v) + sqNorm4 (sub4 u v) = 2 * (sqNorm4 u + sqNorm4 v)) ∧
    (0 ≤ saliSq u v ∧ saliSq u v ≤ 2) ∧
    (saliSq u v = 0 ↔ u = v ∨ add4 u v = zero4) ∧
    (saliSq u v = 2 ↔ dot4 u v = 0) :=
  ⟨vec4_parallelogram_identity u v, sali_parallelogram_bounds u v hu hv⟩

@[simp] def jxx1pn {K : Type u} [Lean.Grind.Field K] (x y ir3 ir4 ir5 ir6 pn eps : K) : K :=
  -(ir3 - 3 * x * x * ir5) - 2 * pn * (ir4 - 4 * x * x * ir6) - 2 * eps * y

@[simp] def jxy1pn {K : Type u} [Lean.Grind.Field K] (x y ir5 ir6 pn eps : K) : K :=
  3 * x * y * ir5 + 8 * pn * x * y * ir6 - 2 * eps * x

@[simp] def jyx1pn {K : Type u} [Lean.Grind.Field K] (y x ir5 ir6 pn eps : K) : K :=
  3 * y * x * ir5 + 8 * pn * y * x * ir6 - 2 * eps * x

@[simp] def jyy1pn {K : Type u} [Lean.Grind.Field K] (y ir3 ir4 ir5 ir6 pn eps : K) : K :=
  -(ir3 - 3 * y * y * ir5) - 2 * pn * (ir4 - 4 * y * y * ir6) + 2 * eps * y

theorem hessian_1pn_henon_symmetric {K : Type u} [Lean.Grind.Field K]
    (x y ir3 ir4 ir5 ir6 pn eps : K) :
    let JH : Mat2 K := ⟨jxx1pn x y ir3 ir4 ir5 ir6 pn eps, jxy1pn x y ir5 ir6 pn eps,
                        jyx1pn y x ir5 ir6 pn eps, jyy1pn y ir3 ir4 ir5 ir6 pn eps⟩
    trans2 JH = JH := by
  apply Mat2.ext <;> unfold trans2 jxy1pn jyx1pn <;> grind

@[simp] def IsSp4 {R : Type u} [Add R] [Sub R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]
    (M : Block4 R) : Prop :=
  mul4 (mul4 (trans4 M) j4Form) M = j4Form

@[simp] def drift4 {R : Type u} [OfNat R 0] [OfNat R 1] [Mul R] (tau : R) : Block4 R :=
  ⟨eye2, smul2 tau eye2, zero2, eye2⟩

@[simp] def kick4 {R : Type u} [OfNat R 0] [OfNat R 1] [Mul R] (tau : R) (JH : Mat2 R) : Block4 R :=
  ⟨eye2, zero2, smul2 tau JH, eye2⟩

theorem mul4_assoc {R : Type u} [Lean.Grind.CommRing R] (A B C : Block4 R) :
    mul4 (mul4 A B) C = mul4 A (mul4 B C) := by
  apply Block4.ext <;> apply Mat2.ext <;> unfold mul4 mul2 add2 <;> grind

theorem trans4_mul4 {R : Type u} [Lean.Grind.CommRing R] (A B : Block4 R) :
    trans4 (mul4 A B) = mul4 (trans4 B) (trans4 A) := by
  apply Block4.ext <;> apply Mat2.ext <;> unfold trans4 trans2 mul4 mul2 add2 <;> grind

theorem eye4_symplectic {R : Type u} [Lean.Grind.CommRing R] : IsSp4 (eye4 : Block4 R) := by
  unfold IsSp4
  apply Block4.ext <;> apply Mat2.ext <;>
    unfold eye4 trans4 trans2 mul4 mul2 add2 j4Form eye2 zero2 neg2 <;> grind

theorem drift4_symplectic {R : Type u} [Lean.Grind.CommRing R] (tau : R) :
    IsSp4 (drift4 tau) := by
  unfold IsSp4
  apply Block4.ext <;> apply Mat2.ext <;>
    unfold drift4 trans4 trans2 mul4 mul2 add2 j4Form smul2 eye2 zero2 neg2 <;> grind

theorem kick4_symplectic {R : Type u} [Lean.Grind.CommRing R] (tau : R) (JH : Mat2 R)
    (hSym : trans2 JH = JH) : IsSp4 (kick4 tau JH) := by
  have h21 : JH.a21 = JH.a12 := congrArg Mat2.a12 hSym
  unfold IsSp4
  apply Block4.ext <;> apply Mat2.ext <;>
    unfold kick4 trans4 trans2 mul4 mul2 add2 j4Form smul2 eye2 zero2 neg2 <;> grind

theorem sp4_mul_closed {R : Type u} [Lean.Grind.CommRing R] {A B : Block4 R}
    (hA : IsSp4 A) (hB : IsSp4 B) : IsSp4 (mul4 A B) := by
  unfold IsSp4 at *
  rw [trans4_mul4, mul4_assoc (trans4 B), mul4_assoc (trans4 B), ← mul4_assoc _ A B, hA,
      ← mul4_assoc, hB]

@[simp] def det3 {R : Type u} [Add R] [Sub R] [Mul R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) : R :=
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)

@[simp] def det4 {R : Type u} [Add R] [Sub R] [Mul R] (M : Block4 R) : R :=
  let a00 := M.b11.a11; let a01 := M.b11.a12; let a02 := M.b12.a11; let a03 := M.b12.a12
  let a10 := M.b11.a21; let a11 := M.b11.a22; let a12 := M.b12.a21; let a13 := M.b12.a22
  let a20 := M.b21.a11; let a21 := M.b21.a12; let a22 := M.b22.a11; let a23 := M.b22.a12
  let a30 := M.b21.a21; let a31 := M.b21.a22; let a32 := M.b22.a21; let a33 := M.b22.a22
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 -
  a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33 +
  a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33 -
  a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

theorem det4_eye4 {R : Type u} [Lean.Grind.CommRing R] : det4 (eye4 : Block4 R) = 1 := by
  unfold det4 det3 eye4 eye2 zero2; grind

theorem det4_mul_drift4_left {R : Type u} [Lean.Grind.CommRing R] (tau : R) (M : Block4 R) :
    det4 (mul4 (drift4 tau) M) = det4 M := by
  unfold det4 det3 mul4 drift4 mul2 add2 smul2 eye2 zero2; grind

theorem det4_mul_kick4_left {R : Type u} [Lean.Grind.CommRing R] (tau : R) (JH : Mat2 R)
    (M : Block4 R) : det4 (mul4 (kick4 tau JH) M) = det4 M := by
  unfold det4 det3 mul4 kick4 mul2 add2 smul2 eye2 zero2; grind

@[simp] def yoshida4Step {R : Type u} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    (c1 c2 c3 c4 d1 d2 d3 : R) (JH1 JH2 JH3 : Mat2 R) : Block4 R :=
  mul4 (drift4 c1)
    (mul4 (kick4 d1 JH1)
      (mul4 (drift4 c2)
        (mul4 (kick4 d2 JH2)
          (mul4 (drift4 c3)
            (mul4 (kick4 d3 JH3) (drift4 c4))))))

def yoshida4Iterate {R : Type u} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    (c1 c2 c3 c4 d1 d2 d3 : R) (JH : Nat → Fin 3 → Mat2 R) : Nat → Block4 R
  | 0 => eye4
  | n + 1 => mul4 (yoshida4Step c1 c2 c3 c4 d1 d2 d3 (JH n 0) (JH n 1) (JH n 2))
                  (yoshida4Iterate c1 c2 c3 c4 d1 d2 d3 JH n)

theorem yoshida4_step_symplectic {R : Type u} [Lean.Grind.CommRing R]
    (c1 c2 c3 c4 d1 d2 d3 : R) (JH1 JH2 JH3 : Mat2 R)
    (h1 : trans2 JH1 = JH1) (h2 : trans2 JH2 = JH2) (h3 : trans2 JH3 = JH3) :
    IsSp4 (yoshida4Step c1 c2 c3 c4 d1 d2 d3 JH1 JH2 JH3) := by
  unfold yoshida4Step
  exact sp4_mul_closed (drift4_symplectic c1)
    (sp4_mul_closed (kick4_symplectic d1 JH1 h1)
      (sp4_mul_closed (drift4_symplectic c2)
        (sp4_mul_closed (kick4_symplectic d2 JH2 h2)
          (sp4_mul_closed (drift4_symplectic c3)
            (sp4_mul_closed (kick4_symplectic d3 JH3 h3) (drift4_symplectic c4))))))

theorem det4_mul_yoshida4_left {R : Type u} [Lean.Grind.CommRing R]
    (c1 c2 c3 c4 d1 d2 d3 : R) (JH1 JH2 JH3 : Mat2 R) (M : Block4 R) :
    det4 (mul4 (yoshida4Step c1 c2 c3 c4 d1 d2 d3 JH1 JH2 JH3) M) = det4 M := by
  unfold yoshida4Step
  simp only [mul4_assoc, det4_mul_drift4_left, det4_mul_kick4_left]

theorem yoshida4_all_steps_symplectic_and_det_one {R : Type u} [Lean.Grind.CommRing R]
    (c1 c2 c3 c4 d1 d2 d3 : R) (JH : Nat → Fin 3 → Mat2 R)
    (hSym : ∀ n i, trans2 (JH n i) = JH n i) :
    ∀ n : Nat,
      IsSp4 (yoshida4Iterate c1 c2 c3 c4 d1 d2 d3 JH n) ∧
      det4 (yoshida4Iterate c1 c2 c3 c4 d1 d2 d3 JH n) = 1 := by
  intro n
  induction n with
  | zero => exact ⟨eye4_symplectic, det4_eye4⟩
  | succ k ih =>
    refine ⟨sp4_mul_closed (yoshida4_step_symplectic _ _ _ _ _ _ _ _ _ _ (hSym k 0) (hSym k 1) (hSym k 2)) ih.1, ?_⟩
    unfold yoshida4Iterate
    rw [det4_mul_yoshida4_left, ih.2]

theorem poincare_linear_crossing_bounds {y0 y1 : Rat} (hy0 : y0 < 0) (hy1 : 0 ≤ y1) :
    0 < y1 - y0 ∧
    (let alpha := (-y0) / (y1 - y0)
     0 < alpha ∧ alpha ≤ 1 ∧ y0 + alpha * (y1 - y0) = 0) := by
  have hden : 0 < y1 - y0 := by grind
  have hnum : 0 < -y0 := by grind
  have hle : -y0 ≤ y1 - y0 := by grind
  have ha_pos : 0 < (-y0) / (y1 - y0) := rat_div_pos hnum hden
  have ha_le1 : (-y0) / (y1 - y0) ≤ 1 := rat_div_le_one hden hle
  have hne : y1 - y0 ≠ 0 := by grind
  have hzero : y0 + ((-y0) / (y1 - y0)) * (y1 - y0) = 0 := by grind
  exact ⟨hden, ha_pos, ha_le1, hzero⟩

/-- Official TriBodyVol3 Contract #2 (Table 5.2): Sp(4) Yoshida-4 monodromy & Poincare crossing determinism. -/
theorem poincare_symplectic_crossing_determinism {R : Type u} [Lean.Grind.CommRing R]
    (c1 c2 c3 c4 d1 d2 d3 : R) (JH : Nat → Fin 3 → Mat2 R)
    (hSym : ∀ n i, trans2 (JH n i) = JH n i)
    {y0 y1 : Rat} (hy0 : y0 < 0) (hy1 : 0 ≤ y1) :
    (∀ n : Nat,
      IsSp4 (yoshida4Iterate c1 c2 c3 c4 d1 d2 d3 JH n) ∧
      det4 (yoshida4Iterate c1 c2 c3 c4 d1 d2 d3 JH n) = 1) ∧
    (0 < y1 - y0 ∧
     0 < (-y0) / (y1 - y0) ∧ (-y0) / (y1 - y0) ≤ 1 ∧
     y0 + ((-y0) / (y1 - y0)) * (y1 - y0) = 0) :=
  ⟨yoshida4_all_steps_symplectic_and_det_one c1 c2 c3 c4 d1 d2 d3 JH hSym,
   poincare_linear_crossing_bounds hy0 hy1⟩

@[ext]
structure Q2Cbrt where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  deriving DecidableEq, Repr

namespace Q2Cbrt
@[simp] def ofRat (q : Rat) : Q2Cbrt := ⟨q, 0, 0⟩
@[simp] def add (a b : Q2Cbrt) : Q2Cbrt := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
@[simp] def mul (a b : Q2Cbrt) : Q2Cbrt :=
  ⟨a.c0 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + 2 * (a.c2 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩
def pow (a : Q2Cbrt) : Nat → Q2Cbrt
  | 0 => ofRat 1
  | n + 1 => mul a (pow a n)
instance : Add Q2Cbrt := ⟨add⟩
instance : Mul Q2Cbrt := ⟨mul⟩
instance : HPow Q2Cbrt Nat Q2Cbrt := ⟨pow⟩
instance (n : Nat) : OfNat Q2Cbrt n := ⟨ofRat n⟩
end Q2Cbrt

theorem yoshida4_q2cbrt_exact :
    let w1 : Q2Cbrt := ⟨2 / 3, 1 / 3, 1 / 6⟩
    let w0 : Q2Cbrt := ⟨-1 / 3, -2 / 3, -1 / 3⟩
    (⟨2, -1, 0⟩ : Q2Cbrt) * w1 = 1 ∧
    w1 + w0 + w1 = 1 ∧
    w1 ^ 3 + w0 ^ 3 + w1 ^ 3 = 0 := by
  decide +kernel

theorem henon_tidal_harmonic_traceless {R : Type u} [Lean.Grind.CommRing R] (x y eps : R) :
    (-2 * eps * y) + (2 * eps * y) = 0 ∧
    x * (6 * eps * x * y) + y * (3 * eps * (x * x - y * y)) =
      3 * (eps * (3 * x * x * y - y * y * y)) := by
  constructor <;> grind

@[simp] def neg4Block {R : Type u} [Neg R] (M : Block4 R) : Block4 R :=
  ⟨neg2 M.b11, neg2 M.b12, neg2 M.b21, neg2 M.b22⟩

theorem mul4_neg4_left {R : Type u} [Lean.Grind.CommRing R] (A B : Block4 R) :
    mul4 (neg4Block A) B = neg4Block (mul4 A B) := by
  apply Block4.ext <;> apply Mat2.ext <;> unfold neg4Block mul4 neg2 mul2 add2 <;> grind

theorem neg4Block_neg4Block {R : Type u} [Lean.Grind.CommRing R] (A : Block4 R) :
    neg4Block (neg4Block A) = A := by
  apply Block4.ext <;> apply Mat2.ext <;> unfold neg4Block neg2 <;> grind

theorem j4_sq_neg_eye4 {R : Type u} [Lean.Grind.CommRing R] :
    mul4 (j4Form : Block4 R) j4Form = neg4Block eye4 := by
  apply Block4.ext <;> apply Mat2.ext <;>
    unfold mul4 j4Form neg4Block eye4 eye2 zero2 neg2 mul2 add2 <;> grind

theorem sp4_inverse_formula {R : Type u} [Lean.Grind.CommRing R] {M : Block4 R} (hM : IsSp4 M) :
    mul4 (mul4 (neg4Block j4Form) (mul4 (trans4 M) j4Form)) M = eye4 := by
  unfold IsSp4 at hM
  rw [mul4_assoc (neg4Block j4Form), hM, mul4_neg4_left, j4_sq_neg_eye4, neg4Block_neg4Block]

theorem poincare_h0_1pn_certified :
    let r0Sq : Rat := 4 / 100
    let x0 : Rat := 105 / 100
    let r2 : Rat := x0 * x0 + r0Sq
    let h0 : Rat := -(35 / 100) - (2 / 100) / r2
    h0 = -(3359 : Rat) / 9140 ∧ -(367506 : Rat) / 10 ^ 6 < h0 ∧ h0 < -(367505 : Rat) / 10 ^ 6 := by
  decide +kernel

theorem henon_c3_symmetry_and_escape_threshold (x y : Rat) :
    (3 * (-x) * (-x) * y - y * y * y = 3 * x * x * y - y * y * y) ∧
    (10 < x → 100 < x * x + y * y) := by
  constructor
  · grind
  · intro hx
    have hm1 : 10 * 10 < 10 * x := Rat.mul_lt_mul_of_pos_left hx (by decide +kernel : (0 : Rat) < 10)
    have hm2 : 10 * x < x * x := Rat.mul_lt_mul_of_pos_right hx (by grind : 0 < x)
    have hy := rat_sq_nonneg y
    grind

end TriBodyVol3
