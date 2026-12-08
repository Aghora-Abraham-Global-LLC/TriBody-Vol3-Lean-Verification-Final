import Init.Data.Rat.Lemmas

namespace TriBodyVol3

@[ext]
structure Vec3 (R : Type u) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

@[simp] def dot3 {R : Type u} [Add R] [Mul R] (a b : Vec3 R) : R :=
  a.x * b.x + a.y * b.y + a.z * b.z

@[simp] def cross3 {R : Type u} [Sub R] [Mul R] (a b : Vec3 R) : Vec3 R :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

@[ext]
structure Vec4 (R : Type u) where
  u1 : R
  u2 : R
  u3 : R
  u4 : R
  deriving DecidableEq, Repr

@[simp] def zero4 {R : Type u} [OfNat R 0] : Vec4 R := ⟨0, 0, 0, 0⟩

@[simp] def dot4 {R : Type u} [Add R] [Mul R] (a b : Vec4 R) : R :=
  a.u1 * b.u1 + a.u2 * b.u2 + a.u3 * b.u3 + a.u4 * b.u4

@[simp] def sqNorm4 {R : Type u} [Add R] [Mul R] (a : Vec4 R) : R := dot4 a a

@[simp] def add4 {R : Type u} [Add R] (a b : Vec4 R) : Vec4 R :=
  ⟨a.u1 + b.u1, a.u2 + b.u2, a.u3 + b.u3, a.u4 + b.u4⟩

@[simp] def sub4 {R : Type u} [Sub R] (a b : Vec4 R) : Vec4 R :=
  ⟨a.u1 - b.u1, a.u2 - b.u2, a.u3 - b.u3, a.u4 - b.u4⟩

@[simp] def neg4 {R : Type u} [Neg R] (a : Vec4 R) : Vec4 R :=
  ⟨-a.u1, -a.u2, -a.u3, -a.u4⟩

@[ext]
structure Mat2 (R : Type u) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R
  deriving DecidableEq, Repr

@[simp] def zero2 {R : Type u} [OfNat R 0] : Mat2 R := ⟨0, 0, 0, 0⟩
@[simp] def eye2 {R : Type u} [OfNat R 0] [OfNat R 1] : Mat2 R := ⟨1, 0, 0, 1⟩
@[simp] def add2 {R : Type u} [Add R] (A B : Mat2 R) : Mat2 R :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩
@[simp] def sub2 {R : Type u} [Sub R] (A B : Mat2 R) : Mat2 R :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩
@[simp] def neg2 {R : Type u} [Neg R] (A : Mat2 R) : Mat2 R :=
  ⟨-A.a11, -A.a12, -A.a21, -A.a22⟩
@[simp] def trans2 {R : Type u} (A : Mat2 R) : Mat2 R :=
  ⟨A.a11, A.a21, A.a12, A.a22⟩
@[simp] def smul2 {R : Type u} [Mul R] (c : R) (A : Mat2 R) : Mat2 R :=
  ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩
@[simp] def mul2 {R : Type u} [Add R] [Mul R] (A B : Mat2 R) : Mat2 R :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩
@[simp] def det2 {R : Type u} [Sub R] [Mul R] (A : Mat2 R) : R :=
  A.a11 * A.a22 - A.a12 * A.a21

@[ext]
structure Block4 (R : Type u) where
  b11 : Mat2 R
  b12 : Mat2 R
  b21 : Mat2 R
  b22 : Mat2 R
  deriving DecidableEq, Repr

@[simp] def eye4 {R : Type u} [OfNat R 0] [OfNat R 1] : Block4 R :=
  ⟨eye2, zero2, zero2, eye2⟩

@[simp] def j4Form {R : Type u} [OfNat R 0] [OfNat R 1] [Neg R] : Block4 R :=
  ⟨zero2, eye2, neg2 eye2, zero2⟩

@[simp] def trans4 {R : Type u} (M : Block4 R) : Block4 R :=
  ⟨trans2 M.b11, trans2 M.b21, trans2 M.b12, trans2 M.b22⟩

@[simp] def mul4 {R : Type u} [Add R] [Mul R] (A B : Block4 R) : Block4 R :=
  ⟨add2 (mul2 A.b11 B.b11) (mul2 A.b12 B.b21),
   add2 (mul2 A.b11 B.b12) (mul2 A.b12 B.b22),
   add2 (mul2 A.b21 B.b11) (mul2 A.b22 B.b21),
   add2 (mul2 A.b21 B.b12) (mul2 A.b22 B.b22)⟩

@[simp] def minRat (a b : Rat) : Rat := if a ≤ b then a else b

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have hm := Rat.mul_nonneg hnx hnx
    grind

theorem rat_sq_eq_zero {x : Rat} (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hinv : (x * x) * (x⁻¹ * x⁻¹) = 1 := by grind
    rw [h] at hinv; grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hm := Rat.mul_pos ha hinv
  have heq : a / b = a * b⁻¹ := by grind
  rw [heq]; exact hm

theorem rat_div_le_one {a b : Rat} (hb : 0 < b) (hab : a ≤ b) : a / b ≤ 1 := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hm := Rat.mul_le_mul_of_nonneg_right hab (by grind : 0 ≤ b⁻¹)
  have hl : a * b⁻¹ = a / b := by grind
  have hr : b * b⁻¹ = 1 := by grind
  rw [hl, hr] at hm
  exact hm

theorem rat_div_le_of_mul_le {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  have hinv : 0 < b⁻¹ * d⁻¹ := Rat.mul_pos (Rat.inv_pos.mpr hb) (Rat.inv_pos.mpr hd)
  have hm := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b⁻¹ * d⁻¹)
  have hl : (b⁻¹ * d⁻¹) * (a * d) = a / b := by grind
  have hr : (b⁻¹ * d⁻¹) * (c * b) = c / d := by grind
  rw [hl, hr] at hm
  exact hm

theorem twoSum_algebraic {R : Type u} [Lean.Grind.CommRing R] (a b s v : R)
    (_hs : s = a + b) (_hv : v = s - a) :
    s + ((a - (s - v)) + (b - v)) = a + b := by
  grind

theorem twoProd_algebraic {R : Type u} [Lean.Grind.CommRing R] (a b ah al bh bl p : R)
    (ha : a = ah + al) (hb : b = bh + bl) :
    p + (((ah * bh - p) + ah * bl + al * bh) + al * bl) = a * b := by
  grind

end TriBodyVol3
