import TriBodyVol3.Core

namespace TriBodyVol3

@[ext]
structure Mat3 (R : Type u) where
  a11 : R
  a12 : R
  a13 : R
  a21 : R
  a22 : R
  a23 : R
  a31 : R
  a32 : R
  a33 : R
  deriving DecidableEq, Repr

@[simp] def eye3 {R : Type u} [OfNat R 0] [OfNat R 1] : Mat3 R :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

@[simp] def tr3 {R : Type u} [Add R] (A : Mat3 R) : R := A.a11 + A.a22 + A.a33
@[simp] def tr2 {R : Type u} [Add R] (A : Mat2 R) : R := A.a11 + A.a22

@[simp] def mul3 {R : Type u} [Add R] [Mul R] (A B : Mat3 R) : Mat3 R :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31,
   A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32,
   A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33,
   A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31,
   A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32,
   A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33,
   A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31,
   A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32,
   A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33⟩

@[simp] def det3Mat {R : Type u} [Add R] [Sub R] [Mul R] (A : Mat3 R) : R :=
  A.a11 * (A.a22 * A.a33 - A.a23 * A.a32) -
  A.a12 * (A.a21 * A.a33 - A.a23 * A.a31) +
  A.a13 * (A.a21 * A.a32 - A.a22 * A.a31)

theorem det2_mul {R : Type u} [Lean.Grind.CommRing R] (A B : Mat2 R) :
    det2 (mul2 A B) = det2 A * det2 B := by
  unfold det2 mul2; grind

theorem det3Mat_mul {R : Type u} [Lean.Grind.CommRing R] (A B : Mat3 R) :
    det3Mat (mul3 A B) = det3Mat A * det3Mat B := by
  unfold det3Mat mul3; grind

@[simp] def b3Gen1 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] (t : K) : Mat2 K := ⟨-t, 1, 0, 1⟩
@[simp] def b3Inv1 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] [Div K] (t : K) : Mat2 K := ⟨-1 / t, 1 / t, 0, 1⟩
@[simp] def b3Gen2 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] (t : K) : Mat2 K := ⟨1, 0, t, -t⟩
@[simp] def b3Inv2 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] [Div K] (t : K) : Mat2 K := ⟨1, 0, 1, -1 / t⟩

@[simp] def b4Gen1 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] (t : K) : Mat3 K :=
  ⟨-t, 1, 0, 0, 1, 0, 0, 0, 1⟩
@[simp] def b4Inv1 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] [Div K] (t : K) : Mat3 K :=
  ⟨-1 / t, 1 / t, 0, 0, 1, 0, 0, 0, 1⟩
@[simp] def b4Gen2 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] (t : K) : Mat3 K :=
  ⟨1, 0, 0, t, -t, 1, 0, 0, 1⟩
@[simp] def b4Inv2 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] [Div K] (t : K) : Mat3 K :=
  ⟨1, 0, 0, 1, -1 / t, 1 / t, 0, 0, 1⟩
@[simp] def b4Gen3 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] (t : K) : Mat3 K :=
  ⟨1, 0, 0, 0, 1, 0, 0, t, -t⟩
@[simp] def b4Inv3 {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] [Div K] (t : K) : Mat3 K :=
  ⟨1, 0, 0, 0, 1, 0, 0, 1, -1 / t⟩

theorem burau_b3_relations {K : Type u} [Lean.Grind.Field K] {t : K} (_ht : t ≠ 0) :
    mul2 (b3Gen1 t) (b3Inv1 t) = eye2 ∧
    mul2 (b3Gen2 t) (b3Inv2 t) = eye2 ∧
    mul2 (b3Gen1 t) (mul2 (b3Gen2 t) (b3Gen1 t)) =
      mul2 (b3Gen2 t) (mul2 (b3Gen1 t) (b3Gen2 t)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Mat2.ext <;> unfold mul2 b3Gen1 b3Inv1 eye2 <;> grind
  · apply Mat2.ext <;> unfold mul2 b3Gen2 b3Inv2 eye2 <;> grind
  · apply Mat2.ext <;> unfold mul2 b3Gen1 b3Gen2 <;> grind

theorem burau_b4_relations {K : Type u} [Lean.Grind.Field K] {t : K} (_ht : t ≠ 0) :
    mul3 (b4Gen1 t) (b4Inv1 t) = eye3 ∧
    mul3 (b4Gen2 t) (b4Inv2 t) = eye3 ∧
    mul3 (b4Gen3 t) (b4Inv3 t) = eye3 ∧
    mul3 (b4Gen1 t) (b4Gen3 t) = mul3 (b4Gen3 t) (b4Gen1 t) ∧
    mul3 (b4Gen1 t) (mul3 (b4Gen2 t) (b4Gen1 t)) =
      mul3 (b4Gen2 t) (mul3 (b4Gen1 t) (b4Gen2 t)) ∧
    mul3 (b4Gen2 t) (mul3 (b4Gen3 t) (b4Gen2 t)) =
      mul3 (b4Gen3 t) (mul3 (b4Gen2 t) (b4Gen3 t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Mat3.ext <;> unfold mul3 b4Gen1 b4Inv1 eye3 <;> grind
  · apply Mat3.ext <;> unfold mul3 b4Gen2 b4Inv2 eye3 <;> grind
  · apply Mat3.ext <;> unfold mul3 b4Gen3 b4Inv3 eye3 <;> grind
  · apply Mat3.ext <;> unfold mul3 b4Gen1 b4Gen3 <;> grind
  · apply Mat3.ext <;> unfold mul3 b4Gen1 b4Gen2 <;> grind
  · apply Mat3.ext <;> unfold mul3 b4Gen2 b4Gen3 <;> grind

def swapAdj (k x : Nat) : Nat :=
  if x = k then k + 1 else if x = k + 1 then k else x

theorem swapAdj_involution (k x : Nat) : swapAdj k (swapAdj k x) = x := by
  unfold swapAdj; grind

def lkWord : List (Nat × Int) → Int
  | [] => 0
  | (_, e) :: rest => e + lkWord rest

def invWord : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (k, e) :: rest => invWord rest ++ [(k, -e)]

theorem lkWord_append (w1 w2 : List (Nat × Int)) :
    lkWord (w1 ++ w2) = lkWord w1 + lkWord w2 := by
  induction w1 with
  | nil => simp [lkWord]
  | cons hd tl ih => simp [lkWord, ih]; grind

theorem lkWord_inv (w : List (Nat × Int)) : lkWord (invWord w) = -lkWord w := by
  induction w with
  | nil => simp [invWord, lkWord]
  | cons hd tl ih => simp [invWord, lkWord_append, lkWord, ih]; grind

theorem det3Mat_eye3 {R : Type u} [Lean.Grind.CommRing R] : det3Mat (eye3 : Mat3 R) = 1 := by
  unfold eye3 det3Mat; grind

theorem pure_commutator_lk_and_det_one {K : Type u} [Lean.Grind.Field K]
    (wA wB : List (Nat × Int))
    (A Ainv B Binv : Mat3 K)
    (hA : mul3 A Ainv = eye3) (hB : mul3 B Binv = eye3) :
    lkWord (wA ++ wB ++ invWord wA ++ invWord wB) = 0 ∧
    det3Mat (mul3 A (mul3 B (mul3 Ainv Binv))) = 1 := by
  constructor
  · simp [lkWord_append, lkWord_inv]; grind
  · have hda : det3Mat A * det3Mat Ainv = 1 := by
      have h := congrArg det3Mat hA
      rw [det3Mat_mul, det3Mat_eye3] at h; exact h
    have hdb : det3Mat B * det3Mat Binv = 1 := by
      have h := congrArg det3Mat hB
      rw [det3Mat_mul, det3Mat_eye3] at h; exact h
    simp only [det3Mat_mul]
    grind

@[simp] def b3Step {R : Type u} [OfNat R 0] [OfNat R 1] [Neg R] (t tInv : R)
    (k : Nat) (pos : Bool) : Mat2 R :=
  match k, pos with
  | 1, true  => ⟨-t, 1, 0, 1⟩
  | 1, false => ⟨-tInv, tInv, 0, 1⟩
  | 2, true  => ⟨1, 0, t, -t⟩
  | 2, false => ⟨1, 0, 1, -tInv⟩
  | _, _     => eye2

@[simp] def b4Step {R : Type u} [OfNat R 0] [OfNat R 1] [Neg R] (t tInv : R)
    (k : Nat) (pos : Bool) : Mat3 R :=
  match k, pos with
  | 1, true  => ⟨-t, 1, 0, 0, 1, 0, 0, 0, 1⟩
  | 1, false => ⟨-tInv, tInv, 0, 0, 1, 0, 0, 0, 1⟩
  | 2, true  => ⟨1, 0, 0, t, -t, 1, 0, 0, 1⟩
  | 2, false => ⟨1, 0, 0, 1, -tInv, tInv, 0, 0, 1⟩
  | 3, true  => ⟨1, 0, 0, 0, 1, 0, 0, t, -t⟩
  | 3, false => ⟨1, 0, 0, 0, 1, 0, 0, 1, -tInv⟩
  | _, _     => eye3

def evalB3Steps {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]
    (t tInv : R) (w : List (Nat × Bool)) : Mat2 R :=
  w.foldl (fun acc ⟨k, p⟩ => mul2 acc (b3Step t tInv k p)) eye2

def evalB4Steps {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]
    (t tInv : R) (w : List (Nat × Bool)) : Mat3 R :=
  w.foldl (fun acc ⟨k, p⟩ => mul3 acc (b4Step t tInv k p)) eye3

def w3Word : List (Nat × Bool) :=
  [(1, true), (1, true), (2, true), (2, true),
   (1, false), (1, false), (2, false), (2, false)]

def w4Word : List (Nat × Bool) :=
  w3Word ++ [(2, true), (2, true), (3, true), (3, true),
             (2, false), (2, false), (3, false), (3, false)]

@[ext]
structure QI where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace QI
@[simp] def ofRat (q : Rat) : QI := ⟨q, 0⟩
@[simp] def add (a b : QI) : QI := ⟨a.re + b.re, a.im + b.im⟩
@[simp] def sub (a b : QI) : QI := ⟨a.re - b.re, a.im - b.im⟩
@[simp] def neg (a : QI) : QI := ⟨-a.re, -a.im⟩
@[simp] def mul (a b : QI) : QI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
@[simp] def sqAbs (a : QI) : Rat := a.re * a.re + a.im * a.im
instance : Add QI := ⟨add⟩
instance : Sub QI := ⟨sub⟩
instance : Neg QI := ⟨neg⟩
instance : Mul QI := ⟨mul⟩
instance (n : Nat) : OfNat QI n := ⟨ofRat n⟩
end QI

@[ext]
structure QZeta where
  c0 : Rat
  c1 : Rat
  deriving DecidableEq, Repr

namespace QZeta
@[simp] def ofRat (q : Rat) : QZeta := ⟨q, 0⟩
@[simp] def add (a b : QZeta) : QZeta := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
@[simp] def sub (a b : QZeta) : QZeta := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
@[simp] def neg (a : QZeta) : QZeta := ⟨-a.c0, -a.c1⟩
@[simp] def mul (a b : QZeta) : QZeta :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1⟩
@[simp] def sqAbs (a : QZeta) : Rat := a.c0 * a.c0 + a.c0 * a.c1 + a.c1 * a.c1
instance : Add QZeta := ⟨add⟩
instance : Sub QZeta := ⟨sub⟩
instance : Neg QZeta := ⟨neg⟩
instance : Mul QZeta := ⟨mul⟩
instance (n : Nat) : OfNat QZeta n := ⟨ofRat n⟩
end QZeta

def frobSqDiffEye2 {R : Type u} [Sub R] [OfNat R 1] (sqAbs : R → Rat) (M : Mat2 R) : Rat :=
  sqAbs (M.a11 - 1) + sqAbs M.a12 + sqAbs M.a21 + sqAbs (M.a22 - 1)

def frobSqDiffEye3 {R : Type u} [Sub R] [OfNat R 1] (sqAbs : R → Rat) (M : Mat3 R) : Rat :=
  sqAbs (M.a11 - 1) + sqAbs M.a12 + sqAbs M.a13 +
  sqAbs M.a21 + sqAbs (M.a22 - 1) + sqAbs M.a23 +
  sqAbs M.a31 + sqAbs M.a32 + sqAbs (M.a33 - 1)

/-- Corollary 4.2: Exact cyclotomic B3/B4 matrices, traces, det=1, and Frobenius norms^2 (6, 8, 12, 32). -/
theorem cyclotomic_b3_b4_exact_matrices_and_norms :
    let z : QZeta := ⟨0, 1⟩
    let zInv : QZeta := ⟨1, -1⟩
    let zSq : QZeta := ⟨-1, 1⟩
    let ii : QI := ⟨0, 1⟩
    let iiInv : QI := ⟨0, -1⟩
    let mB3Z := evalB3Steps z zInv w3Word
    let mB3I := evalB3Steps ii iiInv w3Word
    let mB4Z := evalB4Steps z zInv w4Word
    let mB4I := evalB4Steps ii iiInv w4Word
    (mB3Z = ⟨zSq, -zSq, -1, -zSq⟩ ∧ tr2 mB3Z = 0 ∧ det2 mB3Z = 1 ∧
     frobSqDiffEye2 QZeta.sqAbs mB3Z = 6) ∧
    (mB3I = ⟨-1, 0, 0, -1⟩ ∧ tr2 mB3I = -2 ∧ det2 mB3I = 1 ∧
     frobSqDiffEye2 QI.sqAbs mB3I = 8) ∧
    (mB4Z = ⟨0, z, -z, 0, zSq, ⟨1, -2⟩, z, -1, -zSq⟩ ∧ tr3 mB4Z = 0 ∧ det3Mat mB4Z = 1 ∧
     frobSqDiffEye3 QZeta.sqAbs mB4Z = 12) ∧
    (mB4I = ⟨3, 0, ⟨0, 2⟩, ⟨2, 2⟩, 1, ⟨-2, 2⟩, ⟨0, 2⟩, 0, -1⟩ ∧ tr3 mB4I = 3 ∧ det3Mat mB4I = 1 ∧
     frobSqDiffEye3 QI.sqAbs mB4I = 32) := by
  decide +kernel

theorem mul3_assoc {R : Type u} [Lean.Grind.CommRing R] (A B C : Mat3 R) :
    mul3 (mul3 A B) C = mul3 A (mul3 B C) := by
  apply Mat3.ext <;> unfold mul3 <;> grind

@[simp] def hSq2 {K : Type u} [Add K] [Neg K] [Div K] [OfNat K 1] (s : K) : Mat2 K :=
  ⟨s + 1 / s, -1 / s, -s, s + 1 / s⟩

@[simp] def hSq3 {K : Type u} [Add K] [Neg K] [Div K] [OfNat K 0] [OfNat K 1] (s : K) : Mat3 K :=
  ⟨s + 1 / s, -1 / s, 0, -s, s + 1 / s, -1 / s, 0, -s, s + 1 / s⟩

@[simp] def b3StepDag {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] [Mul K] [Div K]
    (s : K) (k : Nat) (pos : Bool) : Mat2 K :=
  let t := s * s; let tInv := 1 / t
  match k, pos with
  | 1, true  => ⟨-tInv, 0, 1, 1⟩
  | 1, false => ⟨-t, 0, t, 1⟩
  | 2, true  => ⟨1, tInv, 0, -tInv⟩
  | 2, false => ⟨1, 1, 0, -t⟩
  | _, _     => eye2

@[simp] def b4StepDag {K : Type u} [OfNat K 0] [OfNat K 1] [Neg K] [Mul K] [Div K]
    (s : K) (k : Nat) (pos : Bool) : Mat3 K :=
  let t := s * s; let tInv := 1 / t
  match k, pos with
  | 1, true  => ⟨-tInv, 0, 0, 1, 1, 0, 0, 0, 1⟩
  | 1, false => ⟨-t, 0, 0, t, 1, 0, 0, 0, 1⟩
  | 2, true  => ⟨1, tInv, 0, 0, -tInv, 0, 0, 1, 1⟩
  | 2, false => ⟨1, 1, 0, 0, -t, 0, 0, t, 1⟩
  | 3, true  => ⟨1, 0, 0, 0, 1, tInv, 0, 0, -tInv⟩
  | 3, false => ⟨1, 0, 0, 0, 1, 1, 0, 0, -t⟩
  | _, _     => eye3

theorem b3_squier_step_preserved {K : Type u} [Lean.Grind.Field K] {s : K} (_hs : s ≠ 0)
    (k : Nat) (pos : Bool) :
    mul2 (b3StepDag s k pos) (mul2 (hSq2 s) (b3Step (s * s) (1 / (s * s)) k pos)) = hSq2 s := by
  rcases pos with _ | _ <;> match k with
  | 1 => apply Mat2.ext <;> unfold b3StepDag b3Step hSq2 mul2 <;> grind
  | 2 => apply Mat2.ext <;> unfold b3StepDag b3Step hSq2 mul2 <;> grind
  | 0 => apply Mat2.ext <;> unfold b3StepDag b3Step hSq2 mul2 eye2 <;> grind
  | _ + 3 => apply Mat2.ext <;> unfold b3StepDag b3Step hSq2 mul2 eye2 <;> grind

theorem b4_squier_step_preserved {K : Type u} [Lean.Grind.Field K] {s : K} (_hs : s ≠ 0)
    (k : Nat) (pos : Bool) :
    mul3 (b4StepDag s k pos) (mul3 (hSq3 s) (b4Step (s * s) (1 / (s * s)) k pos)) = hSq3 s := by
  rcases pos with _ | _ <;> match k with
  | 1 => apply Mat3.ext <;> unfold b4StepDag b4Step hSq3 mul3 <;> grind
  | 2 => apply Mat3.ext <;> unfold b4StepDag b4Step hSq3 mul3 <;> grind
  | 3 => apply Mat3.ext <;> unfold b4StepDag b4Step hSq3 mul3 <;> grind
  | 0 => apply Mat3.ext <;> unfold b4StepDag b4Step hSq3 mul3 eye3 <;> grind
  | _ + 4 => apply Mat3.ext <;> unfold b4StepDag b4Step hSq3 mul3 eye3 <;> grind

def evalB4Right {K : Type u} [Add K] [Mul K] [Neg K] [Div K] [OfNat K 0] [OfNat K 1]
    (s : K) : List (Nat × Bool) → Mat3 K
  | [] => eye3
  | (k, p) :: rest => mul3 (b4Step (s * s) (1 / (s * s)) k p) (evalB4Right s rest)

def evalB4RightDag {K : Type u} [Add K] [Mul K] [Neg K] [Div K] [OfNat K 0] [OfNat K 1]
    (s : K) : List (Nat × Bool) → Mat3 K
  | [] => eye3
  | (k, p) :: rest => mul3 (evalB4RightDag s rest) (b4StepDag s k p)

/-- Remark 4.3: Symbolic Squier Hermitian unitarity for ALL B4 braid words & ALL s != 0 on S^1. -/
theorem squier_hermitian_unitarity_symbolic {K : Type u} [Lean.Grind.Field K] {s : K} (hs : s ≠ 0) :
    ∀ w : List (Nat × Bool),
      mul3 (evalB4RightDag s w) (mul3 (hSq3 s) (evalB4Right s w)) = hSq3 s := by
  intro w
  induction w with
  | nil =>
    unfold evalB4Right evalB4RightDag
    apply Mat3.ext <;> unfold mul3 eye3 hSq3 <;> grind
  | cons hd tl ih =>
    rcases hd with ⟨k, p⟩
    unfold evalB4Right evalB4RightDag
    rw [mul3_assoc (evalB4RightDag s tl), ← mul3_assoc (hSq3 s), ← mul3_assoc (b4StepDag s k p),
        b4_squier_step_preserved hs k p, ih]

theorem mul2_assoc {R : Type u} [Lean.Grind.CommRing R] (A B C : Mat2 R) :
    mul2 (mul2 A B) C = mul2 A (mul2 B C) := by
  apply Mat2.ext <;> unfold mul2 <;> grind

theorem det2_eye2 {R : Type u} [Lean.Grind.CommRing R] : det2 (eye2 : Mat2 R) = 1 := by
  unfold eye2 det2; grind

theorem b3_pure_commutator_det_one {K : Type u} [Lean.Grind.Field K]
    (A Ainv B Binv : Mat2 K) (hA : mul2 A Ainv = eye2) (hB : mul2 B Binv = eye2) :
    det2 (mul2 A (mul2 B (mul2 Ainv Binv))) = 1 := by
  have hda : det2 A * det2 Ainv = 1 := by
    have h := congrArg det2 hA; rw [det2_mul, det2_eye2] at h; exact h
  have hdb : det2 B * det2 Binv = 1 := by
    have h := congrArg det2 hB; rw [det2_mul, det2_eye2] at h; exact h
  simp only [det2_mul]; grind

def evalB3Right {K : Type u} [Add K] [Mul K] [Neg K] [Div K] [OfNat K 0] [OfNat K 1]
    (s : K) : List (Nat × Bool) → Mat2 K
  | [] => eye2
  | (k, p) :: rest => mul2 (b3Step (s * s) (1 / (s * s)) k p) (evalB3Right s rest)

def evalB3RightDag {K : Type u} [Add K] [Mul K] [Neg K] [Div K] [OfNat K 0] [OfNat K 1]
    (s : K) : List (Nat × Bool) → Mat2 K
  | [] => eye2
  | (k, p) :: rest => mul2 (evalB3RightDag s rest) (b3StepDag s k p)

theorem b3_squier_word_preserved {K : Type u} [Lean.Grind.Field K] {s : K} (hs : s ≠ 0) :
    ∀ w : List (Nat × Bool),
      mul2 (evalB3RightDag s w) (mul2 (hSq2 s) (evalB3Right s w)) = hSq2 s := by
  intro w
  induction w with
  | nil =>
    unfold evalB3Right evalB3RightDag
    apply Mat2.ext <;> unfold mul2 eye2 hSq2 <;> grind
  | cons hd tl ih =>
    rcases hd with ⟨k, p⟩
    unfold evalB3Right evalB3RightDag
    rw [mul2_assoc (evalB3RightDag s tl), ← mul2_assoc (hSq2 s), ← mul2_assoc (b3StepDag s k p),
        b3_squier_step_preserved hs k p, ih]

theorem squier_forms_hermitian_self_adjoint {K : Type u} [Lean.Grind.Field K] {s : K} (_hs : s ≠ 0) :
    trans2 (hSq2 (1 / s)) = hSq2 s ∧
    (let H := hSq3 (1 / s)
     (⟨H.a11, H.a21, H.a31, H.a12, H.a22, H.a32, H.a13, H.a23, H.a33⟩ : Mat3 K) = hSq3 s) := by
  constructor
  · apply Mat2.ext <;> unfold trans2 hSq2 <;> grind
  · apply Mat3.ext <;> unfold hSq3 <;> grind

end TriBodyVol3
