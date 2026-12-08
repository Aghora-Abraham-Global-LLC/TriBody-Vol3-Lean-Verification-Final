import TriBodyVol3.Core

namespace TriBodyVol3

inductive DfaState
  | S0 | S1 | S2 | S3 | S4
  deriving DecidableEq, Repr

def dfaRho (rIn rOut : Rat) : Rat :=
  rOut / (if (1 : Rat) / 10 ≤ rIn then rIn else (1 : Rat) / 10)

@[simp] def stepBnDfa (st : DfaState) (rIn rOut : Rat) : DfaState :=
  let rho := dfaRho rIn rOut
  if rIn < 2 then .S4
  else match st with
  | .S4 => if 5 < rIn then .S1 else .S4
  | .S3 => if rOut < 95 then (if 6 < rho then .S0 else .S1) else .S3
  | _ =>
    if 125 < rOut then .S3
    else match st with
    | .S0 => if rho < 13 / 2 then (if rho < 2 then .S1 else .S2) else .S0
    | .S1 => if 17 / 2 < rho then .S0 else if 16 / 5 < rho then .S2 else .S1
    | _   => if 17 / 2 < rho then .S0 else if rho < 2 then .S1 else .S2

/-- Proposition 4.4: Anti-Zeno hysteresis deadbands strictly separate all inverse transitions. -/
theorem bn_dfa_hysteresis_deadbands_strict (rIn rOut : Rat) (hrIn : 2 ≤ rIn) :
    (rIn ≤ 5 → stepBnDfa .S4 rIn rOut = .S4) ∧
    (95 ≤ rOut → stepBnDfa .S3 rIn rOut = .S3) ∧
    (rOut ≤ 125 → 13 / 2 ≤ dfaRho rIn rOut → stepBnDfa .S0 rIn rOut = .S0) ∧
    (rOut ≤ 125 → dfaRho rIn rOut ≤ 17 / 2 →
      stepBnDfa .S1 rIn rOut ≠ .S0 ∧ stepBnDfa .S2 rIn rOut ≠ .S0) ∧
    (rOut ≤ 125 → dfaRho rIn rOut ≤ 16 / 5 → stepBnDfa .S1 rIn rOut = .S1) ∧
    (rOut ≤ 125 → 2 ≤ dfaRho rIn rOut → dfaRho rIn rOut ≤ 17 / 2 →
      stepBnDfa .S2 rIn rOut = .S2) := by
  have hn : ¬(rIn < 2) := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h5; unfold stepBnDfa; simp [hn, show ¬(5 < rIn) by grind]
  · intro h95; unfold stepBnDfa; simp [hn, show ¬(rOut < 95) by grind]
  · intro h125 hlo; unfold stepBnDfa
    simp [hn, show ¬(125 < rOut) by grind, show ¬(dfaRho rIn rOut < 13 / 2) by grind]
  · intro h125 hhi; unfold stepBnDfa
    simp [hn, show ¬(125 < rOut) by grind, show ¬(17 / 2 < dfaRho rIn rOut) by grind]
    constructor <;> (split <;> simp)
  · intro h125 hhi; unfold stepBnDfa
    simp [hn, show ¬(125 < rOut) by grind, show ¬(17 / 2 < dfaRho rIn rOut) by grind,
          show ¬(16 / 5 < dfaRho rIn rOut) by grind]
  · intro h125 hlo hhi; unfold stepBnDfa
    simp [hn, show ¬(125 < rOut) by grind, show ¬(17 / 2 < dfaRho rIn rOut) by grind,
          show ¬(dfaRho rIn rOut < 2) by grind]

def evalDfaSeq (st0 : DfaState) : List (Rat × Rat) → List DfaState
  | [] => []
  | (rIn, rOut) :: rest =>
    let st1 := stepBnDfa st0 rIn rOut
    st1 :: evalDfaSeq st1 rest

theorem bn_dfa_canonical_trace_5epoch :
    evalDfaSeq .S0
      [(3, 3004 / 100), (4, 447 / 100), (22 / 10, 59 / 10), (3, 3004 / 100), (3, 13001 / 100)] =
      [.S0, .S1, .S1, .S0, .S3] ∧
    stepBnDfa .S3 3 110 = .S3 ∧
    stepBnDfa .S4 (7 / 2) 20 = .S4 := by
  decide +kernel

@[simp] def lenseThirringAcc {R : Type u} [Mul R] [Sub R] [OfNat R 2] (omega v : Vec3 R) : Vec3 R :=
  cross3 ⟨2 * omega.x, 2 * omega.y, 2 * omega.z⟩ v

theorem lense_thirring_energy_orthogonal_and_polar_torque {R : Type u} [Lean.Grind.CommRing R]
    (omega v : Vec3 R) (rz vx oz : R) :
    dot3 v (lenseThirringAcc omega v) = 0 ∧
    (let r : Vec3 R := ⟨0, 0, rz⟩
     let vp : Vec3 R := ⟨vx, 0, 0⟩
     let op : Vec3 R := ⟨0, 0, oz⟩
     let L := cross3 r vp
     cross3 r (lenseThirringAcc op vp) =
       ⟨2 * (cross3 ⟨0, 0, oz⟩ L).x, 2 * (cross3 ⟨0, 0, oz⟩ L).y, 2 * (cross3 ⟨0, 0, oz⟩ L).z⟩) := by
  constructor
  · unfold dot3 lenseThirringAcc cross3; grind
  · apply Vec3.ext <;> unfold lenseThirringAcc cross3 <;> grind

theorem lense_thirring_polar_vs_equatorial_2x {K : Type u} [Lean.Grind.Field K]
    (G J c r : K) (_hc : c ≠ 0) (_hr : r ≠ 0) :
    let fac := G / (c * c * r * r * r)
    let omegaPolarZ := fac * (3 * J - J)
    let omegaEqZ := fac * (-J)
    omegaPolarZ = -2 * omegaEqZ := by
  grind

theorem rat_div_lt_of_mul_lt {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hinv : 0 < b⁻¹ * d⁻¹ := Rat.mul_pos (Rat.inv_pos.mpr hb) (Rat.inv_pos.mpr hd)
  have hm := Rat.mul_lt_mul_of_pos_left h hinv
  have hl : (b⁻¹ * d⁻¹) * (a * d) = a / b := by grind
  have hr : (b⁻¹ * d⁻¹) * (c * b) = c / d := by grind
  rw [hl, hr] at hm
  exact hm

theorem iau2024_ltcl_87sr_chronometry_certified :
    let cLight : Rat := 299792458
    let auM : Rat := 149597870700
    let gmSun : Rat := 132712440000000000000
    let lTcl : Rat := 64839 / 10 ^ 14
    let sr87 : Rat := 3842 / 10 ^ 22
    let tBraid : Rat := 2728 / 100
    let rgDayMm : Rat := cLight * sr87 * 86400 * 1000
    let rgCycMm : Rat := rgDayMm * tBraid
    let marginSolar : Rat := (gmSun / (cLight * cLight * auM)) / sr87
    let marginLtcl : Rat := lTcl / sr87
    (lTcl * 86400 * 10 ^ 6 = 56020896 / 10 ^ 6) ∧
    (rgDayMm < 1 / 100) ∧
    (2714 / 10000 < rgCycMm ∧ rgCycMm < 2715 / 10000) ∧
    (2569 * 10 ^ 7 < marginSolar ∧ 1687 * 10 ^ 6 < marginLtcl) := by
  have hLtclEq : (64839 : Nat) * 86400 = 56020896 * 10 ^ 2 := by decide +kernel
  have hDayNat : 299792458 * 3842 * 86400 * 1000 * 100 < 10 ^ 22 := by decide +kernel
  have hCycLoNat : 2714 * 10 ^ 20 < 299792458 * 3842 * 86400 * 1000 * 2728 := by decide +kernel
  have hCycHiNat : 299792458 * 3842 * 86400 * 1000 * 2728 < 2715 * 10 ^ 20 := by decide +kernel
  have hSolNat : 2569 * 10 ^ 7 * (299792458 ^ 2 * 149597870700 * 3842) < 13271244 * 10 ^ 35 := by
    decide +kernel
  have hLtclNat : 1687 * 10 ^ 6 * 3842 < 64839 * 10 ^ 8 := by decide +kernel
  have hLtclRat : ((64839 : Rat) / 10 ^ 14) * 86400 * 10 ^ 6 = 56020896 / 10 ^ 6 := by
    have hq : (64839 : Rat) * 86400 = 56020896 * (10 ^ 2 : Rat) := by exact_mod_cast hLtclEq
    grind
  have hDayRat : (299792458 : Rat) * (3842 / 10 ^ 22) * 86400 * 1000 < 1 / 100 := by
    have hq : (299792458 * 3842 * 86400 * 1000 : Rat) * 100 < 1 * (10 ^ 22 : Rat) := by
      exact_mod_cast hDayNat
    have hdiv := rat_div_lt_of_mul_lt (by decide +kernel : (0 : Rat) < 10 ^ 22)
      (by decide +kernel : (0 : Rat) < 100) hq
    grind
  have hCycLo : (2714 : Rat) / 10000 < (299792458 : Rat) * (3842 / 10 ^ 22) * 86400 * 1000 * (2728 / 100) := by
    have hq : (2714 : Rat) * 10 ^ 24 < (299792458 * 3842 * 86400 * 1000 * 2728 : Rat) * 10000 := by
      have hq0 : (2714 * 10 ^ 20 : Rat) < (299792458 * 3842 * 86400 * 1000 * 2728 : Rat) := by
        exact_mod_cast hCycLoNat
      grind
    have hdiv := rat_div_lt_of_mul_lt (by decide +kernel : (0 : Rat) < 10000)
      (by decide +kernel : (0 : Rat) < 10 ^ 24) hq
    grind
  have hCycHi : (299792458 : Rat) * (3842 / 10 ^ 22) * 86400 * 1000 * (2728 / 100) < 2715 / 10000 := by
    have hq : (299792458 * 3842 * 86400 * 1000 * 2728 : Rat) * 10000 < (2715 : Rat) * 10 ^ 24 := by
      have hq0 : (299792458 * 3842 * 86400 * 1000 * 2728 : Rat) < (2715 * 10 ^ 20 : Rat) := by
        exact_mod_cast hCycHiNat
      grind
    have hdiv := rat_div_lt_of_mul_lt (by decide +kernel : (0 : Rat) < 10 ^ 24)
      (by decide +kernel : (0 : Rat) < 10000) hq
    grind
  have hSolRat : (2569 * 10 ^ 7 : Rat) <
      ((132712440000000000000 : Rat) / (299792458 * 299792458 * 149597870700)) / (3842 / 10 ^ 22) := by
    have hq : (2569 * 10 ^ 7 : Rat) * (299792458 * 299792458 * 149597870700 * 3842) <
        (132712440000000000000 * (10 ^ 22 : Rat)) * 1 := by
      have hq0 : (2569 * 10 ^ 7 * (299792458 ^ 2 * 149597870700 * 3842) : Rat) <
          (13271244 * 10 ^ 35 : Rat) := by exact_mod_cast hSolNat
      grind
    have hdiv := rat_div_lt_of_mul_lt (by decide +kernel : (0 : Rat) < 1)
      (by decide +kernel : (0 : Rat) < 299792458 * 299792458 * 149597870700 * 3842) hq
    grind
  have hLtclMargin : (1687 * 10 ^ 6 : Rat) < ((64839 : Rat) / 10 ^ 14) / (3842 / 10 ^ 22) := by
    have hq : (1687 * 10 ^ 6 : Rat) * 3842 < (64839 * 10 ^ 8 : Rat) * 1 := by
      have hq0 : (1687 * 10 ^ 6 * 3842 : Rat) < (64839 * 10 ^ 8 : Rat) := by exact_mod_cast hLtclNat
      grind
    have hdiv := rat_div_lt_of_mul_lt (by decide +kernel : (0 : Rat) < 1)
      (by decide +kernel : (0 : Rat) < 3842) hq
    grind
  exact ⟨hLtclRat, hDayRat, ⟨hCycLo, hCycHi⟩, ⟨hSolRat, hLtclMargin⟩⟩

theorem lense_thirring_iers_2010_equivalence {R : Type u} [Lean.Grind.CommRing R]
    (J r v : Vec3 R) :
    let jdotr := dot3 J r
    let r2 := dot3 r r
    let omegaScaled : Vec3 R :=
      ⟨3 * jdotr * r.x - r2 * J.x, 3 * jdotr * r.y - r2 * J.y, 3 * jdotr * r.z - r2 * J.z⟩
    let rxv := cross3 r v
    let vxj := cross3 v J
    cross3 ⟨2 * omegaScaled.x, 2 * omegaScaled.y, 2 * omegaScaled.z⟩ v =
      ⟨2 * (3 * jdotr * rxv.x + r2 * vxj.x),
       2 * (3 * jdotr * rxv.y + r2 * vxj.y),
       2 * (3 * jdotr * rxv.z + r2 * vxj.z)⟩ := by
  apply Vec3.ext <;> unfold cross3 dot3 <;> grind

theorem d106_vs_f64_step_parity_floor :
    ((1 : Rat) / 2 ^ 53) / ((1 : Rat) / 2 ^ 106) = 2 ^ 53 ∧
    (9007199254740992 : Nat) = 2 ^ 53 := by
  have hNat : (2 : Nat) ^ 53 * 2 ^ 53 = 2 ^ 106 := by decide +kernel
  have hRat : ((1 : Rat) / 2 ^ 53) / ((1 : Rat) / 2 ^ 106) = 2 ^ 53 := by
    have hq : (2 : Rat) ^ 53 * 2 ^ 53 = 2 ^ 106 := by exact_mod_cast hNat
    grind
  exact ⟨hRat, by decide +kernel⟩

end TriBodyVol3
