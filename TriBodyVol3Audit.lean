import Lean

open Lean

private def targets : List (String × Name) :=
  [ ("IVV-TB3-01", `TriBodyVol3.rat_sq_nonneg)
  , ("IVV-TB3-01", `TriBodyVol3.rat_sq_eq_zero)
  , ("IVV-TB3-03", `TriBodyVol3.rat_div_pos)
  , ("IVV-TB3-03", `TriBodyVol3.rat_div_le_one)
  , ("IVV-TB3-01", `TriBodyVol3.rat_div_le_of_mul_le)
  , ("IVV-TB3-02", `TriBodyVol3.twoSum_algebraic)
  , ("IVV-TB3-02", `TriBodyVol3.twoProd_algebraic)
  , ("IVV-TB3-01", `TriBodyVol3.vec4_parallelogram_identity)
  , ("IVV-TB3-01", `TriBodyVol3.sqNorm4_nonneg)
  , ("IVV-TB3-01", `TriBodyVol3.sqNorm4_eq_zero_iff)
  , ("IVV-TB3-01", `TriBodyVol3.sub4_eq_zero_iff)
  , ("IVV-TB3-01", `TriBodyVol3.sali_parallelogram_bounds)
  , ("IVV-TB3-06", `TriBodyVol3.sali_ortho_345_certified)
  , ("IVV-TB3-01", `TriBodyVol3.sali_tangency_exponential_collapse)
  , ("IVV-TB3-02", `TriBodyVol3.hessian_1pn_henon_symmetric)
  , ("IVV-TB3-02", `TriBodyVol3.henon_tidal_harmonic_traceless)
  , ("IVV-TB3-02", `TriBodyVol3.mul4_assoc)
  , ("IVV-TB3-02", `TriBodyVol3.trans4_mul4)
  , ("IVV-TB3-02", `TriBodyVol3.eye4_symplectic)
  , ("IVV-TB3-02", `TriBodyVol3.drift4_symplectic)
  , ("IVV-TB3-02", `TriBodyVol3.kick4_symplectic)
  , ("IVV-TB3-02", `TriBodyVol3.sp4_mul_closed)
  , ("IVV-TB3-02", `TriBodyVol3.mul4_neg4_left)
  , ("IVV-TB3-02", `TriBodyVol3.neg4Block_neg4Block)
  , ("IVV-TB3-02", `TriBodyVol3.j4_sq_neg_eye4)
  , ("IVV-TB3-02", `TriBodyVol3.sp4_inverse_formula)
  , ("IVV-TB3-02", `TriBodyVol3.det4_eye4)
  , ("IVV-TB3-02", `TriBodyVol3.det4_mul_drift4_left)
  , ("IVV-TB3-02", `TriBodyVol3.det4_mul_kick4_left)
  , ("IVV-TB3-02", `TriBodyVol3.yoshida4_step_symplectic)
  , ("IVV-TB3-02", `TriBodyVol3.det4_mul_yoshida4_left)
  , ("IVV-TB3-02", `TriBodyVol3.yoshida4_all_steps_symplectic_and_det_one)
  , ("IVV-TB3-03", `TriBodyVol3.poincare_linear_crossing_bounds)
  , ("IVV-TB3-03", `TriBodyVol3.poincare_symplectic_crossing_determinism)
  , ("IVV-TB3-01", `TriBodyVol3.poincare_h0_1pn_certified)
  , ("IVV-TB3-04", `TriBodyVol3.henon_c3_symmetry_and_escape_threshold)
  , ("IVV-TB3-02", `TriBodyVol3.yoshida4_q2cbrt_exact)
  , ("IVV-TB3-05", `TriBodyVol3.det2_mul)
  , ("IVV-TB3-05", `TriBodyVol3.det2_eye2)
  , ("IVV-TB3-05", `TriBodyVol3.det3Mat_mul)
  , ("IVV-TB3-05", `TriBodyVol3.det3Mat_eye3)
  , ("IVV-TB3-05", `TriBodyVol3.burau_b3_relations)
  , ("IVV-TB3-05", `TriBodyVol3.burau_b4_relations)
  , ("IVV-TB3-05", `TriBodyVol3.swapAdj_involution)
  , ("IVV-TB3-05", `TriBodyVol3.lkWord_append)
  , ("IVV-TB3-05", `TriBodyVol3.lkWord_inv)
  , ("IVV-TB3-05", `TriBodyVol3.b3_pure_commutator_det_one)
  , ("IVV-TB3-05", `TriBodyVol3.pure_commutator_lk_and_det_one)
  , ("IVV-TB3-05", `TriBodyVol3.cyclotomic_b3_b4_exact_matrices_and_norms)
  , ("IVV-TB3-05", `TriBodyVol3.mul2_assoc)
  , ("IVV-TB3-05", `TriBodyVol3.mul3_assoc)
  , ("IVV-TB3-05", `TriBodyVol3.b3_squier_step_preserved)
  , ("IVV-TB3-05", `TriBodyVol3.b4_squier_step_preserved)
  , ("IVV-TB3-05", `TriBodyVol3.b3_squier_word_preserved)
  , ("IVV-TB3-05", `TriBodyVol3.squier_hermitian_unitarity_symbolic)
  , ("IVV-TB3-05", `TriBodyVol3.squier_forms_hermitian_self_adjoint)
  , ("IVV-TB3-05", `TriBodyVol3.bn_dfa_hysteresis_deadbands_strict)
  , ("IVV-TB3-05", `TriBodyVol3.bn_dfa_canonical_trace_5epoch)
  , ("IVV-PNT-TB3-01", `TriBodyVol3.lense_thirring_energy_orthogonal_and_polar_torque)
  , ("IVV-PNT-TB3-01", `TriBodyVol3.lense_thirring_polar_vs_equatorial_2x)
  , ("IVV-PNT-TB3-01", `TriBodyVol3.lense_thirring_iers_2010_equivalence)
  , ("IVV-PNT-TB3-01", `TriBodyVol3.iau2024_ltcl_87sr_chronometry_certified)
  , ("IVV-PNT-TB3-02", `TriBodyVol3.d106_vs_f64_step_parity_floor)
  ]

private def jsonRow (gate : String) (nm : Name) (axs : List Name) : String :=
  let axStr := String.intercalate ", " (axs.map fun a => "\"" ++ a.toString ++ "\"")
  "    {\"gate\": \"" ++ gate ++ "\", \"theorem\": \"" ++ nm.toString ++
  "\", \"status\": \"KERNEL_ONLY\", \"axioms\": [" ++ axStr ++ "]}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TriBodyVol3 }] {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut rows : List String := []
  let mut passed : Nat := 0
  for (gate, nm) in targets do
    let some _ := env.find? nm
      | throw <| IO.userError ("MISSING THEOREM: " ++ nm.toString)
    let (axioms, _) ← ((Lean.collectAxioms nm : CoreM (Array Name))).toIO
      { fileName := "TriBodyVol3Audit.lean", fileMap := FileMap.ofString "" } { env := env }
    for ax in axioms do
      if !(ax ∈ allowed) then
        throw <| IO.userError ("FORBIDDEN AXIOM " ++ ax.toString ++ " in " ++ nm.toString)
    rows := rows ++ [jsonRow gate nm axioms.toList]
    passed := passed + 1
    IO.println s!"PASS [{gate}] {nm} : axioms = {axioms.toList}"
  IO.FS.createDirAll "generated"
  let body := String.intercalate ",\n" rows
  let manifest :=
    "{\n" ++
    "  \"archive\": \"TriBody-Vol3-Lean-Verification-Final\",\n" ++
    "  \"lean_version\": \"4.36.0\",\n" ++
    "  \"preprint_doi\": \"10.5281/zenodo.24935391\",\n" ++
    "  \"software_doi\": \"10.5281/zenodo.24974257\",\n" ++
    "  \"audited_count\": " ++ toString passed ++ ",\n" ++
    "  \"total_targets\": " ++ toString targets.length ++ ",\n" ++
    "  \"kernel_only\": true,\n" ++
    "  \"theorems\": [\n" ++ body ++ "\n  ]\n}\n"
  IO.FS.writeFile "generated/proof-manifest.json" manifest
  IO.println ("VERIFIED " ++ toString passed ++ "/" ++ toString targets.length ++ " TriBodyVol3 KERNEL_ONLY -> generated/proof-manifest.json")
