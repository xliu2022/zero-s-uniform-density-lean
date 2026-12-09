# Verification procedure

Run the final check only after all mathematical source edits have stopped:

```bash
python3 scripts/verify.py
```

The script creates `verification/verification.json` and separate build, statement, axiom, and orchestration logs. A successful exit verifies the current snapshot; it does not mean that every proposition declared as a target has been proved. The project's mathematical status remains a separate statement.

In the current version the exact main target has an actual proof:
`GeneralUniformTuran.characterization : GeneralUniformTuran.CharacterizationStatement`.
`Checks/Characterization.lean` checks this type, the fully expanded native
supremum, and the full finite-host forcing quantifiers. These are part of the
independent statement checks and the transitive axiom audit below.

The checks are:

1. Scan local Lean files for `sorry`, `admit`, and `axiom` tokens, ignoring nested comments, string and character literals, and escaped identifiers. Compilation and the axiom audit supplement this lexical screen.
2. Require every local mathematical module to be reachable from `GeneralUniformTuran.lean`, and every independent check module to be reachable from `Checks.lean`.
3. Check the manifest and each dependency's actual Git revision against `scripts/dependency-lock.json`. Tracked dependency sources must be clean except for the exact approved UniformTuran compatibility patch. Untracked source files are rejected.
4. Check the actual Lean binary's version and commit, then build both `GeneralUniformTuran` and `Checks`. Local mathematical and check-module warnings fail the gate; the documented dependency-patch status warning does not.
5. Execute each independent file under `Checks/` directly, so its commands run even when Lake has cached its compiled module.
6. Execute `Checks/Axioms.lean` and require its source-module provenance audit, including private declarations, to cover GeneralUniformTuran, UniformTuran, DensityHalesJewett, and ShelahHalesJewett. Every transitive axiom must be one of `propext`, `Classical.choice`, and `Quot.sound`.
7. Compare before/after SHA-256 snapshots of the complete local Lean source set, Lake configuration and manifest, scripts, dependency lock, and compatibility patches. Recheck dependency source state. Any change during the run fails verification.

The JSON report contains source statistics, audited declaration counts by originating module root, exact commands and exit codes, dependency pins, and the source-freeze result. Declaration-keyword counts are explicitly lexical statistics; the Lean axiom report supplies the actual audited declaration count.

`python3 scripts/verify.py --self-test` exercises only the lexical scanner. It neither builds the project nor writes a final verification report. No failed gate is converted into a passing report, and the verifier does not change dependency sources or automatically weaken its checks.
