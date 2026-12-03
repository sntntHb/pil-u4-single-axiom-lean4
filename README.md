# Resolution of Ulrich's Open 15-Symbol PIL Candidate `u4` (`FORM-20970`)

[![Verify Lean 4](https://github.com/sntntHb/pil-u4-single-axiom-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/pil-u4-single-axiom-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24696680.svg)](https://doi.org/10.5281/zenodo.24696680)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24696680](https://doi.org/10.5281/zenodo.24696680) ([Record 24696680](https://zenodo.org/records/24696680))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24696679](https://doi.org/10.5281/zenodo.24696679)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** settling Dolph Ulrich's remaining open 15-symbol candidate **`u4 = CCCpqrCCrCrsCqs`** ($`((p \to q) \to r) \to ((r \to (r \to s)) \to (q \to s))`$) for Positive Implicational Logic (`FORM-20970`, Fitelson & Peltier, *J. Automated Reasoning* 70, Article 5, 2026, DOI `10.1007/s10817-026-09752-1`, together with Fitelson's 2026 follow-up).

---

## Main Theorems Verified in Lean 4

In [`PILSingleAxiom.lean`](PILSingleAxiom.lean) (615 lines, 234 audited declarations, zero external imports, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **`u4_is_pil_theorem`:** Explicit Hilbert $`K, S`$ proof establishing $`\mathsf{DerivablePIL}\ u_4`$ (uses zero axioms).
2. **`u4_derivable_characterization`:** Proves that every formula derivable from $`u_4`$ under **arbitrary Substitution + Modus Ponens** (`Derivable`, and hence also Condensed Detachment `CDDerivable`) is a substitution instance of the linear sequence $`\mathsf{u4Seq}\ n`$ (symbol lengths $`15, 25, 23, 37, 35, \dots`$).
3. **`u4_derivable_size_ge_15` & `u4_not_single_axiom_for_PIL`:** Proves every derivable formula has symbol size $`\ge 15`$, refuting derivability of $`K`$ (size 5), $`S`$ (size 13), and $`I = p \to p`$ (size 3).

---

## Repository Contents

- [`PILSingleAxiom.lean`](PILSingleAxiom.lean) — Pure Lean 4 (`v4.36.0`) formal proof.
- [`verify_u4.py`](verify_u4.py) — Independent Python verification script (pure standard library).
- [`paper/pil_u4_single_axiom.tex`](paper/pil_u4_single_axiom.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean PILSingleAxiom.lean
python verify_u4.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
