# math

AI-assisted investigations of integer sequences and elementary cellular automata, with formal proofs in Lean 4.

## Formal proofs

| OEIS | Result | Verification reported |
| --- | --- | --- |
| [A344734](https://oeis.org/A344734) | Closed forms for divisibility checking numbers, a recurrence, and the initial exception at modulus 1 | Lean 4.36.0 / Mathlib 4.36.0; 2 unused simp-argument warnings |
| [A037096](https://oeis.org/A037096) | Exact multiplicity of `X + 1` in the binary-digit polynomials of powers of 3 over `ZMod 2` | Lean 4.36.0 / Mathlib 4.36.0; no warnings |
| [A334509](https://oeis.org/A334509) | Rule 41: pure periodicity and least period `lcm(4,n)` for ring widths `n ≥ 7` | Lean 4.36.0 / Mathlib 4.36.0; 7 deprecation warnings |

The three source files in [`Proofs/`](Proofs/) are byte-for-byte copies of the versions reported to have passed kernel checking, with no `sorryAx` or custom axioms in the reported principal theorems. The reports were supplied by the repository owner's local verification; CI for this assembled project has not yet been run.

### Highlights

- **A344734:** for the least positive `x` with `m ∣ 10*x+1`, the four coprime residue classes modulo 10 give affine formulas, with a special case at `m=1`.
- **A037096:** for `n ≥ 3`, the multiplicity is exactly `3 * 2^(n-2) - 1`.
- **A334509:** a four-phase traveling pattern yields an orbit formula for every time, no transient, and a characterization of all positive periods.

## Reproduce

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake update
lake exe cache get
lake build
```

To inspect the individual theorem dependencies:

```sh
lake env lean Proofs/A344734.lean
lake env lean Proofs/A037096.lean
lake env lean Proofs/A334509.lean
```

The files include `#print axioms` commands for the main results. The toolchain and Mathlib release are pinned to the reported verification versions.

## Experimental work

- [`drafts/A334511.lean`](drafts/A334511.lean): independent Rule 9 derivation, with least eventual period `lcm(2,n)` for `n ≥ 11`. Prior work was reported found during the investigation; this is not claimed as a new result. Lean kernel verification is still pending; excluded from the default build.
- [`experiments/`](experiments/): independent Python numerical checks for A037096, A334509, and A334511. These are supplementary tests, not formal proofs.

## Scope and provenance

These investigations were developed with ChatGPT (GPT-6.2) and locally checked by the user where indicated. No claim of first discovery or mathematical novelty is made. A conjecture label in OEIS does not establish that no prior proof exists. Check the linked sequence pages and relevant literature before citing a result as new.
