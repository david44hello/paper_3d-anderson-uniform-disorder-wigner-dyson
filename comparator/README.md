# Comparator Verification

This folder contains the `lake comparator` challenge file (`Challenge.lean`), the configuration (`comparator.json`), and the Lake manifest setup for checking all 42 declarations in the formalization against the frozen theorem statements (all concrete main statements of Sections 1, 5.3, and 6, the concrete external-interface non-vacuity witness, and all 32 unconditional deterministic Mathlib cores plus the abstract consistency witness).

## How to verify

From a checkout with the pinned Lean 4.35.0 toolchain and packages, stage `lean/Anderson3DGOE`, `lean/Anderson3DGOE.lean`, `lean/lean-toolchain`, and `lean/lake-manifest.json` together with `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` into a single Lake workspace, then run:

```bash
lake comparator
lake comparator --paranoid
```

(The standalone build in `lean/` via `./scripts/check.sh` does not require staging.)

For standalone NanoDa 0.4.32 verification, configure `external_kernels.nanoda` to point to `nanoda_bin` (version 0.4.32) with `enable_nanoda` set to `false`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
