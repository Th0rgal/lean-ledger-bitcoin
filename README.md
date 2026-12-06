# lean-ledger-bitcoin

A small Lean 4 kernel that is compiled into Ledger's two Bitcoin apps and replaces some of
their security checks:

- the C app on BOLOS (`LedgerHQ/app-bitcoin@f010982d`, Nano S+ and Nano X, ARM Thumb);
- the Rust app on Vanadium (`LedgerHQ/vanadium@ace8e969`, Flex, RV32IMAC).

The apps stay C and Rust. Parsing, cryptography, display and transport are not Lean.

## What to read

| File | What it is |
| --- | --- |
| [`Spec.lean`](Spec.lean) | What the compiled kernel guarantees: 20 statements, each "accepts exactly when" or an equality, written with natural numbers. Statements only. |
| [`BitcoinLedger/FreestandingKernels.lean`](BitcoinLedger/FreestandingKernels.lean) | The kernel: the only Lean code that runs on the device. 31 exported functions, each called by at least one app, no imports. |
| [`Proofs/KernelSpec.lean`](Proofs/KernelSpec.lean) | The proof of every statement of `Spec.lean` (`kernel_meets_spec`), with one accepted and one rejected input for each. |
| [`scripts/check_kernel_spec.py`](scripts/check_kernel_spec.py) | Which exports have a statement, which do not and why. It fails if an export is called by neither app. |

`Spec.lean` currently covers 24 of the 31 exports. The other 7 are listed in
`scripts/check_kernel_spec.py` with the reason. The main gaps:

- **One buffer function has no statement yet.** The kernel has an explicit memory model: a
  buffer is a value, a write returns the updated buffer, and every function that writes
  returns the buffer it wrote. `turbo-lean` (branch `feat/freestanding-linear-buffers`)
  compiles that model to loads and stores and refuses a function that does not use its
  mutable buffer linearly; that check is trusted, not proved. The dual-UTXO check, the
  CompactSize reader, the BIP-32 export path check, both sorts and the amount formatter have
  a statement. The statement about the Miniscript checker is not written yet.
- **Statements still phrased against the app model.** The pubkey-export prefix check
  and the two Miniscript timelock argument checks are proved equal to definitions in
  `InternalSpec/` (see `Proofs/FreestandingKernels.lean`) and have not been restated here.
- **Trusted, not proved:** `turbo-lean`'s extraction to LLVM IR, clang and lld, and the C
  and Rust call sites. They are checked by differential tests only.

## What is not part of the claim

`InternalSpec/`, the other `BitcoinLedger/*` modules and the other `Proofs/*` files are a
host-side Lean model of the two apps (state machine, PSBT validation, wallet policies) with
its own theorems. It is used as a test oracle (`Tests/BolosDifferential.lean`,
`Tests/VanadiumDifferential.lean`) and as the source of the reference definitions used in
`Proofs/FreestandingKernels.lean`. It does not run on the device, and its theorems say
nothing about the C and Rust code.

## Checks

```bash
python3 scripts/check_kernel_spec.py   # coverage gate
lake build Proofs                      # all proofs
lake build Tests.AxiomAudit            # only propext and Quot.sound are allowed
```

## Integration and measurements

- Patches: [`ffi/bolos/patches/`](ffi/bolos/patches/) and [`ffi/vanadium/patches/`](ffi/vanadium/patches/).
  The BOLOS patch embeds the generated LLVM IR; about 1,150 of its lines are hand-written.
- Kernel build: [`scripts/build-freestanding.sh`](scripts/build-freestanding.sh) (needs clang and `lean-native` from `turbo-lean`, branch `feat/freestanding-linear-buffers`).
- Measurements: the JSON files in [`benchmarks/`](benchmarks/). Files named `*.experimental.json` are marked `experimental_nonvalidated`.
- Upstream findings: [`docs/spec-cards/vanadium-upstream-bugs.md`](docs/spec-cards/vanadium-upstream-bugs.md).

## Ecosystem & Verified Lean 4 Stack

`lean-ledger-bitcoin` builds and verifies its Lean 4 specifications and freestanding kernels with `turbo-lean` and `lean-native` as part of the broader verified Lean 4 stack:

- **[`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean)** — Incremental Lean 4 build engine, warm Zygote verification workers, content-addressed artifact store, and `audit-spec` contract checker.
- **[`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native)** — Formally verified native compiler lowering Lean 4 LCNF directly to C-ABI, SIMD, and GPU kernels.
- **[`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys)** — Standalone `libleanrt.a`-only systems runtime (WAL/CAS/LSM storage, shared-memory IPC, HTTP/1.1, JSON-RPC 2.0, Landlock sandboxing, and exported C-ABI gates).
- **[`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui)** — GPU-accelerated native Lean 4 UI framework (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with kernel-checked layout, damage, focus, and atlas specs.
- **[`Th0rgal/orb`](https://github.com/Th0rgal/orb)** — Multi-agent orchestration platform, native desktop client, and verified mission runtime.
- **[`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity)** — Formally verified smart-contract compiler and proof infrastructure in Lean 4.
- **[`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg)** — Verified Lean 4 media demuxing, decoding, and FFmpeg pipeline components.
- **[`Th0rgal/lean-ledger-bitcoin`](https://github.com/Th0rgal/lean-ledger-bitcoin)** *(this repo)* — Verified Bitcoin protocol and Ledger hardware-wallet logic in Lean 4.
- **[`Th0rgal/leanvm-xmss-lean4`](https://github.com/Th0rgal/leanvm-xmss-lean4)** — Lean 4 formalization and native implementation of LeanVM / XMSS post-quantum signatures.
- **[`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos)** — Native local-first photo library and viewer built on the verified Lean 4 stack.
