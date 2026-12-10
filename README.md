# Sine beta is tail trivial

Lean formalisation of Theodoros Assiotis and Kohei Suzuki, *Sineβ is tail trivial*, arXiv:2610.10849v1.

For every β > 0, the intensity-one Sineβ process has a trivial raw tail σ-field. The formalisation includes both the DLR uniqueness proof and the correlation-decay proof, extremality in the full fixed-kernel Gibbs class, L² ergodicity of the associated reversible diffusion, and the capacity-quasi-everywhere collision dichotomy with threshold β = 1.

The root module is [SineBetaTailTriviality.lean](SineBetaTailTriviality.lean). The public namespaces and theorem names are preserved.

## Build and check

Use the Lean version recorded in lean-toolchain.

~~~sh
lake build
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh
~~~

The build obtains only pinned public dependencies. Companion mathematical sources are included under vendor/. Python checks require Python 3.11 or later. Comparator requires Linux and working Bubblewrap namespaces. The verification scripts perform expensive builds and proof checks when invoked.

[Result correspondence](CORRESPONDENCE.md) · [Mathematical differences](CORRECTIONS.md) · [Verification commands](VERIFICATION.md) · [Recorded results](VERIFICATION_REPORT.md) · [Dependencies](DEPENDENCIES.md)

This distribution uses the [Apache License 2.0](LICENSE). Retained third-party notices are listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
