# Ballantine–Beck–Merca Conjecture 1(ii): complete Lean proof

Humza Anwar — human-directed, AI-assisted Project Euclid research, December 27, 2026.

**Exact theorem:** `Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three`, for every natural number n ≥ 21. The definitions of pre, oddCount and distinctCount are verbatim from Google DeepMind Formal Conjectures (local upstream checkout commit 5f2098d5aa4410777edbbc2d49b5b8671eec7835).

**Certification:** Lean 4.36.0 / Mathlib v4.36.0; final exit 0 and transitive axioms [propext, Classical.choice, Quot.sound]. SolutionAlternate uses independent bitmask lower-bound certificates and has the same clean audit. No claim of research priority or peer-review acceptance is made. This is a locally verified proof package, not an accepted registry submission.

## Reproduce

The original proof replay was verified on the Mac in the original research directory:

    bash ~/Downloads/triple-product-partitions-20261227-152149/replay.sh

For this standalone module-system repository, run:

    lake update
    lake exe cache get
    lake build
    lake env lean Solution.lean
    lake env lean SolutionAlternate.lean

The original local verification used bounded sequential Lean invocations. The complete source rebuild may take several minutes, and .olean outputs can occupy around 1–2 GB. No external solver or native_decide is needed.

## Mathematical idea

Euler equates counts of odd-part and distinct-part partitions. Triple-product reconstruction follows from the generalized Selfridge–Straus multiset theorem and reconstruction with at least three ones. The exceptional odd-part input families inject into distinct partitions whose triple products collide. The proof handles n ≥ 140 and odd n ≥ 77 uniformly; all short and remaining cases reduce to checked finite witness/count certificates. The final theorem discharges every range. PROOF.md records an earlier, independent computer-assisted mathematical proof with a larger cutoff.

## Source attribution

Ballantine, Beck and Merca, *Partitions and elementary symmetric polynomials – an experimental approach*, arXiv:2408.13346, Conjecture 1(ii). Formal Conjectures upstream source: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean

Selfridge–Straus, *On the determination of numbers by their sums of a fixed order*, Pacific J. Math. 8 (1958). The generalized multiset reconstruction adapts the Apache-2.0 Lean proof by Linmiao Xu (https://github.com/linrock/math-proofs/tree/a2d6dcb99d4f11469cbb40c18959357031786c4c/erdos-494). Original copyright notice retained in SmallSound.lean. Formal Conjectures definitions are Apache-2.0; original sources should be credited in any external submission.

## Status

No public submission or announcement was made. Independent novelty and mathematical review remain pending. The module-system port and Comparator configuration are provided for registry preflight.
