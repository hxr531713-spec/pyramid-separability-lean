# Exact separability threshold for the Pyramid state under white noise

This repository formalizes the separability threshold along the line joining the two-qutrit Pyramid state to the maximally mixed state. The local Hilbert spaces are complex. The parameter $p$ is the fraction of white noise.

**Main result.** For $0 \le p \le 1$, the noisy state is separable if and only if $p \ge p_0$, where

$$
t_0 = \frac{3+\sqrt{5}-\sqrt{8+8\sqrt{5}}}{2}, \qquad
p_0 = \frac{9t_0}{4+9t_0} \approx 0.142725895569.
$$

Start with [Pyramid.noise_separable_iff](FormalProof/MainTheorem.lean#L65). The same file contains a separate result, `Pyramid.main_theorem`, on product overlap, positive partial transposes and the detection range of a particular witness. The unqualified `main_theorem` is a toolchain sanity check.

## How the proof works

1. [Definitions and product overlap](FormalProof/Lemmas.lean) specify the state, the noise model and separability. [Boundary](FormalProof/Boundary.lean) and [Orbit](FormalProof/Orbit.lean) establish the algebraic identities used below.
2. **Below the threshold**, a [separating functional](FormalProof/Separator.lean) excludes all separable states from the relevant side of the separating hyperplane.
3. **At the threshold**, [an explicit decomposition](FormalProof/Decomposition.lean) expresses the state as an equal mixture of ten product projectors. [Convexity](FormalProof/Convexity.lean) extends separability to the maximally mixed endpoint.

## Reproduce the checks

With Git, elan and Python 3.11 or 3.12 installed, run these commands from the repository root in a fresh Python environment. Lean and Mathlib are pinned to v4.36.0.

```sh
python -m pip install -r requirements.txt
python scripts/verify_conjecture.py
lake exe cache get
python scripts/check_clean.py
```

The [SymPy script](scripts/verify_conjecture.py) independently checks algebraic certificates. The [Lean audit](scripts/check_clean.py) scans the source files for placeholders, runs the Lake build and queries the axioms of 27 declarations including the threshold theorem. It accepts only `propext`, `Classical.choice` and `Quot.sound`. A successful audit ends with `PASS: build and axiom audit.`
