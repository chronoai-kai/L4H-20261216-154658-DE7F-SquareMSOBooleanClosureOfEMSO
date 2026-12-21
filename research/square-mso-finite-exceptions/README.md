# Finite exceptions for the Boolean closure of EMSO

Lean proves that the conjecture on square pictures is equivalent to agreement for all sufficiently large side lengths. For each MSO sentence, the Boolean combination of EMSO sentences and the cutoff may depend on that sentence. Establishing such eventual agreement for arbitrary sentences remains open.

For a fixed size, first-order formulas can name each row and column using only the directed successors. A characteristic formula checks the size and all letters of one square picture. Disjoining those formulas over the accepted pictures gives a Boolean combination for the finite range of small sizes. One more first-order sentence tests whether the row with zero-based index equal to the cutoff exists. This test selects the large-size formula above the cutoff and the finite combination on the other sizes.

The source question comes from Oliver Matz's suggestion in the Open Problem Garden discussion of Étienne Grandjean's problem. The public discussion of the single-mark projection uses a uniform formula across all sizes. The reduction here shows that allowing finitely many exceptional sizes gives an equivalent conjecture. [Registered source](https://github.com/lean4human/L4H-20261216-154658-DE7F-SquareMSOBooleanClosureOfEMSO/blob/3e40bc09203969506be3d7b89a0d9c3dcb5094a7/README.md) · [Single-mark reduction](https://github.com/lean4human/L4H-20261216-154658-DE7F-SquareMSOBooleanClosureOfEMSO/issues/2#issuecomment-7789314151)

## Verification

From the repository root, with the pinned Lean environment and mathlib cache available, run:

```sh
set -eu
repo_root="$(pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$repo_root/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_root/research/square-mso-finite-exceptions/"*.lean "$build_dir/"
cd lean/environment
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target Address OneCell Bounded FiniteExceptions; do
    lean --trust=0 -o "$module.olean" "$module.lean"
  done
' sh "$build_dir"
```

With Lean 4.35.0 and the topic's pinned mathlib revision, the final axiom audit for `SquarePictures.target_iff_eventual_agreement` reports `propext`, `Classical.choice` and `Quot.sound`.

Original research and exposition are provided under CC BY 4.0.
