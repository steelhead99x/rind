# [L] Speed up the specifications the vector suites execute

## Goal

Run the existing Lean specification tests faster while checking the same vectors and seeded cases against the same formal definitions.

## Plan

Profile the spec-test groups with an already built spec-server. Optimize the computation that dominates execution. If it needs a faster executable definition, prove it equal to the original over the tested domain and bind the code the server calls to that theorem. The reference must stay independent of rind's implementation. Record group times and CPU on identical inputs before and after, including any change to proof-checking or build cost.

## Related

- [Build spec-server once](https://github.com/kixel-ai/rind/pull/1172) - owns the repeated build across test groups
- [Lean speed measurements](https://github.com/kixel-ai/rind/pull/1176) - owns compiler and cache tuning
