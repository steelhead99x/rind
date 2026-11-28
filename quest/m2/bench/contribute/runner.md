# [L] Run and validate a selected quest in the contributor's fork

## Goal

A signed-in contributor can claim one available quest, run it on an isolated
Linux runner, cancel or resume it, and see progress, validation and a draft PR.

## Plan

- Install a pinned steelhead99x/quest release on the runner. Use explicit fork
  scope for claims and PR creation. Prove against a fixture that a fork whose
  parent uses Quest cannot publish to the parent by default.
- Use GitHub App authorization with per-repository consent. Use a dedicated
  worktree or sandbox per run and broker GitHub writes outside model execution.
- Bind each run to the chosen quest, revision and provider connection. Persist
  claims, checkpoints and status across retries. Require independent review
  before marking a draft ready and leave merge policy with the maintainer.
- Ship the end-to-end pilot with a test contributor and one selected quest.
  Verify one successful draft, cancellation, and refusal at the budget cap.

## Required

- [Fork catalog](/quest/m2/bench/contribute/catalog.md) - provides selectable work
- [Budget enforcement](/quest/m2/bench/contribute/budget.md) - gates execution
- [Codex connection](/quest/m2/bench/contribute/codex.md) - supplies pilot inference
