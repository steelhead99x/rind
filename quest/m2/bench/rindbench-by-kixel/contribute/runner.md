# [L] Run and validate a selected quest in the contributor's fork

## Goal

A signed-in contributor can claim one available quest, run it on an isolated
Linux runner, cancel or resume it, and see progress, validation and a draft PR.

## Plan

- Install a pinned steelhead99x/quest release on the runner. Use explicit fork
  scope for claims and PR creation. Prove against a fixture that a fork whose
  parent uses Quest cannot publish to the parent by default.
- Use GitHub App authorization with per-repository consent. Use an
  isolated sandbox or disposable runner for each job. Create its worktree
  inside that boundary. Exclude other runs’ files, shared writable Git state,
  and broker credentials, including during validation.
- Check the quest’s declared hosts and validation prerequisites against
  available runner capabilities before taking a claim. Report the missing
  capability to the contributor when it cannot run.
- Bind each run to the chosen quest, revision and provider connection. Persist
  claims, checkpoints and status across retries. Require independent review
  before marking a draft ready and leave merge policy with the maintainer.
  Broker all GitHub writes outside model execution. Before any billable model
  call, atomically create the canonical quest branch in the authorized fork
  with an empty claim commit from the selected base. Only one writer may
  create that ref. The catalog shows the reservation as a branch claim.
  Require explicit maintainer authorization for these reservation pushes.
  Keep implementation commits and the draft local until the maintainer
  separately approves publication, as required for the pilot. Release a
  canceled reservation only if its fork ref still matches the claim commit.
- Ship the end-to-end pilot with a test contributor and one selected quest.
  Verify one successful draft, cancellation, and refusal at the budget cap.

## Required

- [Fork catalog](/quest/m2/bench/rindbench-by-kixel/contribute/catalog.md) - provides selectable work
- [Budget enforcement](/quest/m2/bench/rindbench-by-kixel/contribute/budget.md) - gates execution
- [Codex connection](/quest/m2/bench/rindbench-by-kixel/contribute/codex.md) - supplies pilot inference
