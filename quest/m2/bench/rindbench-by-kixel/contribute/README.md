# RindBench Contribute

## Goal

Contributors on iOS, Android, and the web can connect a supported model account,
allocate a share of its usage to rind, and start and track work on ready quests
through a single Contribute destination. The pilot targets steelhead99x/rind.

## Plan

- Decided 2026-11-28: Contribute is the fourth RindBench tab, alongside Bench,
  Learn, and Contender. The website has a matching destination. Both show the
  same account, budget, queue, and runs.
- Decided 2026-11-28: prefer percentage controls. Estimate dollars when
  pricing is available and label the estimate. The enforcement unit is the
  measured provider allowance or a contributor-defined monthly limit.
- Pin steelhead99x/quest on the runner. The mobile and web clients use its
  service API. Model execution and repository writes stay on isolated runners.
- Start with one contributor-selected quest and one Codex draft PR. Add
  opt-in continuous selection once the pilot can stop at its usage limit
  and preserve work across interruptions. Maintainers keep merge authority.
