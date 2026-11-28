# [S] List available quests from the selected rind fork

## Goal

A runner can emit a ranked catalog of quests from the selected fork's pinned
default-branch checkout, with paths, titles, and claim information for its
clients.

## Plan

- Use Quest CLI for the ranking and declared dependencies. Determine claims
  from the selected fork's own open PRs and quest branches. Verify the checkout
  matches the requested fork and report the exact revision with the catalog.
- Quest's GitHub bulk discovery walks the fork chain. Use explicit repository
  scope for claim reads, including pagination. Fail if it cannot be verified.
- Exercise the CLI on the real fork and cover a held and an available quest.
