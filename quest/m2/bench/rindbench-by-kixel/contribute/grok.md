# [M] Connect Grok for metered quest runs

## Goal

A contributor can launch a bounded Grok quest run and optionally hand a
selected quest to Grok Bot through the supported flow.

## Plan

- Use Grok Build's documented headless or ACP interface with an authorized
  user-owned credential. Validate usage and a cap refusal.
- Use Grok Bot's deep link for a manually confirmed handoff. Keep the
  handoff out of automatic scheduling unless a supported dispatch API and
  enforceable metering are available.
- References: https://docs.x.ai/build/overview and https://docs.x.ai/grok-bot/deep-links

## Required

- [Runner pilot](/quest/m2/bench/rindbench-by-kixel/contribute/runner.md) - defines the provider adapter surface
