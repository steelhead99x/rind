# [M] Connect Codex and verify metered inference

## Goal

The provider adapter can connect an eligible ChatGPT account with the
runner’s authorization flow and run a bounded Codex turn on a self-hosted
runner. Verify the flow with an integration client before the app and web
clients ship.

## Plan

- Use the documented Sign in with ChatGPT and Codex app-server integration,
  including explicit plan-use consent and token refresh. Test disconnect and
  expiry. Use a user-owned API credential where subscription access is absent.
- Verify which usage totals and reset windows the official connection exposes.
  Route all model calls through the runner's budget enforcement before
  enabling them for the pilot.
- A remotely hosted subscription integration needs applicable OpenAI access.
  Keep the self-hosted pilot and API path usable independently.
- Reference: https://developers.openai.com/siwc/token-sharing-open-source

## Required

- [Budget enforcement](/quest/m2/bench/rindbench-by-kixel/contribute/budget.md) - bounds and meters each pilot call
