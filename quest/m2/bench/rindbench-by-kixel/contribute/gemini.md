# [M] Connect Google Gemini for metered quest runs

## Goal

A contributor can connect a Gemini API project or supported Google Cloud
identity, run a quest, and see and cap its contribution usage.

## Plan

- Support user-owned project credentials. Evaluate a scoped Google Cloud
  authorization flow for projects that enable Gemini through Google Cloud.
  Verify which project totals, quotas and reset windows can be read without
  requesting unrelated account access.
- Exercise a run, usage reconciliation, revocation and a cap refusal.
- Reference: https://ai.google.dev/gemini-api/docs/rate-limits

## Required

- [Runner pilot](/quest/m2/bench/rindbench-by-kixel/contribute/runner.md) - defines the provider adapter surface
