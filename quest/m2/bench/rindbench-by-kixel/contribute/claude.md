# [M] Connect Claude for metered quest runs

## Goal

A contributor can run a Claude agent with their own authorized API billing,
see usage, and enforce a monthly contribution limit.

## Plan

- Use the Claude Agent SDK with user-owned API credentials first. Evaluate
  Claude Platform Linked Billing OAuth for eligible API organizations, and
  use only the usage data granted to the connection.
- Exercise login or credential setup, revocation, per-run usage and a cap
  refusal. Keep Claude.ai personal subscription credentials out of the app.
- Reference: https://platform.claude.com/docs/en/manage-claude/oauth-apps/linked-billing

## Required

- [Runner pilot](/quest/m2/bench/rindbench-by-kixel/contribute/runner.md) - defines the provider adapter surface
