# [L] Enforce monthly contributor allocations across clients

## Goal

A runner API reports per-provider usage and enforces a monthly contributor
allocation, using percentages wherever the provider’s metering permits. Both
clients consume that API. Verify its behavior before either client ships.

## Plan

- Prefer an allocation percentage of a provider-reported monthly limit. When
  none is available, use a percentage of a contributor-defined monthly
  envelope or offer a fixed cap in a unit the runner can bound. Label source,
  scope, unit and reset window. Show unavailable external totals explicitly.
- Estimate dollars when current prices and usage units support it. Do not
  represent the estimate as an invoice or a provider's remaining allowance.
- Use a durable ledger to reserve worst-case usage before each bounded model
  request, reconcile idempotently, and pause before an unaffordable request.
  Test concurrent jobs, retries, cancellation, unknown usage, reset and
  lowering a limit. Disconnect and pause must prevent new reservations.
- A connection without a reliable pre-call bound stays unavailable for
  delegated execution until a hard limit can be enforced.
