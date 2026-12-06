# [L] Audit build and CI cost

## Goal

Run the `cost` audit: `quest audit cost` prints what it checks, what each finding becomes, and how to plan its next run.

## Plan

Mutation testing is out of scope: the maintainer chose on 2026-11-29 to delete it all, after its weekly campaign stopped finishing and its finds came from targeted runs. Don't recommend bringing it back without new evidence.

## Audit

- cost

## Required

- [m0](/quest/m0/README.md) - the audit runs after it
