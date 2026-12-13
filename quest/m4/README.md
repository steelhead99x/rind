# m4: adoption, layout, and deferred external waits

## Goal

Adoption beyond MoQ ([adoption](/quest/m4/adoption/README.md)), pre-1.0 public API cleanup ([api-cleanup](/quest/m4/api-cleanup/README.md)), workspace
layout cleanup ([repo-layout](/quest/m4/repo-layout/README.md)), and work
deferred by priority or waiting on an outside party, an upstream release, a
final standard (FN-DSA, HQC, CFRG hybrid KEMs), or contributor-owned hardware.

## Plan

Quests blocked on the outside world record their condition directly under
`## Waiting` (see [kixel-ai/quest](https://github.com/kixel-ai/quest)), with a
concrete command or URL to check whether the condition holds. Ranked behind
formal verification (`m1` through `m3`) and ahead of performance and parked
work (`m5`).
