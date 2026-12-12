# [S] Stop the merge queue's mbx builds starting from a cold target

## Goal

On the `public` slots, x86_64 `Build` jobs that compile the whole dependency graph (500+ `Compiling` lines) fall from about a third of builds to the exceptions a dependency or toolchain change causes, so builds write about 1 GB, not 3-6 GB ([measured on kixel-ai/rind#1746](https://github.com/kixel-ai/rind/pull/1746#issuecomment-7648731928)).

## Plan

Of 30 builds of 60 s or more after #1746, 9 recompiled everything and 6 of those wrote 3-6 GB; the rest wrote about 1 GB. Something drops the slot's managed target between jobs. Candidates, none checked:

- `queue-build.yml`'s version stamp runs `mbx clean --under "$RUNNER_WORKSPACE"` whenever the slot's mbx version differs from the last job's. Hosts update mbx (2.0.0 to 2.0.1 around 12-11), and each public slot has its own stamp.
- The job-boundary `mbx gc` evicting rind's target from the 8 GiB pool the public slots share with other repositories (dotfiles' `ci-slot/README.md`).
- A slot guest restart or home reset.

Compare the slot's `target.root` (`<home>/mbx-targets/targets/v1/`) and `mbx stats` before and after a cold job on a slot host, with root where the guest is not visible from the host's shell (it is not on fedora or desktop's). Fix the cause where it lives, in `kixel-ai/dotfiles` if it is slot configuration. Re-measure with `admin/queue-writes.py`.

## Related

- [Inherit runner remote mbx cache and add mbx to aarch64 in queue-build.yml](/quest/m1/queue-mbx-remote-cache.md) - remote hits cut compile time but not the target's rewrite
