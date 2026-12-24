# [S] Stop the merge queue's mbx builds starting from a cold target

## Goal

On the `public` slots, x86_64 `Build` jobs that compile the whole dependency graph (500+ `Compiling` lines) fall from about a third of builds to the exceptions a dependency or toolchain change causes, so builds write about 1 GB, not 3-6 GB ([measured on kixel-ai/rind#1746](https://github.com/kixel-ai/rind/pull/1746#issuecomment-7648731928)).

## Plan

Re-measure after the public runners pick up [the slot fix](https://github.com/kixel-ai/dotfiles/pull/1161). A runner restart wipes its work directory. If another repository runs collection first, mbx sees the missing checkout and discards its managed target. Recreating the empty checkout directory preserved the target in an isolated mbx 2.1.0 reproduction. The slot restarted at 14:38 UTC during the December 13 gap in rind jobs. That does not establish which jobs ran collection or explain every cold build.

Compare x86_64 `Queue build / Build` jobs on the same runner across a restart, including one where another repository collects first. Check the workspace record in `/var/lib/ci-slot/<slot>/mbx-targets/v1/` and the job completion hook's collection output. Check for missing workspace version stamps as well as actual version changes, since either triggers `mbx clean`.

Count `Compiling` lines and measure writes with `admin/queue-writes.py` against the original baseline (9 of 30 builds lasting at least a minute compiled the graph, 6 wrote 3–6 GB). Track object hits and misses separately. [Job 150847518625](https://github.com/kixel-ai/rind/actions/runs/49041122819/job/150847518625) printed 537 compilation lines despite 791 hits and only 64 misses. Investigate remaining unexplained rebuilds against the slot's GC output and `mbx stats`.

## Waiting

- kixel-ai/dotfiles: [the runner change](https://github.com/kixel-ai/dotfiles/pull/1161) must reach the public slots. Verify the runner creates the empty rind workspace after setup and before taking jobs.
