# [M] Reduce rind's measured cost in MoQ

## Goal

Find and reduce a rind cost visible in MoQ's packet throughput or connection authorization latency, and measure the gain through the caller.

## Plan

Pin a MoQ revision compatible with both rind builds, using [the rind adapter port](https://github.com/moq-dev/moq/blob/main/quest/m0/rind-adapters.md) while main still consumes the older API. Start with MoQ's `moq-uring` benchmark `echo_quic` on the moq-quic backend and `moq-auth`'s `verify` benchmark, which distinguishes key import and warm verification from the complete connect decision. Record both repositories' revisions, backend, packet or token workload, CPU features and worker count. Attribute time to rind before choosing a kernel or adapter change.

Re-run the same consumer benchmark with only the rind change, and compare the affected primitive with aws-lc-rs on the same hardware. Report CPU per unit of work alongside throughput or latency. A measured absence of a worthwhile rind bottleneck closes the investigation. MoQ's [relay performance epic](https://github.com/moq-dev/moq/blob/main/quest/m4/perf/README.md) owns costs outside rind.

The prior [QUIC path investigation](/quest/m3/quic-path.md) found header protection and dispatch together accounted for 3.6% of CPU in its echo profile. It already owns the Zen 2 measurement. Reopen the fused or batched public API decision only with a measured consumer win and a caller able to use it.
