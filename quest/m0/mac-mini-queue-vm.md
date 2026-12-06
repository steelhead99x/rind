# [S] Mac mini queue VM isolates IPv6 LAN egress and starts without a GUI login

## Goal

`admin/mac-mini-runners`' Linux VM (which runs the required `Build aarch64 Linux` merge-queue job) prevents group code from reaching the Mac mini or its LAN over IPv6, and starts automatically after a Mac mini reboot with no GUI login so reboots never stall the merge queue.

## Plan

Found by the re-review of [kixel-ai/rind#1022](https://github.com/kixel-ai/rind/pull/1022) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). (The macOS VM from that review is already gone per [kixel-ai/rind#1150](https://github.com/kixel-ai/rind/pull/1150).)

Decided 2026-12-01 (maintainer, `/quest-import`): ✅ if tart's NAT gives the guest IPv6, reject all IPv6 egress except link-local DNS and ICMPv6 (rejected: rejecting only the LAN's delegated prefix and host addresses).

- IPv6: check inside the guest whether tart's NAT gives the VM IPv6 (`ip -6 addr`, `curl -6`). If it does, tighten `admin/mac-mini-runners`' guest nftables `output` chain (currently only `ip6 daddr != 2000::/3 reject`, which allows global LAN/host IPv6) to reject all IPv6 egress except link-local DNS and ICMPv6, and verify the runner still works end-to-end.
- Boot without GUI login: `admin/mac-mini-runners` currently installs a LaunchAgent in `gui/$(id -u)`, which exists only after a GUI login and fails `launchctl bootstrap gui/...` over SSH. Check whether the Mac mini auto-logs in (FileVault prevents it); if not, switch to a LaunchDaemon with `UserName` (or `user/$(id -u)` if supported for tart VMs) and verify the VM comes up after a reboot with no GUI login.

## Hosts

- macos - requires verifying the tart Linux VM and launchd service on the Mac mini

## Closes

- [#1371](https://github.com/kixel-ai/rind/issues/1371)
