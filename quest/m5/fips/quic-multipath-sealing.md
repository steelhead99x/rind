# [M] The FIPS module seals QUIC packets on every multipath path

## Goal

With rind-rustls's `fips` feature, a QUIC multipath (draft-ietf-quic-multipath) connection using either AES-GCM suite seals packets on every path ID through a `rind-fips` module service, not only on path 0. The module builds each path's nonce itself, the IV XOR the big-endian path ID and packet number as `Nonce::for_path` in `rind-rustls/src/quic.rs` does, and never uses a nonce twice under a key. Opening, which already takes any path, and the TLS 1.3 record path stay as they are.

## Plan

Accepted 2026-12-03 (maintainer, on [steelhead99x/rind#379](https://github.com/steelhead99x/rind/pull/379), the 8ece10bb upstream sync): ✅ `ModulePacketKey` seals on path 0 only for now, documented in `rind-rustls/README.md`'s FIPS section, with this quest for per-path sealing inside the module (rejected: sealing nonzero paths outside the module and reporting QUIC as non-FIPS, which weakens what `fips` claims).

Until the adapter `fips` wiring was removed, `ModulePacketKey::encrypt_in_place_for_path` sealed path 0 through `TlsRecordSealingKey`, the module's TLS 1.3 IV construction (`rind-fips/README.md`, "AES-GCM IVs"), and returned `EncryptError` on any other path: that construction counts one 64-bit sequence under the IV and cannot form another path's nonce. noq calls the path methods for every packet, so restoring that wiring as it was makes a `fips` multipath connection fail its first send on a nonzero path.

- Add a module service, beside the TLS record key, that takes the AES key and the packet protection IV once and seals for a `(path_id, packet_number)` pair, building the nonce inside the module. It refuses a pair already sealed under the key and zeroes the buffer on any refusal, as the module's other seals do.
- Uniqueness across paths follows from the nonce's layout: the path ID fills the IV's top 32 bits and the packet number its low 64, so distinct pairs give distinct nonces. Within a path it needs per-path state, so bound it: a fixed number of open paths per key, refusing a new path ID past it, with the state wiped on drop like the key.
- [The out-of-order sealing quest](/quest/m5/fips/quic-out-of-order-sealing.md) proposes a module QUIC sealing service with a bounded replay window. If it lands first, extend its service with the path ID and keep one window per path; if this lands first, build the per-path state so that quest can widen it from increasing order to a window. Either way, one QUIC sealing service, not two.
- Whether per-path state counts as module-managed uniqueness enforcement under IG C.H is the same lab question the out-of-order quest records. Strictly increasing packet numbers per path, as today's path 0, is the reading closest to scenario 5's counter; start there.
- rind-rustls: `ModulePacketKey` seals every path through the new service, the README's FIPS section drops the path-0 limit, and the nonzero-path seal tests in `rind-rustls/src/quic.rs` and `tests/quic.rs` check byte equality with the non-`fips` `PacketKey` and with rustls's aws-lc-rs provider under `fips`. `admin/ctgrind fips` covers the new seal.
- The adapter `fips` wiring must exist on the target branch. [kixel-ai/rind#1477](https://github.com/kixel-ai/rind/pull/1477) removed it, and this fork follows that ([owner, 2026-12-11](https://github.com/steelhead99x/rind/pull/475#issuecomment-7637065078)): restore `ModulePacketKey` and `tests/fips.rs` from git history before this work, and publish `rind-fips` before re-enabling the optional dependency.

## Related

- [rind builds a FIPS 140-3 module ready for validation](/quest/m5/fips/README.md) - the module's scope and its IV rules
- [The FIPS module seals QUIC packets in any order](/quest/m5/fips/quic-out-of-order-sealing.md) - the other QUIC sealing service; share one
