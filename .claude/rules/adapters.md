---
paths:
  - "rind-*/**"
---

An adapter for a third-party crate lives in its own `rind-<consumer>` crate, so its major bumps never force one in `rind`. It offers exactly the API of the provider its upstream ships, adding nothing; its README lists what rind cannot back. A divergence is a bug, fixed in a patch release.
