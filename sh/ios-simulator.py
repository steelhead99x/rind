#!/usr/bin/env python3
"""Run a Cargo test binary in the booted iOS simulator."""

import os
import subprocess
import sys

# The slowest measured binary took 144 seconds. Keep the native nextest
# default of 15 minutes as the hang bound, applied to the whole binary.
BINARY_TIMEOUT = 15 * 60

# simctl strips the prefix before passing these variables to the child.
env = os.environ.copy()
for name, value in os.environ.items():
    if name.startswith(("RIND_", "RUST_")) or name == "SLOW_TESTS":
        env[f"SIMCTL_CHILD_{name}"] = value

try:
    result = subprocess.run(
        ["xcrun", "simctl", "spawn", "booted", *sys.argv[1:]],
        env=env,
        timeout=BINARY_TIMEOUT,
    )
except subprocess.TimeoutExpired:
    sys.exit(f"{sys.argv[1]} exceeded the iOS simulator timeout ({BINARY_TIMEOUT} s)")

sys.exit(result.returncode)
