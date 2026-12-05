#!/usr/bin/env python3
"""Replay modules through the Lean kernel, one `lake env leanchecker <module>` process per module, and record wall-clock
time and peak resident memory of that process tree (ru_maxrss of the process tree; Linux: kB).
Usage (from the project root, after `lake build`):  python3 tools/leanchecker_per_module.py [module ...]
Without arguments every module that declares theorems is checked (not the aggregator CoveringC73.Cases, see README).
Exit status 1 if any module fails.  CI runs the same command one module per matrix entry."""
import subprocess, sys, time, resource
MODS = sys.argv[1:] or (["CoveringC73.Defs","CoveringC73.Upper","CoveringC73.Lower","CoveringC73.Main"]
  + ["CoveringC73.General."+m for m in "Counting Local Accounting Checker PerPoint Checker4 Witness Final".split()]
  + ["CoveringC73.Cases.C"+c for c in "36_10 46_13 48_13 52_14 56_15 62_17 65_14 66_18 67_18 69_19 70_15 73_13 73_17 80_22".split()]
  + ["CoveringC73.Sanity"])
fail = 0
for m in MODS:
    t = time.time()
    # a fresh helper process per module, so that ru_maxrss is the peak of this module's process tree only
    helper = ("import resource,subprocess,sys;"
              "r=subprocess.run(['lake','env','leanchecker',sys.argv[1]],capture_output=True,text=True);"
              "sys.stdout.write(r.stdout);sys.stderr.write(r.stderr);"
              "sys.stderr.write('\\nMAXRSS_KB=%d\\n'%resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss);sys.exit(r.returncode)")
    p = subprocess.run([sys.executable,"-c",helper,m], capture_output=True, text=True)
    wall = time.time() - t
    rss = [l for l in p.stderr.splitlines() if l.startswith("MAXRSS_KB=")]
    rss = rss[-1].split("=")[1] if rss else "?"
    print(f"{m} wall={wall:.1f}s exit={p.returncode} maxrss_kb={rss}", flush=True)
    if p.returncode != 0:
        fail = 1; print("FAIL:", m, p.stdout[-400:], p.stderr[-400:], flush=True)
sys.exit(fail)
