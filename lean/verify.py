#!/usr/bin/env python3
"""Rebuild from source, check the interface and replay all local modules."""
# SPDX-License-Identifier: MIT
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = "Challenge BitModel TradeModel Streams Correct Scores Accounting Scale Last Grid Hierarchy Slots Bridge Endpoints Main".split()
FROZEN = {
    "TradeModel": "4c6aebbebf80c8d2257adc35beca9ca5420b69b13c258d8dc2fcc0d9b5537673",
    "Challenge": "5f95e605476b379ea01a5cbff7a775949f6d8e6be37de6321dc52c42a35b4660",
    "BitModel": "20684ba2aefec158f11ad07415b899105f635815b1b16af0b2210737bc190390",
}
PROBES = {
    "MissingTime": """import Listing.Main
open Listing
def Coverage : Prop :=
  ∀ p : Nat, 0 < p →
    ∀ (L F g : Nat), 0 < L →
    ∀ X : Type, ∃ policy : X → Plan X,
    ∀ (A : Type) (M : World X A), Valid M F g →
    ∀ x : X, M.depth x < L^p →
      (printed (run M F (policy x))).Perm (M.answers x)
theorem coverageOnly : Coverage := by
  intro p hp L F g hl X
  obtain ⟨_,_,r⟩ := accepted p hp
  obtain ⟨a,w⟩ := r L F g hl X
  exact ⟨a, fun A M v x d => (w A M v x d).2.1⟩
theorem rejected : Claim := coverageOnly
""",
    "PositiveDepth": """import Listing.Main
open Listing
def PositiveOnly : Prop :=
  ∀ p : Nat, 0 < p → ∃ C : Nat, 0 < C ∧
    ∀ (L F g : Nat), 0 < L →
    ∀ X : Type, ∃ policy : X → Plan X,
    ∀ (A : Type) (M : World X A), Valid M F g →
    ∀ x : X, 0 < M.depth x → M.depth x < L^p →
      Meets M x F (C * L * L^p * F) (C * g) (policy x)
theorem positiveOnly : PositiveOnly := by
  intro p hp
  obtain ⟨c,hc,r⟩ := accepted p hp
  refine ⟨c,hc,?_⟩
  intro L F g hl X
  obtain ⟨a,w⟩ := r L F g hl X
  exact ⟨a, fun A M v x _ d => w A M v x d⟩
theorem rejected : Claim := positiveOnly
""",
}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-replay", action="store_true")
    args = parser.parse_args()
    os.chdir(HERE)
    version = subprocess.check_output(["lean", "--version"], text=True)
    print(version.strip())
    require("version 4.33.1," in version, "expected Lean 4.33.1")
    for module, expected in FROZEN.items():
        data = (HERE / "Listing" / (module + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        require(hashlib.sha256(data).hexdigest() == expected, "changed specification " + module)
    print("Frozen specifications match.")
    with tempfile.TemporaryDirectory(prefix="listing-") as tmp:
        root = Path(tmp).resolve()
        obj = root / "Listing"
        obj.mkdir()
        env = dict(os.environ, LEAN_PATH=str(root), LEAN_NUM_THREADS="1")

        def check(cmd, negative=False):
            run = subprocess.run(cmd, text=True, errors="replace", encoding="utf-8",
                                 env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            out = run.stdout.replace(str(root), "<build>")
            if not negative or run.returncode != 1:
                print(out, end="", flush=True)
                require(run.returncode == 0 and not negative, "unexpected status")
            return out

        for module in MODULES:
            print("Building", module, flush=True)
            out = check(["lean", "-j1", "-o", str(obj / (module + ".olean")),
                         "Listing/" + module + ".lean"])
            require("warning:" not in out and "sorryAx" not in out, "compiler diagnostic")
            if module == "Main":
                seen = re.findall(r"'Listing\.([\w.]+)' depends on axioms: \[([^\]]*)\]", out)
                require({s[0] for s in seen} == {
                    "accepted", "acceptedBits", "acceptedTrade", "acceptedLinear",
                    "mix_bound", "last_pass", "grid_bounds", "hierarchy", "slots",
                    "Source.lifted", "rootBound"},
                        "missing axiom reports")
                for name, names in seen:
                    require(set(names.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                            "unexpected axiom for " + name)
        for key, code in PROBES.items():
            probe = root / (key + ".lean")
            probe.write_text(code, encoding="utf-8")
            out = check(["lean", "-j1", str(probe)], negative=True)
            failures = [line for line in out.splitlines() if "error" in line]
            if (len(failures) != 1 or f":{len(code.splitlines())}:" not in failures[0]
                    or "type mismatch" not in out.lower()):
                raise RuntimeError(out)
            print(key, "rejected at the intended assertion.", flush=True)
        if not args.skip_replay:
            print("Replaying the Listing namespace with leanchecker.", flush=True)
            out = check(["leanchecker", "-v", "Listing"])
            seen = set(re.findall(r"replaying Listing\.(\w+)", out))
            require(seen == set(MODULES), "incomplete replay")
            print("Replayed all", len(seen), "project modules.")
    print("Verification passed" + (" (replay skipped)." if args.skip_replay else "."))


if __name__ == "__main__":
    main()
