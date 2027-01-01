#!/usr/bin/env python3
"""Check the joint bound, the three weaker interfaces and the kernel replay."""
# SPDX-License-Identifier: MIT
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = "Challenge Slots Accounting Plan Bounds Induction Control Clock Bridge Main".split()
FROZEN = {"Challenge": "38d465af625daf0267443fa943011574ca4722014f0cdb9a014f403f1f2404f4"}
EXPECTED = set(("accepted acceptedUniform scheduled Source.lifted slots enter fork winner "
                "segments blocks control scales upgrade rounds race_rounds realize").split())


def negative_controls():
    source = (HERE / "Endpoint" / "Challenge.lean").read_text(encoding="utf-8")
    claim = source.split("def Claim : Prop :=", 1)[1].split("end Endpoint", 1)[0].strip()
    out = {}
    for name, old, new in (
        ("Quadratic", "(C * (S.d r+1) * F)", "(C * (S.d r+1) * F * (S.d r+1))"),
        ("SlowGap", "(C * S.g r)", "(C * S.g r * (S.d r+1))"),
        ("Nonempty", "let F := S.total r", "S.answers r ≠ [] → let F := S.total r"),
    ):
        require(claim.count(old) == 1, "probe failed to locate its change")
        weak = claim.replace(old, new)
        extra = " _" if name == "Nonempty" else ""
        finish = "  exact h" if extra else """  apply relax h
  all_goals first | exact Nat.le_refl _ | exact Nat.le_mul_of_pos_right _ (by omega)"""
        out[name] = """import Endpoint.Main
open Endpoint
theorem relax {X A : Type} {M : World X A} {x : X} {F S G U V : Nat} {p : Plan X}
    (h : Meets M x F S G p) (hs : S ≤ U) (hg : G ≤ V) : Meets M x F U V p := by
  have pref := fun u v e => Nat.le_trans (h.2.2.2.1 u v e)
    (Nat.add_le_add hs (Nat.mul_le_mul_right _ hg))
  exact ⟨h.1,h.2.1,h.2.2.1,pref,slots _ _ _ _ pref,pref _ [] (by simp)⟩
def Weak : Prop :=
  """ + weak + """
theorem weaker : Weak := by
  obtain ⟨c,pos,p,a⟩ := accepted
  refine ⟨c,pos,p,?_⟩
  intro I S r""" + extra + """
  obtain ⟨eq,v,cost,h⟩ := a I S r
  refine ⟨eq,v,cost,?_⟩
""" + finish + """
theorem rejected : Claim := weaker
"""
    return out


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
        data = (HERE / "Endpoint" / (module + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        require(hashlib.sha256(data).hexdigest() == expected, "changed specification " + module)
    require(set(p.stem for p in (HERE / "Endpoint").glob("*.lean")) == set(MODULES),
            "unexpected module set")
    print("Frozen specifications match.")
    with tempfile.TemporaryDirectory(prefix="endpoint-") as tmp:
        root = Path(tmp).resolve()
        obj = root / "Endpoint"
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
                         "Endpoint/" + module + ".lean"])
            require("warning:" not in out and "sorryAx" not in out, "compiler diagnostic")
            if module == "Main":
                seen = re.findall(r"'Endpoint\.([\w.]+)' depends on axioms: \[([^\]]*)\]", out)
                require({s[0] for s in seen} == EXPECTED, "missing axiom reports")
                for name, names in seen:
                    require(set(names.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                            "unexpected axiom for " + name)
        for key, code in negative_controls().items():
            probe = root / (key + ".lean")
            probe.write_text(code, encoding="utf-8")
            out = check(["lean", "-j1", str(probe)], negative=True)
            failures = [line for line in out.splitlines() if "error" in line]
            if (len(failures) != 1 or f":{len(code.splitlines())}:" not in failures[0]
                    or "type mismatch" not in out.lower()):
                raise RuntimeError(out)
            print(key, "rejected at the intended assertion.", failures[0], flush=True)
        if not args.skip_replay:
            print("Replaying the Endpoint namespace with leanchecker.", flush=True)
            out = check(["leanchecker", "-v", "Endpoint"])
            seen = set(re.findall(r"replaying Endpoint\.(\w+)", out))
            require(seen == set(MODULES), "incomplete replay")
            print("Replayed all", len(seen), "project modules.")
    require(not root.exists(), "temporary build directory remains")
    print("Verification passed" + (" (replay skipped)." if args.skip_replay else "."))


if __name__ == "__main__":
    main()
