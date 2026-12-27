"""Reproduce the Lean checks under Lean and Mathlib v4.37.1, with no network access."""
import argparse, os, re, subprocess, shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Lean"
AUD = ROOT / "Audit"
P = argparse.ArgumentParser(description=__doc__)
P.add_argument("--mathlib", type=Path, required=True, help="Path to a prepared Mathlib 4.37.1 checkout")
P.add_argument("--lean", default=shutil.which("lean") or "lean")
P.add_argument("--build", type=Path, default=ROOT / "build")
P.add_argument("--target", choices=["both","integer","real"], default="both")
P.add_argument("--plan", action="store_true", help="Check dependencies without invoking Lean")
args = P.parse_args()
ml = args.mathlib.resolve()
dest = args.build.resolve()
if not (ml/"lean-toolchain").is_file():
    raise SystemExit("Point --mathlib at the root of a Mathlib v4.37.1 checkout")
if (ml/"lean-toolchain").read_text().strip() != (ROOT/"lean-toolchain").read_text().strip():
    raise SystemExit("Mathlib toolchain must match the project's lean-toolchain")
if not (ml/".lake"/"packages").is_dir():
    raise SystemExit("Prepare Mathlib first. See the cache instructions in README.md")
libs = [ml/".lake"/"build"/"lib"/"lean"]
libs += [p/".lake"/"build"/"lib"/"lean" for p in sorted((ml/".lake"/"packages").iterdir()) if p.is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(x) for x in libs+[dest]))
order = []
def visit(mod):
    if mod in order:
        return
    path = SRC/(mod+".lean")
    if not path.is_file():
        if not any((x/Path(*mod.split("."))).with_suffix(".olean").exists() for x in libs):
            raise SystemExit("Missing cache for "+mod)
        return
    for dep in re.findall(r"^import (\S+)", path.read_text(encoding="utf-8"), re.M):
        visit(dep)
    order.append(mod)
targets = [("integer","Conclusion","AuditInteger"),("real","RealConclusion","AuditReal")]
targets = [x for x in targets if args.target in ("both",x[0])]
for _,top,_ in targets:
    visit(top)
print(len(order),"modules:",", ".join(order),flush=True)
if args.plan:
    raise SystemExit(0)
exe = shutil.which(args.lean)
if not exe:
    raise SystemExit("Use --lean to supply the Lean executable")
version = subprocess.check_output([exe,"--version"], text=True)
if "version 4.37.1," not in version:
    raise SystemExit(version+"Expected Lean 4.37.1")
print(version,flush=True)
dest.mkdir(parents=True, exist_ok=True)
for mod in order:
    out = dest/(mod+".olean")
    print("Checking",mod,flush=True)
    subprocess.run([exe,"-o",str(out),mod+".lean"],cwd=SRC,env=env,check=True)
for _,_,audit in targets:
    result = subprocess.run([exe,str(AUD/(audit+".lean"))], cwd=SRC, env=env,
                            stdout=subprocess.PIPE, check=True)
    report = result.stdout.decode("utf-8")
    (dest/(audit+".txt")).write_text(report, encoding="utf-8")
    print(report, flush=True)
    if "sorryAx" in report:
        raise SystemExit("An audited statement depends on sorryAx")
