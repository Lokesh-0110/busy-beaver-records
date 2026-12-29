"""Direct Lean rebuild. Use 'lake env python3 verify.py' after caching Mathlib."""
import concurrent.futures as futures
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

os.chdir(Path(__file__).resolve().parent)
build = Path(".verify")
if build.exists():
    shutil.rmtree(build)
build.mkdir()
os.environ["LEAN_PATH"] = str(build.resolve()) + os.pathsep + os.environ.get("LEAN_PATH", "")
os.environ.setdefault("LEAN_NUM_THREADS", "2")
deps = {}

def src(mod):
    return Path(mod.replace(".", "/") + ".lean")

def add(mod):
    if mod in deps:
        return
    imports = re.findall(r"^(?:public )?(?:meta )?import (\S+)", src(mod).read_text(), re.M)
    deps[mod] = {d for d in imports if src(d).is_file()}
    for d in deps[mod]:
        add(d)

def check(mod):
    dest = (build / src(mod)).with_suffix(".olean")
    dest.parent.mkdir(exist_ok=True, parents=True)
    print("Checking", mod, flush=True)
    subprocess.run(["lean", "-o", str(dest), str(src(mod))], check=True)

audits = ["Audit"]
if "--elementary" in sys.argv:
    audits.append("AuditElementary")
for name in audits:
    add(name)
    del deps[name]

done = set()
with futures.ThreadPoolExecutor(max_workers=int(os.getenv("JOBS", "4"))) as pool:
    running = {}
    while len(done) < len(deps):
        for m in sorted(deps.keys() - done - running.keys()):
            if deps[m] <= done:
                running[m] = pool.submit(check, m)
        if not running:
            sys.exit("Circular dependency")
        futures.wait(running.values(), return_when=futures.FIRST_COMPLETED)
        for m, job in list(running.items()):
            if job.done():
                job.result()
                done.add(m)
                del running[m]
print("Rebuilt", len(done), "local modules", flush=True)
for name in audits:
    a = subprocess.run(["lean", str(src(name))], stdout=subprocess.PIPE, text=True)
    print(a.stdout, flush=True)
    a.check_returncode()
    reports = re.findall(r"depends on axioms:\s*\[([^\]]+)\]", a.stdout)
    if len(reports) != src(name).read_text().count("#print axioms"):
        sys.exit("Unexpected number of axiom reports")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for report in reports:
        if {x.strip() for x in report.split(",")} - allowed:
            sys.exit("Unexpected axiom in " + report)
