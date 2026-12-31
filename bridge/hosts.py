"""Run one expression in its real language on a list of integer tuples."""

import json
import math
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path


def run(source, dialect, names, points):
    return {"python": _python, "js": _js, "c": _c, "sqlite": _sqlite}[dialect](source, tuple(names), points)


def _python(source, names, points):
    f = eval(f"lambda {','.join(names)}: {source}", {"math": math})
    return [int(f(*p)) for p in points]


def _pipe(command, points):
    text = "\n".join(" ".join(map(str, p)) for p in points) + "\n"
    out = subprocess.run(command, input=text, capture_output=True, text=True, check=True).stdout.split()
    if len(out) != len(points):
        raise RuntimeError("Wrong number of answers")
    # A fractional answer must not be silently truncated.
    return [int(v) if v.lstrip("-").isdigit() else int_exact(v) for v in out]


def int_exact(v):
    f = float(v)
    if f != int(f):
        raise ValueError("Non-integer output " + v)
    return int(f)


def _js(source, names, points):
    code = (f"const f=({','.join(names)})=>({source});"
            "const s=require('fs').readFileSync(0,'utf8').trim().split('\\n');"
            "console.log(s.map(l=>String(f(...l.split(' ').map(Number))+0)).join('\\n'))")
    return _pipe(["node", "-e", code], points)


@lru_cache(None)
def _binary(source, names):
    folder = tempfile.mkdtemp(prefix="obs_bridge_")
    path = Path(folder, "f.c")
    args = ",".join(f"long long {n}" for n in names)
    scan = " ".join(["%lld"] * len(names))
    refs = ",".join("&" + n for n in names)
    path.write_text(f"""#include <stdio.h>
#include <math.h>
static long long f({args}) {{ return {source}; }}
int main(void) {{ long long {','.join(names)};
while (scanf("{scan}",{refs})=={len(names)}) printf("%lld\\n", f({','.join(names)})); }}
""")
    subprocess.run(["cc", "-O2", "-o", str(path.with_suffix("")), str(path), "-lm"], check=True)
    return str(path.with_suffix(""))


def _c(source, names, points):
    return _pipe([_binary(source, names)], points)


def _sqlite(source, names, points):
    import sqlite3
    db = sqlite3.connect(":memory:")
    db.execute(f"create table t(id integer primary key,{','.join(n + ' integer' for n in names)})")
    db.executemany(f"insert into t({','.join(names)}) values({','.join('?' * len(names))})", points)
    return [int_exact(v) if isinstance(v, float) else v
            for (v,) in db.execute(f"select {source} from t order by id")]
