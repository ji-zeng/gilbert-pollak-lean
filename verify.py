"""Build the proof and Cartesian statement, then replay their dependencies in Lean."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = """TwoDirections CommonShift LineSeparation Connectivity Certificate Plane Fermat Branches Full Arms Attainment Reduction Frame Turn Reciprocal Incidence TreeLift Work PhysicalLines ThreePoint Triangles Assembly Atlas Axes Direction Banks Normal MaxLine Contact Crease Pieces Envelope FiniteChords Ends Crossing AffineFace Subdivision GP Embedding Bridge Regions Wall BoundaryArc Outline WallFamily LinkChart ArcBank RegionPaths RegionChain Jump LinkStep WallBanks WallTube TraceSum Cocycle LiftJump DartMatch Forest CutAlgebra Chopping Dissect SideData Radial Perimeter Tiles Surface Obstacle BankTrail Routes ObstacleAdvance ObstaclePeak ObstacleChoice ObstacleStep ObstacleFlat Fill ObstacleLaw FrameEdge Recipe ExtendTrail ForkSector Contour Construction Main LocalModel Polar TopModel SheetMetric Shell Fan Realize Sheets Exposed SheetsTopology SheetsPatch SheetsPolar SheetsShell Development Identification GilbertPollak Stars GluedSides MeshBase TraceDef Follows TreePaths TraceEdges TraceJunction TraceMeet MeshDarts MeshOrder MeshFaces TracePlan MeshPairs MeshRegular TraceTurns TraceContact ThreeAngles ConeDef MeshCone ConeTiling MeshStack MeshBoundary SingleSector MeshLink MeshOrderLink JunctionFan BankSupport MeshLocal MeshBoundaryCharts GapJoin Inequality Networks""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTRA = ["audit.Target", "audit.Transfer"]
THEOREMS = [
    "GilbertPollak.Plane.gilbert_pollak",
    "GilbertPollak.Plane.conjecture",
    "GilbertPollak.Plane.network_comparison",
    "GilbertPollak.Plane.gilbert_pollak_explicit",
    "GilbertPollakAudit.verified",
]


def build(lean, work, env, modules):
    count = 0
    for name in modules:
        rel = name.replace(".", "/") + ".lean"
        source = ROOT / rel
        data = source.read_bytes()
        print(f"{rel}  SHA256 {hashlib.sha256(data).hexdigest()}", flush=True)
        expected = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", source.read_text(encoding="utf-8"), re.M)
        if not expected:
            raise SystemExit(f"Missing axiom audit in {rel}")
        output = work / (name.replace(".", "/") + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(
            [lean, "-j", "2", "-o", str(output), rel],
            cwd=ROOT, env=env, encoding="utf-8", errors="replace", stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
        print(result.stdout.strip(), flush=True)
        result.check_returncode()
        if "sorryAx" in result.stdout or "declaration uses" in result.stdout:
            raise RuntimeError(f"Placeholder detected in {name}")
        if source.read_bytes() != data:
            raise RuntimeError(f"Changed while compiling {rel}")
        count += len(expected)
        for decl in expected:
            match = re.search("'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
            if not match:
                if f"'{decl}' does not depend on any axioms" in result.stdout:
                    continue
                raise SystemExit(f"Audit missing for {decl}")
            axioms = {s.strip() for s in match[1].split(",") if s.strip()}
            if axioms - ALLOWED:
                raise SystemExit(f"Unexpected axioms for {decl}: {axioms - ALLOWED}")
    print(f"All {len(modules)} modules and {count} listed axiom checks passed.", flush=True)


def replay(lean, env):
    driver = "audit/Replay.lean"
    data = (ROOT / driver).read_bytes()
    print(f"{driver}  SHA256 {hashlib.sha256(data).hexdigest()}", flush=True)
    subprocess.run([lean, "-j", "1", "--run", driver, "audit.Transfer", *THEOREMS],
                   env=env, cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Folder containing compiled Mathlib and its sibling package folders")
    parser.add_argument("--lean", default="lean", help="Lean v4.34.1 executable")
    args = parser.parse_args()
    packages = args.packages.resolve(strict=True)
    libraries = [d / ".lake/build/lib/lean" for d in sorted(packages.iterdir()) if d.is_dir()]
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Expected the pinned compiled Mathlib in the supplied packages folder.")
    version = subprocess.check_output([args.lean, "--version"], cwd=ROOT, text=True)
    print(version.strip(), flush=True)
    if not re.search(r"\b4\.34\.1\b", version):
        raise SystemExit("Use the pinned Lean v4.34.1.")
    with tempfile.TemporaryDirectory(prefix="gp-lean-") as work:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([work] + [str(p) for p in libraries if p.is_dir()])
        build(args.lean, Path(work), env, MODULES)
        build(args.lean, Path(work), env, EXTRA)
        replay(args.lean, env)


if __name__ == "__main__":
    main()
