import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

project, lean = map(Path, sys.argv[1:])
sources = Path(__file__).resolve().parent
modules = ("LowDimTransfer", "WeakMomentum", "LocalizedDatum", "VorticityComparison", "NonlinearComparison", "FourierMomentBounds", "PlanarEnstrophy", "EuclideanContract3D", "PeriodicContract3D", "PlanarPeriodicRestart", "PlanarExpandingSquares", "PlanarInitialDerivatives", "PlanarFourierSums", "PlanarFourierControl", "PlanarPalinstrophy", "PlanarLocalCompactness", "PlanarTestSeparation", "PlanarTimeIntegration", "PlanarLaplacianLimit", "PlanarWeakLimit", "H0108DimensionalBridge")
library = project / ".lake/build/lib/lean"
# The H0108 library contains InitialEnergy. Build its Fourier differentiation
# extension from the same native source revision for the expanding-square estimates.
native = (project / "../../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/DimensionInitial.lean").resolve()
imports = [library, *sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean"))]
subprocess.run([lean, "--version"], check=True)
for path in [*(sources / f"{name}.lean" for name in modules),
             native, library / "ModifiedNSE/AllDimensions.olean",
             library / "PriorityBase/H0108.olean"]:
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path, flush=True)
with tempfile.TemporaryDirectory(prefix="d1-contract-check-") as directory:
    build = Path(directory)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *imports])))
    namespace = build / "ModifiedNSE"
    namespace.mkdir()
    for artifact in (library / "ModifiedNSE").glob("*.olean"):
        if artifact.stem != "DimensionInitial":
            (namespace / artifact.name).symlink_to(artifact.resolve())
    native_copy = namespace / native.name
    shutil.copyfile(native, native_copy)
    subprocess.run(
        [lean, "-j1", "--root=" + directory, "-o", native_copy.with_suffix(".olean"), native_copy],
        cwd=build, env=env, check=True,
    )
    for name in modules:
        source = build / f"{name}.lean"
        shutil.copyfile(sources / source.name, source)
        subprocess.run(
            [lean, "-j1", "--root=" + directory, "-o", build / f"{name}.olean", source],
            cwd=build, env=env, check=True,
        )
print("Combined D1 contract module check passed")
