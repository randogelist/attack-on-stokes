import Lake
open Lake DSL

package PrimeCPreflightV2 where
  fixedToolchain := true

/-- An isolated C/GMP preflight, not a theorem proof or a full primality computation.
    The ordinary build guard controls admission; only the named target runs C. -/
target cPreflightE01 pkg : FilePath := do
  let src ← inputDir (pkg.dir / "native") true (fun p =>
    p.fileName == some "sieve.c" || p.fileName == some "prime_test.c" ||
    p.fileName == some "run.sh")
  let receipt := pkg.buildDir / "c-preflight-e01-20261207.txt"
  buildFileAfterDep receipt src (fun _ => do
    IO.FS.createDirAll pkg.buildDir
    let result ← IO.Process.output {
      cmd := "/usr/bin/timeout"
      args := #["--kill-after=2s", "90s", "/bin/bash", (pkg.dir / "native" / "run.sh").toString]
      cwd := some pkg.dir
    }
    logInfo result.stdout
    if !result.stderr.isEmpty then
      logInfo result.stderr
    if result.exitCode != 0 then
      error s!"C_PREFLIGHT_FAILED exit={result.exitCode}"
    IO.FS.writeFile receipt result.stdout
    return ()
  ) (text := true)
