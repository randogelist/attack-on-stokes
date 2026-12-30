from pathlib import Path
import subprocess, sys, time
p = subprocess.Popen(sys.argv[1:])
while p.poll() is None:
    try:
        lines = Path(f"/proc/{p.pid}/status").read_text().splitlines()
        mem = sum(int(s.split()[1]) for s in lines if s.startswith(("RssAnon:", "VmSwap:")))
        if mem > 3200*1024:
            print("Stopping this check at 3200 MiB anonymous memory + swap",flush=True)
            p.kill()
            break
    except (OSError, ProcessLookupError):
        pass
    time.sleep(0.1)
sys.exit(p.wait())
