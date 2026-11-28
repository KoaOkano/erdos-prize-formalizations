"""Give one CI stage a time budget while preserving completed Lake modules."""
import os
from pathlib import Path
import signal
import subprocess
import sys


def compile_stage(minutes):
    command = ["lake", "build", "+Prize.Erdos20.Proof:olean"]
    with subprocess.Popen(command, start_new_session=True) as process:
        try:
            status = process.wait(timeout=minutes * 60)
        except subprocess.TimeoutExpired:
            # Keep the workflow shell alive to write outputs and save the cache.
            try:
                os.killpg(process.pid, signal.SIGTERM)
                process.wait(timeout=25)
            except (ProcessLookupError, subprocess.TimeoutExpired):
                pass
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            return False
        if status:
            raise subprocess.CalledProcessError(status, command)
        return True


if __name__ == "__main__":
    complete = compile_stage(int(sys.argv[1]))
    with Path(os.environ["GITHUB_OUTPUT"]).open("a", encoding="utf8") as output:
        print("complete=" + str(complete).lower(), file=output)
