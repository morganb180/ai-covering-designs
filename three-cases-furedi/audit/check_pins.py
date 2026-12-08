"""Run from the project directory, after Lake has resolved its manifest."""
import json
import subprocess
from pathlib import Path
for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    repo = Path(".lake/packages") / package["name"]
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", "-C", repo, *args], text=True).strip()
    if git("rev-parse", "HEAD") != package["rev"] or git("status", "--porcelain", "--untracked-files=no"):
        raise SystemExit(f"Dependency revision or tracked files differ: {repo}")
    print(package["name"], package["rev"])
