"""Fetch missing repositories by immutable Git object ID. Existing repos are checked separately."""
import json
from pathlib import Path
import subprocess
import tempfile
for spec in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    root = Path(".lake/packages")
    root.mkdir(parents=True, exist_ok=True)
    repo = root / spec["name"]
    if repo.exists():
        continue
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        staging = Path(tmp) / "checkout"
        subprocess.run(["git", "init", "-q", staging], check=True)
        def git(*args):
            subprocess.run(["git", "-C", staging, *args], check=True)
        git("remote", "add", "origin", spec["url"])
        git("fetch", "--depth=1", "origin", spec["rev"])
        git("checkout", "--detach", spec["rev"])
        staging.rename(repo)
