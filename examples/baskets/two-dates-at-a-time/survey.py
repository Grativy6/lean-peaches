"""Run the all-sender inventory at three indices and three dates."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess
src=Path(__file__).resolve().parent/'rust/survey.rs'
print('Rust survey source',sha256(src.read_bytes()).hexdigest(),flush=True)
with TemporaryDirectory() as d:
    program=Path(d)/'survey'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-O',src,'-o',program],check=True)
    subprocess.run([program],check=True,timeout=90)
