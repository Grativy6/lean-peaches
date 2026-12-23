"""Rebuild the complete Lean proof using the Lean executable on PATH."""
import os, pathlib, subprocess
os.chdir(pathlib.Path(__file__).resolve().parent)
os.environ['LEAN_PATH'] = '.'
for mod in ('Residue','Three','Demo','Base','Unique','Reduction','Gate','PathProof','Hints','Finish'):
    print('Checking',mod,flush=True)
    subprocess.run(['lean','-t0','-o',mod+'.olean',mod+'.lean'],check=True)
