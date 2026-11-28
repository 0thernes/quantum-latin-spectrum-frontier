# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Package frozen PDF and clean-room verified arXiv source tarball into dist/."""
from __future__ import annotations

import pathlib
import shutil
import subprocess
import tarfile
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER = ROOT / "paper"
DIST = ROOT / "dist"
DIST.mkdir(parents=True, exist_ok=True)


def find_tectonic() -> str:
    exe = shutil.which("tectonic")
    if exe:
        return exe
    local_bin = pathlib.Path.home() / ".local" / "bin" / ("tectonic.exe" if pathlib.os.name == "nt" else "tectonic")
    if local_bin.exists():
        return str(local_bin)
    raise FileNotFoundError("tectonic executable not found on PATH or ~/.local/bin")


def main() -> None:
    tectonic = find_tectonic()
    build_dir = PAPER / "build"
    build_dir.mkdir(parents=True, exist_ok=True)
    # Always compile paper/main.tex freshly so dist/ PDF and main.bbl can never go stale
    subprocess.run(
        [tectonic, "-X", "compile", str(PAPER / "main.tex"), "--outdir", str(build_dir), "--keep-intermediates", "--keep-logs"],
        cwd=str(ROOT),
        check=True,
    )
    pdf_src = build_dir / "main.pdf"
    bbl_src = build_dir / "main.bbl"
    assert pdf_src.exists(), f"Missing {pdf_src}; tectonic compile failed"
    assert bbl_src.exists(), f"Missing {bbl_src}; tectonic --keep-intermediates failed"

    pdf_dst = DIST / "Donahue_2026_Quantum_Latin_Spectrum_Frontier.pdf"
    shutil.copy2(pdf_src, pdf_dst)
    print(f"Copied frozen PDF -> {pdf_dst.relative_to(ROOT)} ({pdf_dst.stat().st_size:,} bytes)")

    tar_path = DIST / "arxiv_submission.tar.gz"
    with tempfile.TemporaryDirectory() as tmp:
        stage = pathlib.Path(tmp) / "arxiv_src"
        (stage / "figures").mkdir(parents=True)
        shutil.copy2(PAPER / "main.tex", stage / "main.tex")
        shutil.copy2(PAPER / "references.bib", stage / "references.bib")
        shutil.copy2(bbl_src, stage / "main.bbl")
        for fig_tex in sorted((PAPER / "figures").glob("*.tex")):
            shutil.copy2(fig_tex, stage / "figures" / fig_tex.name)

        clean_out = pathlib.Path(tmp) / "clean_build"
        clean_out.mkdir()
        proc = subprocess.run(
            [tectonic, "-X", "compile", "main.tex", "--outdir", str(clean_out)],
            cwd=str(stage),
            capture_output=True,
            text=True,
            check=True,
        )
        assert (clean_out / "main.pdf").exists(), "Clean-room arXiv compile failed"
        print("Clean-room arXiv source compilation PASSED!")
        if proc.stderr.strip():
            for line in proc.stderr.splitlines():
                if "Overfull" in line or "Underfull" in line or "Warning" in line or "Error" in line:
                    print("  [CLEAN-ROOM LOG]", line)

        with tarfile.open(tar_path, "w:gz", compresslevel=9) as tf:
            for p in sorted(stage.rglob("*")):
                if p.is_file():
                    ti = tf.gettarinfo(str(p), arcname=str(p.relative_to(stage)).replace("\\", "/"))
                    ti.uid = 0
                    ti.gid = 0
                    ti.uname = ""
                    ti.gname = ""
                    ti.mtime = 0
                    with p.open("rb") as f:
                        tf.addfile(ti, f)
    print(f"Packaged deterministic arXiv tarball -> {tar_path.relative_to(ROOT)} ({tar_path.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
