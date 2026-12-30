"""Attach the English manuscript source and the selected proof files to the compiled PDF."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import pymupdf

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
NAME = "stable-families-source.zip"
DOC = HERE / "stable-families.pdf"


def sources():
    paths = [HERE / n for n in ("README.md", "package.py", "stable-families.tex")]
    lean = ROOT / "lean/stable-families"
    paths.extend(lean / n for n in ("README.md", "modules.json", "replay.py"))
    paths.extend(lean.glob("*.lean"))
    paths.extend((lean / "logs").glob("*.log"))
    oracle = ROOT / "oracles/stable-families"
    paths.extend(oracle / n for n in ("README.md", "examples.py", "cutoffs.py", "slope187.py",
                                     "sections.py", "examples.log", "cutoffs.log", "sections.log"))
    return {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(paths)}


def package():
    payload = sources()
    payload["SHA256SUMS"] = "".join(sha256(data).hexdigest() + "  " + key + "\n"
                                   for key, data in sorted(payload.items())).encode()
    buf = BytesIO()
    with ZipFile(buf, "w") as out:
        for name, data in sorted(payload.items()):
            info = ZipInfo(name, date_time=(2026, 12, 31, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            out.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    contents = buf.getvalue()
    with pymupdf.open(DOC) as doc:
        if doc.embfile_count():
            raise ValueError("Start from an ordinary pdfLaTeX build without attachments")
        pages = len(doc)
        outline = doc.get_toc()
        doc.embfile_add(NAME, contents, filename=NAME, ufilename=NAME,
                        desc="Manuscript, Lean 4 source, exact certificates, logs and checksums")
        raw = doc.tobytes(garbage=3, deflate=True)
    with pymupdf.open(stream=raw, filetype="pdf") as result:
        if len(result) != pages or result.get_toc() != outline or result.embfile_names() != [NAME]:
            raise ValueError("Unexpected document structure after packing")
        with ZipFile(BytesIO(result.embfile_get(NAME))) as arc:
            if arc.testzip() or set(arc.namelist()) != set(payload):
                raise ValueError("Invalid source archive")
            for path, original in payload.items():
                if arc.read(path) != original:
                    raise ValueError("Mismatch in " + path)
    DOC.write_bytes(raw)
    print("Packaged", pages, "pages with", len(payload) - 1, "source and verification files")
    print("SHA-256", sha256(raw).hexdigest())


if __name__ == "__main__":
    package()
