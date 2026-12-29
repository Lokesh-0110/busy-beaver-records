"""Stage the previously verified NF development, checking its Git blob IDs."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PIN = "548fd1faa4c681a4e217eb99a00816a803396f99"
SOURCE = Path("nf-bb192/interpretations")
BLOBS = {
    "Host": "f7e00253f0e267b595c3233892de5832f0cf4d47",
    "HostTerm": "20d90bd015d951ad4dc6b324e5160f53adc8c36f",
    "NFUTerm": "a8ad64d403e567896bb7119c42aed914d23ac3a8",
    "NFModel": "a777f9348d07f7129425e6f877f6958bf3925ee4",
    "Hailperin": "5926ce2c8a849a407117393eca4111142fe24fec",
    "NFUCut": "d94bd7ca1a81e662a8609555c125181f8fbde6c3",
    "NFUArith": "6f0f723e6e74716fcfa5bfc25f4520acefdffc0d",
    "NFULadder": "bc72ec9d89989f6ce6a785d271b133c1c51c7ab5",
    "NFUSat": "6d73759dc25a500a69de489db9917dc9cde2ada7",
    "NFUSound": "bcc7140b9e86f8dcb1a3f418426f5b4caf576fac",
    "NFUHartogs": "f605c0538f633694c36a2412f0a4ac7bce807025",
    "NFUConstr": "25336c690c38b614a9c0fb12c827aef5f8e97f8c",
}


def blob_id(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def original(name, expected):
    path = SOURCE / (name + ".lean")
    local = HERE.parent / path
    if local.is_file() and blob_id(data := local.read_bytes()) == expected:
        return data
    # A later edit of the neighbouring project need not change this proof.
    result = subprocess.run(
        ["git", "show", f"{PIN}:{path.as_posix()}"],
        cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    if result.returncode or blob_id(result.stdout) != expected:
        sys.exit(f"Missing verified {path}. Fetch {PIN} from wlad-svennik/notes and retry.")
    return result.stdout


def imports(name, data):
    # Only the import headers change. The theorem statements and proofs are
    # identical to those in the pinned NF development.
    if name in ("Host", "NFUCut"):
        return data.replace(b"import Mathlib.Tactic\n", b"import Minimal\n", 1)
    if name == "NFModel":
        return re.sub(rb"(?:^public import Mathlib\.[^\n]+\n)+",
                      b"public import Minimal\n", data, count=1, flags=re.M)
    return data


def main():
    for name, expected in BLOBS.items():
        out = HERE / "base"
        if name not in ("Host", "HostTerm", "NFUTerm"):
            out = out / "ConNF" / "NF"
        out.mkdir(parents=True, exist_ok=True)
        target = out / (name + ".lean")
        data = imports(name, original(name, expected))
        if not target.is_file() or target.read_bytes() != data:
            target.write_bytes(data)
    print(f"Verified {len(BLOBS)} source files from {PIN}.")


if __name__ == "__main__":
    main()
