"""Regenerate the Goose snapshot of btcd's SHRINCS package.

The source is the `shrincs` module of the btcd branch `shrincs` (Roasbeef/btcd,
the code of btcsuite/btcd PR 2707) at the commit SHRINCS_COMMIT below, read
with `git archive` so the checkout's HEAD does not matter, and translated by
the Goose of the pinned Perennial checkout with the Go toolchain the other
generators pin.

Translated:
* every top-level declaration of `github.com/btcsuite/btcd/shrincs` (`params.go`,
  `hash.go`, `wots.go`, `trees.go`, `tree.go`, `huffman.go`, `mode.go`,
  `cache.go`, `parallel.go`, `shrincs.go`, and under `-tags purego` `lanes.go`
  and `lanes_noasm.go`; `doc.go` declares nothing), but for
  the bodies Goose refuses (below);
* every top-level declaration of the standard library's `encoding`, whose
  interface types `BinaryUnmarshaler` and `BinaryAppender` the hasher asserts
  its `hash.Hash` to. Perennial has no `encoding` module.

`crypto/hmac`, which only the signer's randomizers `prfMsgSL` and `prfMsgSF`
call, is modelled by `Txscript/Crypto/Hash/HmacGoose.lean`
(`generate_hmac.py`): Goose's translation of `hmac.New` and the code it runs,
without the packages' initialisers and `Assumptions` classes. The import of
Perennial's absent `crypto/hmac` module becomes the import of that one.

Refused: Goose's model check refuses a whole copy of a struct or array between
two memory places, because gc's Move and the semantics disagree when the two
sides partially overlap (Perennial `docs/design/unsafe-memory.md`, R4). Two
statements at the pinned commit are such copies, though neither can overlap:
`sk.pub.sfRoot = c.root` in `generateKey` and `roots[j] = rows[0][0]` in
`newBalancedCache`. Goose runs with `-ignore-errors`, which leaves out the
`.impl` of each function holding a refused statement. REFUSED lists the
refusals expected, and the generator fails unless Goose reports exactly those
and omits exactly those bodies. `Dropped.txt` lists the two functions. Copying
through a local variable in btcd would let Goose translate both.

Dropped: a declaration is dropped when it names a declaration of a package
that has no Lean model here (`crypto/hmac`'s `initialize'` and `Assumptions`),
or a declaration that was itself dropped. `ShrincsGoose/Dropped.txt` lists
each with the name that caused it. The package's `initialize'` and
`Assumptions` class are among them. `Assumptions` also names Perennial's
`crypto/sha256.Assumptions`, whose `Sum256` unfolds to Perennial's trusted
primitive, which the SHA-256 proofs replace with Go's body
(`GenericSha256Executed`); the proofs state the unfoldings they use as their
own hypotheses.

Post-processing, all of it mechanical: Goose's `module`, `public import` and
`@[expose] public section` header becomes the plain header of the other
snapshots, and the imports of Perennial's absent `encoding` and `crypto/hmac`
modules become the imports of the translated ones. proofgen states its points-to and field-access
instances under the package's `Assumptions`; `ShrincsGoose/Proof.lean` states
each struct's instances under the type assumptions of that struct and of its
fields' named types.

Outputs (under `Verification/Btcd/`):
* `ShrincsGoose/Encoding.lean`: the translation of `encoding`;
* `ShrincsGoose/Shrincs.lean`: the translation of the SHRINCS package;
* `ShrincsGoose/Proof.lean`: proofgen's instances for the package's structs;
* `ShrincsGoose/Dropped.txt`: the dropped declarations;
* `ShrincsGoose.lean`: the umbrella.

Without `--write` the outputs are compared with the committed files.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from generate import PERENNIAL, run
from generate_sha256 import GO, namespace_body, paragraphs, strip_doc

HERE = Path(__file__).resolve().parent
SHRINCS_COMMIT = "d9681dc004b46e1e959136a6adc5630b62b5000f"
SHRINCS = "github.com/btcsuite/btcd/shrincs"
SHRINCS_NS = "github_com.btcsuite.btcd.shrincs"
ENCODING = "encoding"
# Declarations without a Lean model here: a declaration naming one is dropped.
UNMODELLED = ["crypto.hmac.initialize'", "crypto.hmac.Assumptions"]
# The statements Goose's model check refuses (R4), as (file, line) -> (the Go
# function holding it, the statement). Goose omits each such function's body.
REFUSED = {
    ("cache.go", 202): ("newBalancedCache", "roots[j] = rows[0][0]"),
    ("shrincs.go", 136): ("generateKey", "sk.pub.sfRoot = c.root"),
}
# Perennial modules absent from the pinned checkout, and the modules that
# translate them here.
TRANSLATED_IMPORTS = {
    "Perennial.Code.encoding": "ShrincsGoose.Encoding",
    "Perennial.Code.crypto.hmac": "Txscript.Crypto.Hash.HmacGoose",
}
# The type assumptions each struct's proofgen instances are stated under: the
# struct's own and those of its fields' named types.
PROOF_TYPES = {
    "lanes": ["node", "lanes"],
    "lane": ["lane"],
    "hasher": ["_root_.Perennial.hash.Hash", "_root_.Perennial.encoding.BinaryUnmarshaler",
               "_root_.Perennial.encoding.BinaryAppender", "node", "lanes", "hasher"],
    "Structure": ["Shape", "Structure"],
    "PublicKey": ["node", "PublicKey"],
    "Tree": ["treeKind", "Tree"],
    "leafSecret": ["node", "Shape", "Structure", "leafSecret"],
    "Leaf": ["Leaf"],
    "PrivateKey": ["node", "PublicKey", "Shape", "Structure", "treeKind", "Tree", "leafSecret",
                   "nodeCache", "PrivateKey"],
    "signOptions": ["node", "signOptions"],
}
# Further instance arguments of a struct's proofgen instances. Perennial
# states `sync.Once`'s points-to instances under `sync.Assumptions`, the
# unfoldings of Perennial's translation of `sync`.
PROOF_EXTRA = {
    "PrivateKey": "[_root_.Perennial.sync.Assumptions]",
}
OUT_DIR = "ShrincsGoose"

HEADER = """{imports}

/-!
  # Goose translation of {what}

  Generated by generate_shrincs.py from {source}, translated by the Goose
  of the pinned Perennial checkout with Go {go}. Declarations are Goose's,
  verbatim and in Goose's order{dropped}.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.all false

namespace Perennial
noncomputable section
"""

PROOF_HEADER = """import ShrincsGoose.Shrincs
import Perennial.GeneratedProof.sync
import Perennial.Proof.ProofPrelude
import Perennial.Golang.Theory

/-!
  # Goose proofgen instances for btcd's SHRINCS structs

  Generated by generate_shrincs.py with Goose's `proofgen` from the same
  package and commit as `ShrincsGoose/Shrincs.lean`. The points-to and
  field-access instances, verbatim; proofgen states them under the package's
  `Assumptions`, which the translation drops, and this file states each
  struct's instances under the type assumptions of the struct and its fields,
  and `PrivateKey`'s also under `sync.Assumptions`, which Perennial's
  `sync.Once` instances take.
-/

set_option linter.all false

namespace Perennial
open Iris Iris.BI
noncomputable section
namespace github_com.btcsuite.btcd.shrincs
"""

UMBRELLA = """import ShrincsGoose.Shrincs
import ShrincsGoose.Proof

/-!
  # Goose snapshot of btcd's SHRINCS package

  The translation of `github.com/btcsuite/btcd/shrincs` at the commit
  `generate_shrincs.py` pins, with the standard library's `encoding`
  interfaces and proofgen's struct instances. `ShrincsGoose/Dropped.txt`
  lists the declarations left out.
-/
"""


def lean_imports(source):
    """Goose's import lines as plain imports, translated modules replaced."""
    out = []
    for name in re.findall(r"^public import (\S+)$", source, flags=re.MULTILINE):
        out.append(TRANSLATED_IMPORTS.get(name, name))
    return "\n".join(f"import {n}" for n in out)


def decl_name(paragraph):
    """The declared name of a paragraph, or the paragraph's first line."""
    head = strip_doc(paragraph)
    m = re.match(r"(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:def|instance|class|structure|abbrev)"
                 r"\s+([^\s\[\(:]+)", head)
    return m.group(1) if m else head.splitlines()[0]


def mentions(body, name):
    return re.search(r"(?<![A-Za-z0-9_'])" + re.escape(name) + r"(?![A-Za-z0-9_'])", body)


def select(paras):
    """Split paragraphs into kept and dropped, closing over dropped names."""
    dropped = {}
    changed = True
    while changed:
        changed = False
        for p in paras:
            name = decl_name(p)
            if name in dropped:
                continue
            body = strip_doc(p)
            cause = next((u for u in UNMODELLED if mentions(body, u)), None)
            if cause is None:
                cause = next((d for d in dropped if not d.startswith("attribute")
                              and mentions(body, d)), None)
            if cause is not None:
                dropped[name] = cause
                changed = True
    return [p for p in paras if decl_name(p) not in dropped], dropped


def code_module(source, ns, what, origin, dropped_note=""):
    kept, dropped = select(paragraphs(namespace_body(source, ns)))
    header = HEADER.format(imports=lean_imports(source), what=what, source=origin, go=GO,
                           dropped=dropped_note)
    pid = paragraphs(namespace_body(source, "pkg_id"))
    text = (header + "\nnamespace pkg_id\n" + "\n".join(pid) + "\nend pkg_id\n\n"
            + f"namespace {ns}\n\n" + "\n\n".join(kept) + f"\n\nend {ns}\n\nend\nend Perennial\n")
    return text, dropped


def proof_module(source):
    body = namespace_body(source, SHRINCS_NS)
    parts = [PROOF_HEADER]
    for struct, types in PROOF_TYPES.items():
        inner = body[body.index(f"\nnamespace {struct}\n"):body.index(f"\nend {struct}\n")]
        inner = inner[inner.index("section def_\n") + len("section def_\n"):
                      inner.index("end def_")]
        kept = [p for p in paragraphs(inner) if p.startswith("noncomputable instance ")]
        variables = " ".join([f"[{t}.TypeAssumptions]" for t in types]
                             + ([PROOF_EXTRA[struct]] if struct in PROOF_EXTRA else []))
        parts.append(f"\nnamespace {struct}\nsection\n"
                     "variable [GooseExts] [GooseSemantics] [GooseInterp] "
                     "[go_gctx : GoGlobalContext]\n"
                     "variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]\n"
                     "variable [sem : go.Semantics]\n"
                     f"variable {variables}\n\n" + "\n\n".join(kept)
                     + f"\n\nend\nend {struct}\n")
    text = "".join(parts) + f"\nend {SHRINCS_NS}\n\nend\nend Perennial\n"
    if "package_sem" in text:
        raise SystemExit("a proofgen instance names the package's Assumptions")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("perennial", type=Path)
    parser.add_argument("btcd", type=Path, help="clone of the btcd fork containing SHRINCS_COMMIT")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    repo = args.perennial.resolve()
    fork = args.btcd.resolve()
    if run(["git", "rev-parse", "HEAD"], repo) != PERENNIAL or run(
        ["git", "status", "--porcelain", "--untracked-files=normal"], repo
    ):
        parser.error("use a clean checkout of Perennial at " + PERENNIAL)
    if run(["git", "rev-parse", SHRINCS_COMMIT + "^{commit}"], fork) != SHRINCS_COMMIT:
        parser.error("the btcd checkout does not contain commit " + SHRINCS_COMMIT)
    env = dict(os.environ, GOTOOLCHAIN=GO, CGO_ENABLED="0", GOFLAGS="", GOEXPERIMENT="")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        goose, proofgen = work / "goose", work / "proofgen"
        for tool, path in [(goose, "./goose/cmd/goose"), (proofgen, "./goose/cmd/proofgen")]:
            run(["go", "build", "-o", str(tool), path], repo,
                dict(env, GOWORK=str(repo / "go.work")))
        env["GOWORK"] = "off"
        archive = subprocess.run(["git", "archive", SHRINCS_COMMIT, "shrincs"], cwd=fork,
                                 check=True, capture_output=True).stdout
        subprocess.run(["tar", "-x", "-C", str(work)], input=archive, check=True)
        module = work / "shrincs"
        run(["go", "mod", "verify"], module, env)
        (work / "config").mkdir()
        refused = subprocess.run(
            [str(goose), "-ignore-errors", "-tags", "purego", "-dir", str(module), "-out",
             str(work / "generated"), SHRINCS, ENCODING],
            cwd=module, env=env, check=True, capture_output=True, text=True).stderr
        found = {(Path(f).name, int(line)) for f, line in
                 re.findall(r"^\s*src: (\S+\.go):(\d+):\d+$", refused, flags=re.MULTILINE)}
        statements = re.findall(r"modelcheck: copy of \S+ between two memory places \((.*?)\);",
                                refused)
        if found != set(REFUSED) or sorted(statements) != sorted(s for _, s in REFUSED.values()):
            raise SystemExit("Goose refused other statements than REFUSED lists:\n" + refused)
        run([str(proofgen), "-tags", "purego", "-dir", str(module), "-configdir",
             str(work / "config"), "-out", str(work / "proof"), SHRINCS], module, env)
        shrincs_src = (work / "generated" / "github_com/btcsuite/btcd/shrincs.lean").read_text()
        encoding_src = (work / "generated" / "encoding.lean").read_text()
        proof_src = (work / "proof" / "github_com/btcsuite/btcd/shrincs.lean").read_text()
    for fn, _ in REFUSED.values():
        if re.search(rf"^noncomputable def {fn}\.impl\b", shrincs_src, flags=re.MULTILINE):
            raise SystemExit(f"Goose translated the body of {fn}, which REFUSED lists")
    impls = set(re.findall(r"^noncomputable def (\S+)\.impl\b", shrincs_src, flags=re.MULTILINE))
    unfolded = set(re.findall(r"Unfold \S+(?: \S+)*? (\S+)\.impl$", shrincs_src, flags=re.MULTILINE))
    if unfolded - impls != {fn for fn, _ in REFUSED.values()}:
        raise SystemExit("Goose omitted other bodies than REFUSED lists: "
                         + ", ".join(sorted(unfolded - impls)))
    shrincs_text, dropped = code_module(
        shrincs_src, SHRINCS_NS, "btcd's SHRINCS package",
        f"`{SHRINCS}` at btcd commit `{SHRINCS_COMMIT[:7]}`",
        dropped_note=", except the declarations `Dropped.txt` lists")
    encoding_text, enc_dropped = code_module(encoding_src, ENCODING,
                                             "the standard library's `encoding`",
                                             f"the Go {GO} standard library's `encoding`")
    if enc_dropped:
        raise SystemExit("encoding: unexpected dropped declarations")
    if not dropped:
        raise SystemExit("expected the crypto/hmac initialiser and Assumptions to be dropped")
    listing = (f"# Goose declarations dropped from the SHRINCS snapshot at {SHRINCS_COMMIT}\n"
               "# Each names a declaration without a Lean model here, a dropped declaration,\n"
               "# or a body Goose refused to translate.\n"
               + "".join(f"{SHRINCS_NS}: {name} (needs {cause})\n"
                         for name, cause in dropped.items())
               + "".join(f"{SHRINCS_NS}: {fn}.impl (Goose refused `{stmt}` at {f}:{line}, R4)\n"
                         for (f, line), (fn, stmt) in sorted(REFUSED.items())))
    results = {
        f"{OUT_DIR}/Encoding.lean": encoding_text,
        f"{OUT_DIR}/Shrincs.lean": shrincs_text,
        f"{OUT_DIR}/Proof.lean": proof_module(proof_src),
        f"{OUT_DIR}/Dropped.txt": listing,
        "ShrincsGoose.lean": UMBRELLA,
    }
    for name, result in results.items():
        output = HERE / name
        if args.write:
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(result.encode("utf-8"))
        elif not output.exists() or result.encode("utf-8") != output.read_bytes():
            raise SystemExit("Goose output differs from " + name)
    print(f"Matched the Goose snapshot of btcd's SHRINCS package at {SHRINCS_COMMIT}.")


if __name__ == "__main__":
    main()
