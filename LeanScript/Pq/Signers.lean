import LeanScript.Pq.Output
import LeanScript.Sign

/-!
  # Signing a base-layer leaf spend

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  The signing interface of the base layer: one oracle per scheme
  (`Signers`), each a function from a key and a 32-byte message to a
  signature, if the oracle holds the key. `signedMaterial` asks the oracle
  of each key's scheme to sign the leaf's `SIGHASH_DEFAULT` signature hash
  and turns the answer into the signature item the leaf's check expects: a
  P-521 signature as it is, a SHRINCS signature followed by the hash-type
  byte `0x00`. `Leaf.satisfy` turns the material into stack items and
  `Output.witness` appends the script and the proof.

  The signature hash depends on the transaction only through its body, so
  signing the unsigned transaction and then inserting the witness is
  sound.

  Checked claims:
  * `sigOk_of_p521`, `sigOk_of_shrincs`: an item built from a signature the
    scheme's verification accepts on the leaf's signature hash is accepted
    by the leaf's checker.
  * `Output.verifyOutput_of_signed`: the stack items the satisfier returns
    from signed material, with the leaf's script and proof, are accepted by
    the base-layer rule.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

/-- One signing oracle per scheme. -/
structure Signers where
  /-- The P-521 oracle: a 132-byte signature on a message under a 66-byte
  key. -/
  p521 : Signer
  /-- The SHRINCS oracle: a signature on a message under a 48-byte key. -/
  shrincs : Signer

namespace Output

/-- The `SIGHASH_DEFAULT` signature hash every signature check of a leaf
commits to, with no executed `OP_CODESEPARATOR`. -/
def leafSighash (rule : Rule) (ctx : SpendContext) (l : Leaf) : Option Hash256 :=
  sigMessage ctx (tapleafHash (rule.leafVersion l.kind) l.script) 0 0xFFFFFFFF

/-- The signature item for a key in a leaf of a kind on a message: the
scheme's oracle signature, with the hash-type byte `0x00` appended for
SHRINCS. -/
def signedItem (signers : Signers) (kind : LeafKind) (key msg : List UInt8) :
    Option (List UInt8) :=
  match keyScheme? kind key with
  | some .p521 => signers.p521 key msg
  | some .shrincs => (signers.shrincs key msg).map (· ++ [0])
  | none => none

/-- Material for spending a leaf: each key's signature item is built from
its scheme's oracle on the leaf's signature hash; the secrets are given. -/
def signedMaterial (rule : Rule) (ctx : SpendContext) (l : Leaf) (signers : Signers)
    (preimages : List (List UInt8)) : Material where
  signature key := (leafSighash rule ctx l).bind fun h => signedItem signers l.kind key h.bytes
  preimages := preimages

/-- A 132-byte signature that P-521 verification accepts under a 66-byte key
on the leaf's signature hash is accepted by the leaf's checker, in a leaf of
either kind. -/
theorem sigOk_of_p521 {rule : Rule} {ctx : SpendContext} {l : Leaf} {key sig : List UInt8}
    {h : Hash256} (hh : leafSighash rule ctx l = some h) (hkey : key.length = 66)
    (hlen : sig.length = 132) (hver : rule.schemes.verifyP521 key h.bytes sig = true) :
    (leafEnv rule ctx l).sigOk sig key = true := by
  rw [leafEnv, Env.tapscript_sigOk_eq_true]
  exact (verifySignature_eq_ok_iff ..).mpr ⟨.p521, 0, sig, h,
    (keyScheme?_eq_some_p521 _ _).mpr hkey,
    (sigItem_p521_eq_some_iff _ _ _).mpr (.inl ⟨hlen, rfl, rfl⟩), hh, hver⟩

/-- A signature that SHRINCS verification accepts under a 48-byte key on the
leaf's signature hash, followed by the hash-type byte `0x00`, is accepted by
the checker of a PQC leaf. -/
theorem sigOk_of_shrincs {rule : Rule} {ctx : SpendContext} {l : Leaf} {key sig : List UInt8}
    {h : Hash256} (hh : leafSighash rule ctx l = some h) (hkind : l.kind = .pqc)
    (hkey : key.length = 48) (hver : rule.schemes.verifyShrincs key h.bytes sig = true) :
    (leafEnv rule ctx l).sigOk (sig ++ [0]) key = true := by
  rw [leafEnv, Env.tapscript_sigOk_eq_true]
  exact (verifySignature_eq_ok_iff ..).mpr ⟨.shrincs, 0, sig, h,
    (keyScheme?_eq_some_shrincs _ _).mpr ⟨hkey, hkind⟩,
    (sigItem_shrincs_eq_some_iff _ _ _).mpr rfl, hh, hver⟩

/-- **The satisfier's spends are accepted.** For a tree of depth at most 128, with
CLTV and CSV active and accepted SHRINCS signatures of at least 49 bytes:
the stack items the satisfier returns for a leaf from signed material, with
the leaf's script and proof, are accepted by the base-layer rule, when the
leaf is not a disabled ECC leaf and there is room on the stack for its
peak. The satisfier returns a stack only when every item it uses is accepted
by the leaf's checker, which `sigOk_of_p521` and `sigOk_of_shrincs` give for
signatures the scheme's verification accepts. That the oracles return such
signatures is not assumed here and not proved. -/
theorem verifyOutput_of_signed (d : Output) (rule : Rule) (hdepth : d.tree.depth ≤ 128)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (hsize : ShrincsItemSize rule) (ctx : SpendContext)
    {l : Leaf} {proof : List UInt8} (hmem : (l, proof) ∈ d.proofs rule)
    (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true)) (signers : Signers)
    (preimages : List (List UInt8)) {stack : List (List UInt8)}
    (hsat : l.satisfy (leafEnv rule ctx l) (signedMaterial rule ctx l signers preimages) =
      some stack)
    (hroom : stack.length + l.peak ≤ 1000) :
    verifyOutput rule flags ctx (witness stack l proof) (d.root rule) = .ok () :=
  verifyOutput_of_eval d rule hdepth hcltv hcsv hsize ctx hmem hen hroom (Leaf.satisfy_sound hsat)

end Output

end LeanScript.Pq
