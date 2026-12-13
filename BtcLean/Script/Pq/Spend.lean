import BtcLean.Script.Spend.VerifyScript
import BtcLean.Script.Pq.MerkleProof
import BtcLean.Script.Pq.Checker
import BtcLean.Script.Pq.LeafStep

/-!
  # Spending a base-layer output

  A base-layer output's script is `<version> <32-byte merkle root>`: a
  witness program whose version is the rule's (`Rule.witnessVersion`) and
  whose program is the root of a tree of leaf scripts. There is no internal
  key and no key path.

  `verifyOutput` is the rule for a spend of such a program. The witness is
  the items the leaf script consumes, then the leaf script, then the proof
  (`MerkleProof`). The rule parses the proof, walks from the script's
  `TapLeaf` hash under the proof's leaf version to a root, and requires
  that root to be the program. Then, by the leaf version:

  * an ECC leaf fails if the rule has ECC leaves disabled (with
    `pubkeyType`, since `SpendError` has no name for a disabled leaf), and
    otherwise runs;
  * a PQC leaf runs, whether or not ECC leaves are disabled;
  * a leaf of any other version succeeds without running, as an unknown
    leaf version does under BIP341.

  A leaf runs with `executeLeaf`: BIP342's `ExecuteWitnessScript` over the
  base-layer interpreter, with the leaf's signature checker
  (`signatureChecker`), the witness's serialized size plus 50 as validation
  weight, and without the 520-byte limit on the initial stack elements,
  which a SHRINCS signature exceeds. Pushes in the script keep that limit.

  `verifyScript` is the base-layer rule for one input as a soft fork of the
  consensus rule: the consensus `verifyScript` must accept, and if the
  spent script is a base-layer witness program and WITNESS is active,
  `verifyOutput` must accept as well. The consensus rule already requires
  an empty scriptSig for a native witness program and leaves the program
  itself unencumbered, so only the second part constrains the witness.
-/

namespace BtcLean.Script.Pq

open BtcLean.Script.Interpreter

/-- Execute a base-layer leaf script on a stack (top first): the
`OP_SUCCESSx` pre-scan and the initial 1,000-element limit, then the
script, which must leave exactly one true element. -/
def executeLeaf (flags : Flags) (checker : SignatureChecker) (validationWeight : Int)
    (script : List UInt8) (stack : List (List UInt8)) : Except SpendError Unit :=
  if OpSuccessScan.scan script = .found then .ok ()
  else if OpSuccessScan.scan script = .malformed then .error (.script .badOpcode)
  else if 1000 < stack.length then .error (.script .stackSize)
  else
    match leafEval flags checker validationWeight script stack with
    | .error e => .error (.script e)
    | .ok [top] => if castToBool top then .ok () else .error .evalFalse
    | .ok _ => .error .cleanStack

/-- The script of a base-layer output: the version opcode of the rule's
witness version, then a push of the 32-byte merkle root. -/
def scriptPubKey (rule : Rule) (root : List UInt8) : List UInt8 :=
  UInt8.ofNat (0x50 + rule.witnessVersion) :: 0x20 :: root

/-- A spend of a base-layer output with the 32-byte program `program`: the
witness (bottom element first) is stack items, a leaf script and a proof
that the script is a leaf of the tree with that root; the leaf then runs
according to its kind. -/
def verifyOutput (rule : Rule) (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (program : List UInt8) : Except SpendError Unit :=
  match witness.reverse with
  | proof :: script :: inputs =>
    match MerkleProof.parse proof with
    | none => .error .taprootWrongControlSize
    | some parsed =>
      if parsed.root script ≠ program then .error .witnessProgramMismatch
      else
        match rule.leafKind? parsed.leafVersion with
        | none => .ok ()
        | some kind =>
          if kind = .ecc ∧ rule.eccDisabled = true then .error (.script .pubkeyType)
          else
            executeLeaf flags
              (signatureChecker rule kind ctx (tapleafHash parsed.leafVersion script))
              (witnessSerializedSize witness + 50) script inputs
  | _ => .error .witnessProgramWitnessEmpty

/-- The base-layer rule for one input, as a soft fork of the consensus
rule: `verifyScript` accepts, and a spend of a base-layer witness program
also satisfies `verifyOutput`. -/
def verifyScript (rule : Rule) (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    Except SpendError Unit :=
  match Script.verifyScript flags ctx scriptSig scriptPubKey witness with
  | .error e => .error e
  | .ok () =>
    match witnessProgram? scriptPubKey with
    | some (version, program) =>
      if flags.witness = true ∧ version = rule.witnessVersion ∧ program.length = 32 then
        verifyOutput rule flags ctx witness program
      else .ok ()
    | none => .ok ()

end BtcLean.Script.Pq
