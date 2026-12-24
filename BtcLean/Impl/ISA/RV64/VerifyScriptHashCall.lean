import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptSource
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacySingle

/-!
  # A call of SignatureHash with any script code

  The routine reads its transaction, script object, method and result
  address from the argument registers. The checker's own frame is not
  needed to follow the call, so P2PKH is one instance of this entry.

  Checked claims:
  * The checked branch reaches the version write or the constant copy.
  * The regular branch submits the first four bytes of the preimage.
  * A SINGLE method without its output returns the constant digest.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex)
open Core.Legacy (transaction caller)
open BtcLean.Serialize
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {script code hash signature key : List UInt8} {base ptr address array : Word}
  {r q : Nat → Word} {s t entry : State}

/-- Control is at the entry with a script object and all other arguments. -/
structure HashCall [supplied : Core.CallerMemory (BitVec 64)] (method : UInt8)
    (script code : List UInt8)
    (base : Word) (entry : State) : Prop where
  /-- The next instruction is the first of the routine. -/
  pc : entry.pc = coreRV64SignatureHashBase
  /-- The registers hold the transaction, method, script object and result. -/
  args : HashArgs method entry.mem entry.regs
  /-- The object holds this script code. -/
  source : ScriptSource script code base entry

/-- The P2PKH checker makes such a call after deleting any signature push. -/
theorem hashCall [Core.CallerMemory (BitVec 64)]
    (h : AtSignatureHash hash signature key ptr address array r q method s t)
    (size : hash.length = 20) :
    HashCall method (keyHashScript hash) (Spend.keyHashCode hash signature) (checkFrame + 56) t :=
  ⟨h.pc, h.args, scriptSource h size⟩

/-- From the entry, the checked branch reaches the writer or the
constant copy for the actual output count and method. -/
theorem HashCall.choose
    (h : HashCall (supplied := caller tx i coin) method script code base entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input) :
    ∃ u, AtHashChoice tx.body i method entry u := by
  let supplied := caller tx i coin
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  have image := h.source.image
  have size := h.source.size
  obtain ⟨mapped, ex⟩ := image.signatureHash size
  obtain ⟨fields, body⟩ := Core.Legacy.fields limits selected (image.keepsCaller size)
  obtain ⟨txPtr, idx, _, _⟩ := h.args.selected fields (by have := limits.inputs; omega)
  obtain ⟨a, start, atTest, args, saved⟩ := hashStart mapped ex h.args.2.1 txPtr idx
    body.toHeaderAt limits valid (image.inverseThirteen size) (image.field size rfl (by decide))
    h.source.guard
  rw [← h.pc] at start
  have live := image.trace start
  have later := Core.Legacy.fields limits selected (live.keepsCaller size)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, orig⟩ := hashSave_words entry.mem entry.regs
  obtain ⟨_, _, _, _, _, _, mode, _, version, _⟩ := h.args
  obtain ⟨u, path, pc, regs, mem⟩ := hashSelect (start.mapped mapped ex.2) ex args version
    (by rw [saved, orig, mode]) later.2.toHeaderAt limits valid (live.inverseFive size)
  rw [← atTest] at path
  exact ⟨u, start.trans path, pc, regs, by rw [mem, saved]⟩

/-- The missing output branch copies the constant result and returns
to the caller, whose other bytes are preserved. -/
theorem HashCall.single
    (h : HashCall (supplied := caller tx i coin) method script code base entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    ∃ out, SinglePath tx.body i method entry out ∧
      HashPost entry out (Script.Sighash.legacy code tx i method.toUInt32) := by
  let supplied := caller tx i coin
  obtain ⟨a, choice⟩ := h.choose limits selected
  have site := choice.pc
  rw [hashDestination, ite_eq_left ⟨single, missing⟩] at site
  have image := h.source.image
  obtain ⟨top, _, _, _, _, _, dest, _⟩ := choice.regs
  obtain ⟨b, copied⟩ := copyLegacyOne (image.trace choice.path) h.source.size site top
    (dest.trans h.args.2.2.1)
  obtain ⟨before, out, ran, ret, step, post⟩ :=
    copied.finish choice image h.source.size h.args h.source.guard
  rw [Script.Sighash.legacy_single_bug _ _ single missing]
  exact ⟨out, ⟨a, b, choice, copied, before, out, ran, ret, step, rfl⟩, post⟩

/-- The ordinary branch submits the version and reaches the count
test for every permitted reply. -/
theorem HashCall.submitVersion
    (h : HashCall (supplied := caller tx i coin) method script code base entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    VersionPath tx i code method entry (fun _ => True) := by
  let supplied := caller tx i coin
  obtain ⟨a, c⟩ := h.choose limits selected
  have mode := h.args.2.2.2.2.2.2.1
  have size := h.source.size
  have site := c.pc
  rw [hashDestination, ite_eq_right regular] at site
  have current := h.source.image.trace c.path
  have guard : readLE a.mem 0x6028 8 = 0xc0ffee :=
    (c.frame _ _ (away (by decide))).trans h.source.guard
  have top := c.regs.1
  obtain ⟨b, live⟩ := startVersion current size site top c.regs.2.2.2.2.1 (c.modes mode).2 guard
  have request := live.request current size limits selected top code
  exact ⟨a, b, c, live, request, live.argument current size limits selected _, reply_exists b,
    fun _ ok => ⟨afterVersion c mode live request ok, trivial⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
