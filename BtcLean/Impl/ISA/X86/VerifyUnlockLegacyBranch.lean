import BtcLean.Impl.ISA.X86.EvalLegacySlots
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyReach

/-!
  # The selected x86-64 input reaches the linked legacy hash decision

  The transaction and index come from the reached checker call. The
  input and output vector lengths are recovered from its original
  header. All access and frame conditions follow from the installed
  addresses and stack layout.

  Checked claims:
  * The checker reaches +2143 exactly for missing-output SINGLE and
    +171 otherwise, with the same transaction pointer and index.
  * The trace supplies the actual checked writes, executable image,
    saved arguments and method byte at the chosen destination.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

/-- Six pushes and a 744-byte reservation follow the three words
placed on the stack by the checker. -/
def hashSP : Word := checkerSP - 816

/-- A reached checker call and its continued instruction trace through
the first choice between the two legacy result paths. -/
structure LegacyDecision (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (ptr address array : Word) (method : UInt8) (v u t d : State) : Prop where
  /-- The checker enters the hash routine with the installed input. -/
  entry : LegacyHashEntry tx i coin hash signature key ptr address array method v u t
  /-- The actual comparisons choose the branch for this transaction. -/
  choice : AtChoice permissions coreAMD64SignatureHashBase hashSP t i method d
    (destination method i tx.body.outputs.val.length)

/-- All entry, memory, permission and pointer premises of the linked
hash decision hold for the actual selected input. -/
theorem LegacyHashEntry.branch
    (h : LegacyHashEntry tx i coin hash signature key ptr address array method v u t)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input) :
    ∃ d, LegacyDecision tx i coin hash signature key ptr address array method v u t d := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.reached.path
  obtain ⟨inSize, outSize⟩ := h.fields.2.toHeaderAt.sizes limits
  rw [← h.selected.1] at inSize outSize
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  have header : UserSpan permissions.readable (t.regs 2) 40 := by
    rw [h.selected.1]
    exact readable (by decide)
  have away : DisjointRead hashSP 792 (t.regs 2) 40 := by
    rw [h.selected.1]
    exact separate (by decide) (by decide) (by decide)
  have tls : t.fsBase = 0x6000 := call.args.2.2.2.1
  obtain ⟨mid, test⟩ := Eval.LegacyHash.select (sp := hashSP) h.text.1 h.text.2 h.pc
    call.call.stack.1 h.selected.2.1 h.args.2 call.call.stack.2.2.1 h.selected.2.2.2
    (readable (by decide)) (writable (by decide) (by decide))
    (by rw [tls]; exact readable (by decide))
    (by rw [tls]; exact separate (by decide) (by decide) (by decide))
    header away inSize limits.inputs valid
  obtain ⟨d, after⟩ := test.branch h.text.1 h.text.2 (Core.Legacy.indexFits limits selected)
    header away outSize limits.outputs
  exact ⟨d, h, after⟩

/-- The linked decision leaves the original script, transaction,
index, full method, destination and amount address available. -/
theorem LegacyDecision.arguments
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d) :
    d.regs 3 = scriptCode ∧ d.regs 15 = transaction ∧ d.regs 14 = word i ∧
    d.regs 4 = hashSP ∧ d.regs 9 = checker + 24 ∧
    readLE d.mem (hashSP + 48) 8 = checkerSP + 48 ∧
    (readLE d.mem (hashSP + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32 ∧
    d.fsBase = 0x6000 ∧ d.directionFlag = false := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  refine ⟨h.choice.refs.1.trans h.entry.args.1, h.choice.args.1.trans h.entry.selected.1,
    h.choice.args.2, h.choice.top, h.choice.refs.2.trans call.call.args.2,
    h.choice.slots.2.2.2.1.trans call.call.buffers.1, ?_,
    h.choice.tls.trans call.args.2.2.2.1, h.choice.path.direction.trans call.args.2.2.2.2⟩
  rw [h.choice.slots.2.1, h.entry.args.2]
  simp [BitVec.truncate, BitVec.zeroExtend]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
