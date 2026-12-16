import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterFrame

/-!
  # The live RV64 caller state after a signing write

  A single invariant carries the transaction pointer, script and
  input index, the live masks, the saved caller and the byte stream.
  Only the version has been submitted at the first continuation.

  Checked claims:
  * Every conforming response reaches the original count test.
  * The version in the signing stream is the selected transaction's
    version and every caller save is still live.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {i : Nat}

open BtcLean.Serialize

/-- These values and slots are needed at the first count test and
after the count is serialized. The entry state is the actual state at
the start of SignatureHash. -/
structure Live (entry : State) (i : Nat) (method : UInt8)
    (bytes : List UInt8) (t : State) : Prop where
  /-- The hash frame is still active. -/
  top : t.regs 2 = hashFrame
  /-- The platform registers agree with the original caller. -/
  platform : t.regs 3 = entry.regs 3 ∧ t.regs 4 = entry.regs 4
  /-- The original script and transaction arguments are in their saved registers. -/
  sources : t.regs 8 = entry.regs 11 ∧ t.regs 21 = transaction
  /-- Both copies of the selected input number are available. -/
  index : t.regs 9 = word i ∧ t.regs 27 = word i
  /-- The signing receiver is live across the call. -/
  receiver : t.regs 20 = context
  /-- The original caller, mode, canary and digest destination survive. -/
  saved : HashSaved entry.regs t.mem
  /-- The two computed mode words survive in separate slots. -/
  modes : readLE t.mem (hashFrame + 8) 8 = word method.toNat &&& 31 ∧
    readLE t.mem (hashFrame + 16) 8 = mask method
  /-- All writes so far are below the checker stack pointer. -/
  writes : PubWrites entry.mem t.mem
  /-- The current SHA-256 receiver represents exactly the submitted bytes. -/
  stream : Core.Sha.Buffered t.mem context bytes

/-- The version reply reaches the count test with the measured stream
and the original branch registers for every admitted scratch choice. -/
theorem afterVersion {body : TxBody}
    (choice : AtHashChoice body i method s t) (mode : s.regs 14 = word method.toNat)
    (call : AtVersion method t u)
    (request : Request [] (Codec.encode body.version) (coreRV64SignatureHashBase + 254) u)
    (reply : Reply u v) :
    v.pc = coreRV64SignatureHashBase + 254 ∧ v.regs 19 = mask method ∧
      v.regs 18 = 0x4ec4ec4ec4ec4ec5 ∧
      Live s i method (Codec.encode body.version) v := by
  obtain ⟨pc, _, kept, stream⟩ := request.returned reply
  have same (j : Nat) (hj : j ∈ [2, 3, 4, 8, 9, 18, 21, 27]) : v.regs j = t.regs j := by
    refine (kept j ?_).trans (call.live.2.2 _ hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    omega
  obtain ⟨top, code, index, _, txPtr, second, _, _, _, _, gp, tp, stride⟩ := choice.regs
  have fit := (call.live.2.2 2 (by decide)).trans top
  have change := request.changes (limit := hashFrame) reply (by rw [fit])
  have writes : PubWrites s.mem t.mem := by
    intro a n gap
    exact choice.frame a n (gap.storeField 336 832 (by decide))
  exact ⟨pc, (kept 19 (by decide)).trans call.live.2.1, (same 18 (by decide)).trans stride,
    (same 2 (by decide)).trans top, ⟨(same 3 (by decide)).trans gp, (same 4 (by decide)).trans tp⟩,
    ⟨(same 8 (by decide)).trans code, (same 21 (by decide)).trans txPtr⟩,
    ⟨(same 9 (by decide)).trans index, (same 27 (by decide)).trans second⟩,
    (kept 20 (by decide)).trans call.live.1, change.saved (call.saved choice.saved),
    change.modes (call.modes (choice.modes mode).1),
    below_trans writes (below_trans call.writes change.writes), stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
