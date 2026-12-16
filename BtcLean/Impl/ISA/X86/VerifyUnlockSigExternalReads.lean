import BtcLean.Impl.ISA.X86.VerifyUnlockSigExternalMove

/-!
  # Original inputs at the external payload loop

    The new allocation holds the header only. The source for the coming
  copy is the original signature vector on the interpreter stack.

  Checked claims:
  * The call and its zero-count response preserve both inputs.
  * The relocated header and all three published fields survive the shift.
  * Both the locking script and the original signature remain readable.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

variable {heap : Memory} {after : State}

/-- The zero-count reply changes no bytes, so its frame extends
the protected reads from the return of the growth routine. -/
theorem ExternalMove.reads (move : ExternalMove signature ptr back stub after)
    (g : Grew signature ptr y returned back) : BodyReads y.mem after.mem := by
  intro a k spill obj buf
  rw [move.frame a k (spill.storeField 64 8 (by decide)), g.reads a k spill obj buf]

/-- All published fields and all header bytes are live at the first
instruction of the common payload loop. -/
theorem ExternalMove.storage (move : ExternalMove signature ptr back stub after)
    (g : Grew signature ptr y returned back) (limit : signature.length ≤ 520) :
    GrowStorage signature after.mem := by
  have few : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  obtain ⟨count, base, cap, head⟩ := g.storage
  refine ⟨?_, ?_, ?_, head.after ?_⟩
  · exact (move.frame _ _ (separate (by decide) (by decide) (by decide))).trans count
  · exact (move.frame _ _ (separate (by decide) (by decide) (by decide))).trans base
  · exact (move.frame _ _ (separate (by decide) (by decide) (by decide))).trans cap
  intro i hi
  exact move.frame.byte (show DisjointRead (builderSP - 8) 8 signatureBuffer 3 from
    separate (by decide) (by decide) (by decide)) (hi.trans_le few)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original signature remains the byte source of the payload copy.
The heap reservation is strictly above its allocation. -/
theorem BodyReads.payload (reads : BodyReads y.mem heap)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (earlier : Earlier live [(ptr, signature), (address, key)]) (limit : signature.length ≤ 520) :
    Core.ScriptRange heap ptr (ptr + word signature.length) signature ∧
    DisjointRead signatureBuffer 784 ptr signature.length := by
  obtain ⟨_, range, away⟩ := h.input limit
  have span := h.stack.storage.2.1.span
    (show (ptr, signature) ∈ [(ptr, signature), (address, key)] by simp)
  have buf := outsideSignature (fun p hp => (earlier p hp).trans
    (by simp only [List.length_cons, List.length_nil]; decide)) span
  refine ⟨range.after ?_, buf⟩
  intro i hi
  have eq := reads _ _ ((away _ _ (held (by decide))).field i 1 hi)
    ((away _ _ (held (by decide))).field i 1 hi) (buf.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The builder's writes leave the other local script object and its
twenty-five locking bytes intact. -/
theorem BodyReads.locking (reads : BodyReads y.mem heap)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (size : hash.length = 20) :
    Core.Storage heap (helperSP + 48) (helperSP + 48) 25 ∧
    Core.ScriptRange heap (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash) := by
  have field (i k : Nat) (fit : i + k ≤ 32) :=
    reads _ _ ((separate (by decide) (by decide) (by decide) :
      DisjointRead (insertSP - 8) 80 (helperSP + 48) 32).field i k fit)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead pushObject 32 (helperSP + 48) 32).field i k fit)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead signatureBuffer 784 (helperSP + 48) 32).field i k fit)
  constructor
  · have ptrEq : readLE heap (helperSP + 48) 8 = readLE y.mem (helperSP + 48) 8 :=
      field 0 8 (by decide)
    have count : readLE heap (helperSP + 48 + 28) 4 =
        readLE y.mem (helperSP + 48 + 28) 4 := field 28 4 (by decide)
    rw [Core.Storage, count, ptrEq]
    exact h.locking.1
  apply h.locking.2.after
  intro i hi
  rw [Spend.keyHashLength size] at hi
  have eq := field i 1 (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
