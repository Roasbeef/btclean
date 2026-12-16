import BtcLean.Impl.ISA.X86.VerifyUnlockModeFlags

/-!
  # The effective input and serialized prefix

  The transaction index chosen by the checker remains in memory.
  R14 is the current position and advances at the sequence write.
  Between calls both the active writer and local slots survive.

  Checked claims:
  * Each framed continuation retains the original selected index, effective count,
    temporary address and all caller sources.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

variable {body : TxBody}

variable {method : UInt8}

/-- The regular loop between successive SHA calls. -/
structure ModeCursor (method : UInt8) (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (j : Nat) (bytes : List UInt8) (s : State) : Prop where
  /-- The transaction, selected checker and linked images are still present. -/
  source : InputSource body i coin hash signature s.mem
  /-- The selected index and flags are unchanged. -/
  flags : ModeFlags method s.mem i
  /-- The count still denotes the effective input vector. -/
  count : (readLE s.mem (hashSP + 28) 4).truncate 32 =
    (word (Core.Legacy.inputCount body method.toUInt32)).truncate 32
  /-- The output number's local slot is addressed through the original saved pointer. -/
  temp : readLE s.mem (hashSP + 32) 8 = hashSP + 152
  /-- The active writer, transaction, script and current index are in registers. -/
  regs : InputRegs s j
  /-- The receiver contains the exact stream processed before this state. -/
  stream : Core.Sha.Buffered s.mem writerContext bytes

/-- A completed writer step keeps the selected input, effective vector
length and receiver independent of any nested scratch contents. -/
theorem ModeCursor.after
    (h : ModeCursor method body i coin hash signature j bytes s)
    (frame : InputFrame s.mem y.mem) (regs : InputRegs y n)
    (stream : Core.Sha.Buffered y.mem writerContext data) :
    ModeCursor method body i coin hash signature n data y := by
  refine ⟨h.source.after frame.span, h.flags.after (fun a k low _ => frame a k low),
    ?_, ?_, regs, stream⟩
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), h.count]
  rw [frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), h.temp]

/-- A checked read-only step with preserved nonvolatile values and
index leaves the whole cursor intact. -/
theorem ModeCursor.same
    (h : ModeCursor method body i coin hash signature j bytes s)
    (heap : y.mem = s.mem) (regs : InputRegs y j) :
    ModeCursor method body i coin hash signature j bytes y :=
  h.after (by rw [heap]; exact InputFrame.refl _) regs (by rw [heap]; exact h.stream)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
