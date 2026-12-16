import BtcLean.Impl.ISA.X86.VerifyUnlockCompactFrame

/-!
  # The live x86-64 CompactSize entry

  The caller supplies a bounded count, the previous SHA prefix and an
  actual stack link. The prologue saves the words later restored by RET.

  Checked claims:
  * The prologue preserves all bytes outside its reservation and places
    the register spills and guard at the exact exit offsets.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

/-- Inputs of a linked CompactSize invocation on the current HashWriter. -/
structure CompactEntry (start : State) (n : Nat) (bytes : List UInt8) : Prop where
  /-- Both functions have executable code at their exact loaded locations. -/
  images : CompactImages start.mem
  /-- The helper is entered at its first instruction. -/
  pc : start.pc = coreAMD64WriteCompactSizeBase
  /-- The stack names an actual canonical return address above the frame. -/
  stack : start.regs 4 = writerLink ∧ (readLE start.mem writerLink 8).toNat < 2 ^ 47
  /-- The thread has its expected TLS base and clears DF. -/
  thread : start.fsBase = 0x6000 ∧ start.directionFlag = false
  /-- RDI and RSI hold the initialized writer and the input count. -/
  args : start.regs 7 = writerContext ∧ start.regs 6 = word n
  /-- The count has a one- or three-byte representation with room in the stream. -/
  bounds : n ≤ 2 ^ 15 ∧ bytes.length + 3 < 2 ^ 64
  /-- The receiver records the earlier input bytes. -/
  prior : Core.Sha.Buffered start.mem writerContext bytes

/-- The linked prologue changes only the private 56-byte frame. -/
theorem compactSavedFrame (start : State) :
    Scan.Framed start.mem (saved start.mem compactBase start.fsBase start.regs)
      compactBase 56 := by
  exact ((Scan.Framed.write (off := 48) (width := 8) (by decide)
    (fun _ _ _ => rfl)).write (by decide)).write (by decide)

/-- The saved RBX, RBP and thread guard occupy the three exact word slots
read at the end of CompactSize. -/
theorem compactSavedWords (start : State) :
    let heap := saved start.mem compactBase start.fsBase start.regs
    readLE heap (compactBase + 40) 8 = start.regs 3 ∧
      readLE heap (compactBase + 48) 8 = start.regs 5 ∧
      readLE heap (compactBase + 24) 8 = readLE start.mem (start.fsBase + 40) 8 := by
  have x : DisjointRead (compactBase + 24) 8 (compactBase + 40) 8 :=
    separate (by decide) (by decide) (by decide)
  have y : DisjointRead (compactBase + 24) 8 (compactBase + 48) 8 :=
    separate (by decide) (by decide) (by decide)
  have z : DisjointRead (compactBase + 40) 8 (compactBase + 48) 8 :=
    separate (by decide) (by decide) (by decide)
  dsimp only [saved]
  rw [x.read_store, y.read_store, z.read_store, Scan.read_eight, Scan.read_eight, Scan.read_eight]
  exact ⟨rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
