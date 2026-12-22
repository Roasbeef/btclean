import BtcLean.Impl.ISA.RV64.VerifyKeyHashCrypto

/-!
  # The first RV64 Core SHA-256 service

  Write consumes the actual argument registers. Its reply
  retains the interpreter's digest vector. The caller rechecks
  that vector before selecting the final output address.

  Checked claims:
  * The receiver contains the full blocks, suffix and key length.
  * The saved 20-byte vector and the interpreter code survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x y z : State}

/-- Write returns a reference to its receiver. The input and
the receiver come directly from the three ABI arguments. -/
def afterWrite (scratch : Memory) (x : State) : State :=
  returned x (x.regs 10) scratch (Core.Sha.write x.mem (x.regs 10) (x.regs 11) (x.regs 12))

/-- The concrete response can only change the 104-byte receiver
and the explicitly reserved scratch bytes. -/
theorem writeRead {a : Word} {n : Nat} (ctx : x.regs 10 = receiver)
    (scratch : Memory) (low : DisjointRead 0x7000 scratchSize a n)
    (high : DisjointRead receiver 104 a n) :
    readLE (afterWrite scratch x).mem a n = readLE x.mem a n := by
  unfold afterWrite returned
  simp only [ctx]
  exact (scratchFrame scratch _ a n low).trans (Core.Sha.writeFramed _ _ _ _ _ _ high)

/-- Write and its scratch bytes are confined below the caller's
saved registers. -/
theorem writeFrame (ctx : x.regs 10 = receiver) (scratch : Memory) :
    Scan.Framed x.mem (afterWrite scratch x).mem 0x7000 3224 := by
  intro a n gap
  exact writeRead ctx scratch (by simpa using gap.storeField 0 scratchSize (by decide))
    (gap.storeField 2984 104 (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- With any callee scratch, Write produces exactly the buffered
key and leaves the digest vector and interpreter text intact. -/
theorem Writing.buffer (entry : Writing sig hash signature key ptr address array fresh x start)
    (scratch : Memory) :
    let y := afterWrite scratch x
    Core.Sha.Buffered y.mem receiver key ∧
    Core.Output.Header y.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript y.mem ∧ HashText y.mem := by
  have frame := writeFrame entry.context scratch
  refine ⟨?_, entry.result.after ?_, framedText frame entry.image entry.exec,
    entry.helpers.framed frame⟩
  · have bound : key.length < 2 ^ 64 := by have := entry.input.2.2.2.1; omega
    have write := Core.Sha.written entry.initial entry.length bound entry.item.2
    simp only [afterWrite, returned, entry.context, entry.data]
    exact write.after (scratchFrame _ _) (away (by decide))
  intro i hi
  have low : DisjointRead 0x7000 scratchSize (child sp + 816) 24 := away (by decide)
  have high : DisjointRead receiver 104 (child sp + 816) 24 := away (by decide)
  exact writeRead entry.context scratch (low.field i 8 hi) (high.field i 8 hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
