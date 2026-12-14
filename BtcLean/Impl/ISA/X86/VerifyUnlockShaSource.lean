import BtcLean.Impl.ISA.X86.VerifyUnlockShaWrite

/-!
  # The physical x86-64 SHA-256 input

  The checked call passes a pointer and a length in separate registers.
  The third live vector supplies both values from the copied key.

  Checked claims:
  * The machine's readable byte range agrees with the second push.
  * The receiver, result and pushed link do not overlap the source.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)

variable {array fresh : Word} {last ctor back : State}

variable {dst : State}

/-- The interval passed to the writer in RSI and RDX is readable.
The bytes agree with the public key and are separate from the receiver,
result buffer and return address. -/
structure WriterInput (key : List UInt8) (dst : State) : Prop where
  /-- The token supplies a permitted nonempty data push. -/
  bounds : 0 < key.length ∧ key.length ≤ 520
  /-- The register represents the original byte count without truncation. -/
  length : (dst.regs 2).toNat = key.length
  /-- The source allocation ends before the address space wraps. -/
  fits : (dst.regs 6).toNat + key.length < 2 ^ 64
  /-- The full requested range is readable in user mode. -/
  access : UserSpan permissions.readable (dst.regs 6) (dst.regs 2).toNat
  /-- Every byte of the copied allocation matches the second push. -/
  bytes : ∀ i, ∀ hi : i < key.length, dst.mem (dst.regs 6 + word i) = key[i].toBitVec
  /-- The SHA context can be read and updated. -/
  receiver : UserSpan permissions.readable (dst.regs 7) 104 ∧
    UserSpan permissions.writable (dst.regs 7) 104
  /-- Updating the context cannot overwrite the source. -/
  context : DisjointRead (dst.regs 7) 104 (dst.regs 6) key.length
  /-- The pending digest sits outside the source. -/
  result : DisjointRead (reader 20) 20 (dst.regs 6) key.length
  /-- The pushed link is separate from the source. -/
  separate : DisjointRead (dst.regs 4) 8 (dst.regs 6) key.length

/-- The checked writer arguments and the contents of the third slot
determine the actual byte range read by SHA-256. -/
theorem WriteAt.input (step : WriteAt fresh key back dst)
    (src : ShaInput permissions sp (reader 20) fresh key dst)
    (stack : MainStack permissions live dst.mem sp array 4
      [(ptr, signature), (address, key), (fresh, key)])
    (bounds : 0 < key.length ∧ key.length ≤ 520) : WriterInput key dst := by
  have length : (dst.regs 2).toNat = key.length := by
    rw [step.length, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨bounds, length, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step.src]
    exact src.fits
  · rw [step.src, length]
    exact src.access
  · rw [step.src]
    exact src.source.2
  · rw [step.receiver]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [step.receiver, step.src]
    exact src.frame.storeField 1488 104 (by decide)
  · rw [step.src]
    exact src.gap
  rw [step.top, step.src]
  exact (stack.storage.2.1.tail.tail.head.2.apart
    (Core.StackItems.prior _ (held (by decide)))).flip

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
