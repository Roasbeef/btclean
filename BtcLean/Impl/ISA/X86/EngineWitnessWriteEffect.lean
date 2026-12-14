import BtcLean.Impl.ISA.X86.EngineWitnessWriteReply

/-!
  # The buffered x86-64 key digest after Write

  Checked claims:
  * The 32 occupied bytes are precisely the SHA-256 digest of the
    second unlocking item. Both length words now equal 32.
  * The three spills and callee scratch cannot alter any live item.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.Scan (Framed)
variable {u back t w : State}

/-- The last private byte of the digest immediately precedes
the wrapper's saved base pointer. -/
def writeSize : Nat := shaScratch methodBase + 168

/-- Every byte outside the scratch, argument and receiver area still
has its value at the method call. -/
theorem WriteCall.frame (call : WriteCall key t w) (scratch : Memory) :
    Framed w.mem (writeEffect scratch w) 0x7000 writeSize := by
  intro x n away
  have low : DisjointRead 0x7000 (shaScratch methodBase + 40) x n :=
    fun j hj => (show shaScratch methodBase + 40 ≤ writeSize by decide).trans (away j hj)
  have high : DisjointRead (w.regs 0) 104 x n := by
    rw [call.ctx]
    exact away.storeField (shaScratch methodBase + 64) 104 (by unfold writeSize; omega)
  rw [writeEffect, call.top]
  exact (methodHeap_frame _ _ _ _ _ (.inl rfl) _ _ low).trans
    (Ripemd.write_framed _ _ _ _ _ _ high)

/-- The method pops the exact link pushed by the wrapper. -/
theorem WriteCall.linkAfter (call : WriteCall key t w) (scratch : Memory) :
    readLE (writeEffect scratch w) (w.regs 4) 8 = btcdAMD64Ripemd160Base + 156 := by
  have link := call.link
  rw [call.top] at link
  rw [writeEffect, call.top, methodHeap_link _ _ _ _ _ (.inl rfl)]
  exact (Ripemd.write_framed _ _ _ _ _ _ (by
    rw [call.ctx]; exact separate (by decide) (by decide) (by decide))).trans link

/-- Write puts the original receiver, pointer and length in the
three caller slots above the pushed return link. -/
theorem WriteCall.spills (call : WriteCall key t w) (scratch : Memory) :
    SliceAt (writeEffect scratch w) (w.regs 4 + 8) (w.regs 0) (w.regs 3) (w.regs 1) := by
  rw [writeEffect, call.top]
  exact methodHeap_spills _ _ _ _ _ (.inl rfl)

/-- The bytes that Write buffered are exactly the SHA-256 result
of the second unlocking item. No compression block is full. -/
theorem WriteCall.buffered (call : WriteCall key t w) (scratch : Memory) :
    Ripemd.Buffered (writeEffect scratch w) (methodBase + 64) (Sha256.sha256 key.data) := by
  have state := call.init.write (len := w.regs 1) (by rw [Sha256.sha256_length]; exact call.size.1)
    (Sha256.sha256_length key.data) call.digest
  rw [writeEffect, call.top]
  have keep := state.after (methodHeap_frame scratch _ (w.regs 0) (w.regs 3) (w.regs 1)
    (off := 8) (.inl rfl)) (by rw [call.ctx]; exact separate (by decide) (by decide) (by decide))
  rw [← call.ctx]
  exact keep

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
