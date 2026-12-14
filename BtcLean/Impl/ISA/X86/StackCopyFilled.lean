import BtcLean.Impl.ISA.X86.StackCopyPublish
import BtcLean.Impl.ISA.X86.StackCopyPayload

/-!
  # Read the copied item through the published stack

  Both copy paths preserve the initialized header. The final two
  updates set the byte count and install the element in the stack.

  Checked claims:
  * The stack holds one item whose length and bytes agree with the
    original source vector.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}


/-- Before copying any bytes, the new element is empty and has
room for precisely the requested length. -/
theorem initialHeader (m : Memory) (fresh ptr : Word) (n : Nat) :
    Output.Header (prepared m fresh ptr n) fresh ptr ptr (ptr + word n) := by
  unfold Output.Header prepared
  refine ⟨?_, ?_, Scan.read_eight ..⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero fresh]
    simp (disch := decide) only [DisjointRead.read_field]
    rw [BitVec.add_zero]
    exact Scan.read_eight ..
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight ..

/-- After publishing the copied buffer the outer vector contains one
element and the inner vector contains exactly the input bytes. -/
theorem filled {bytes : List UInt8} {t : State}
    (env : Inputs p live m r base sp fs canary)
    (payload : Output.Holds m (r 2) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (prev : Waiting live sp canary r m heap) (alloc : StackMove.Allocation live p fresh)
    (storage : DataAllocation (withHeader live fresh) p ptr bytes.length)
    (copy : Copied (withHeader live fresh) base sp fs fresh buf ptr bytes.length r
      (prepared heap fresh ptr bytes.length) t) :
    Output.Header (published t.mem (r 7) fresh ptr bytes.length)
      (r 7) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds (published t.mem (r 7) fresh ptr bytes.length)
      fresh ptr (ptr + word bytes.length) bytes := by
  have item := sourceAfter env payload src gap prev.1
  have init := prepared_frame heap fresh ptr bytes.length
  have space := elementLive alloc
  have free : DisjointRead sp 24 fresh 24 :=
    Output.narrow (Heap.Fresh.apart alloc env.frame).flip (by decide)
  have intact := (initialHeader heap fresh ptr bytes.length).after
    (fun i hi => copy.2.2.2.1 _ _ (space.field i 8 hi) (free.field i 8 hi))
  have write : Framed t.mem (filledHeader t.mem fresh ptr bytes.length) fresh 24 := by
    unfold filledHeader
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  have put := Output.install_frame (filledHeader t.mem fresh ptr bytes.length) (r 7) fresh 24
  refine ⟨Output.install_header .., VectorFrame.header put
    (Heap.Fresh.apart alloc env.output.1).flip (intact.setFinish _), ?_⟩
  intro i hi
  exact (put.byte (Heap.Fresh.apart storage (priorLive fresh env.output.1)).flip hi).trans
    ((write.byte (Heap.Fresh.apart storage space).flip hi).trans
      ((copy.2.2.2.2 i hi).trans
        ((init.byte (Heap.Fresh.apart alloc src) hi).trans (item.2 i hi))))

end BtcLean.Impl.ISA.X86.StackCopy
