import BtcLean.Impl.ISA.Core.RipemdState
import BtcLean.Impl.ISA.Core.ShaBuffer
import BtcLean.Impl.ISA.ShaReply

/-!
  # Core's single RIPEMD-160 Write for HASH160

  The message is exactly 32 bytes. Compression only begins
  in Finalize. Core needs a single count at offset 88.

  Checked claims:
  * The pending input is the exact slice read from memory.
  * The effect stays inside the receiver.
-/

namespace BtcLean.Impl.ISA.Core.Ripemd

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Ripemd160

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {n : Nat}

/-- One SHA-256 digest occupies half of the first block. -/
def Buffered (m : Memory) (ctx : Word) (bytes : List UInt8) : Prop :=
  StateAt m ctx 32 ∧ bytes.length = 32 ∧
    ∀ i (hi : i < bytes.length), m (ctx + 20 + word i) = bytes[i].toBitVec

/-- A framed write away from the receiver retains the initial
chaining words, total byte count and pending digest. -/
theorem Buffered.after (h : Buffered m ctx bytes)
    (frame : Framed m heap base n) (gap : DisjointRead base n ctx 96) :
    Buffered heap ctx bytes :=
  ⟨h.1.after frame gap, h.2.1, fun i hi =>
    (frame.byte (gap.field 20 bytes.length (by rw [h.2.1]; decide)) hi).trans (h.2.2 i hi)⟩

/-- The first Write buffers the incoming 32-byte slice and sets
the single Core byte count. Other request sizes are outside
this service's contract. -/
def write (m : Memory) (ctx src len : Word) : Memory :=
  if len = 32 then
    storeLE 8 (Sha.install m (ctx + 20) (ShaReply.argument m src len)) (ctx + 88) len
  else m

/-- Write modifies only the 96-byte receiver. -/
theorem writeFramed (m : Memory) (ctx src len : Word) :
    Framed m (write m ctx src len) ctx 96 := by
  unfold write
  split
  · rename_i size
    subst len
    have fit : (ShaReply.argument m src 32).length = 32 := by
      simp [ShaReply.argument]
    intro a n gap
    exact ((gap.storeField 88 8 (by decide)).read_store _ _).trans
      (Sha.installFramed _ _ _ _ _ (gap.storeField 20 _ (by rw [fit]; decide)))
  exact fun _ _ _ => rfl

/-- The first 32-byte Write leaves all five IV words intact,
records the length and buffers the exact source bytes. -/
theorem written (init : Initial m ctx) (lenEq : len = word bytes.length)
    (size : bytes.length = 32)
    (input : ∀ i (hi : i < bytes.length), m (src + word i) = bytes[i].toBitVec) :
    Buffered (write m ctx src len) ctx bytes := by
  have request : len = 32 := by rw [lenEq, size]; rfl
  rw [write, ite_eq_left request, ShaReply.reads lenEq (by omega) input, request]
  let data := Sha.install m (ctx + 20) bytes
  have frame : Framed data (storeLE 8 data (ctx + 88) 32) (ctx + 88) 8 :=
    fun _ _ gap => gap.read_store _ _
  refine ⟨⟨fun i => ?_, Scan.read_eight ..⟩, size, fun i hi => ?_⟩
  · have gap : DisjointRead (ctx + 88) 8 ctx 20 := by
      simpa using DisjointRead.atOffsets ctx
        (dst := 88) (src := 0) (width := 8) (count := 20) (by decide)
    have apart : DisjointRead (ctx + 20) bytes.length ctx 20 := by
      rw [size]
      simpa using DisjointRead.atOffsets ctx
        (dst := 20) (src := 0) (width := 32) (count := 20) (by decide)
    have same := (frame _ _ (gap.field (4 * i.val) 4 (by omega))).trans
      (Sha.installFramed _ _ _ _ _ (apart.field (4 * i.val) 4 (by omega)))
    exact (congrArg (BitVec.truncate 32) same).trans (init.1 i)
  have gap : DisjointRead (ctx + 88) 8 (ctx + 20) 32 :=
    DisjointRead.atOffsets ctx (by decide)
  exact (frame.byte gap (hi.trans_le size.le)).trans
    (Sha.installed m (ctx + 20) (by omega) i hi)

end BtcLean.Impl.ISA.Core.Ripemd
