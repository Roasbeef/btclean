import BtcLean.Impl.ISA.X86.EvalHashConstructor

/-!
  # The x86-64 SHA constructor frame

  The repeated store and the pushed link are disjoint from each
  other and from the live caller data. In particular, the last
  context word is unaffected by the link.

  Checked claims:
  * The constructor sees thirteen zero words.
  * Bytes and reads outside the context and link are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.Btcd.RiscV (readByte)

variable {a : Word} {n : Nat}

private theorem frame (m : Memory) (sp : Word) :
    Framed m (zeroed m sp) (sp + 1488#64) 104 := by
  intro a n gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    exact congrArg (fun x : BitVec 8 => readLE m a n ||| (x.zeroExtend 64 <<< (8 * n)))
      (repeatWord_outside (gap n (by omega)))

/-- The constructor sees all thirteen context words zero. -/
theorem Constructor.zeros (call : Constructor p bias sp s t)
    (ctx : UserSpan p.writable (sp + 1488#64) 104) (i : Nat) (hi : i < 13) :
    readLE t.mem (sp + 1488#64 + word (8 * i)) 8 = 0 := by
  have below := (Payload.spareLink sp).field 1488 104 (by decide)
  have separate := below.field (8 * i) 8 (by omega)
  rw [call.state, word, separate.read_store]
  exact repeatWord_read _ _ ctx.1 hi

/-- Every read disjoint from the 104 context bytes and the pushed
link observes the memory from before the clear. -/
theorem Constructor.readAt (call : Constructor p bias sp s t)
    (below : DisjointRead (sp - 8) 8 a n) (away : DisjointRead (sp + 1488#64) 104 a n) :
    readLE t.mem a n = readLE s.mem a n := by
  rw [call.state, below.read_store]
  exact frame _ _ _ _ away

/-- A byte of a protected range still has its original value. -/
theorem Constructor.byte (call : Constructor p bias sp s t)
    (below : DisjointRead (sp - 8) 8 a n) (away : DisjointRead (sp + 1488#64) 104 a n)
    {i : Nat} (hi : i < n) : t.mem (a + word i) = s.mem (a + word i) := by
  have eq := call.readAt (below.field i 1 hi) (away.field i 1 hi)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Hash
