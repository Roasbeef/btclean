import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.RV64.CoreEvalTokenCall
import BtcLean.Impl.ISA.RV64.GetOpVector

/-!
  # The record `TokenRead`

  The token and its payload are in the caller's locals.

  Checked claims:
  * Equal one-byte reads outside the ranges bound the changes.
  * A slice with these bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open CoreSha (saved)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell sp back ptr old : Word} {mine : List (Word × Nat)}
  {k n cap : Nat} {g : Nat → Word} {u : State} {post : State → Prop}
  {bytes prev : List UInt8}

/-- Equal one-byte reads outside the ranges bound the changes. -/
theorem changes_of_reads {rs : List (Word × Nat)}
    (same : ∀ x, Clear rs x 1 → readLE heap x 1 = readLE m x 1) : Changes rs m heap := by
  intro x gap
  have eq := same x fun r mem i lt => by
    obtain rfl : i = 0 := by omega
    simpa using gap r mem
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A slice with these bytes. -/
theorem slice_of_bytes {a : Word} {data : List UInt8} (small : data.length < 2 ^ 64)
    (each : ∀ i, ∀ lt : i < data.length, m (a + word i) = data[i].toBitVec) :
    ShaReply.argument m a (word data.length) = data := by
  refine List.ext_getElem (slice_length m a small) fun i lt lt' => ?_
  simp [ShaReply.argument, each i lt']

/-- The slots that the reader may change. -/
def tokenSlots : List (Word × Nat) :=
  [(18446744073709547408#64, 4208), (208#64, 8), (204#64, 4), (312#64, 24)]

/-- The token and its payload are in the caller's locals. -/
structure TokenRead (sp ptr new : Word) (cap : Nat) (bytes : List UInt8) (v : State) : Prop where
  /-- The result, the iterator and the opcode. -/
  result : ReadResult bytes ptr (readLE v.mem (sp + 208#64) 8) (readLE v.mem (sp + 204#64) 4)
    (v.regs 10)
  /-- The payload. -/
  payload : ByteVector v.mem (sp + 312#64) new cap (Output.payload bytes)

/-- The writable places of one call. -/
def tokenArea (sp : Word) : Area :=
  ⟨sp + 18446744073709551504#64, sp + 208#64, sp + 204#64⟩

/-- The registers that the reader restores at the end. It keeps the address
of the stack guard in S2. -/
def tokenRegs (u : State) : Nat → Word :=
  put u.regs 18 (GetOp.guardAddress coreRV64GetOpBase u.mem)

end BtcLean.Impl.ISA.RV64.CoreEval
