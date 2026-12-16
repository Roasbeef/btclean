import BtcLean.Impl.ISA.X86.EngineWitnessSigningWirePrefix

/-!
  # The measured script supplied to the x86-64 writer

  Checked claims:
  * The payload and capacity come from the indexed row, including an absent script.
  * The entire source precedes the digest object and avoids the private stack.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

variable {src cap : Word}

/-- The actual payload, the active prefix of the source and its
read bounds. A nil slice requires no readable byte. -/
structure PayloadSlice (m : Memory) (src cap : Word) (payload : List UInt8) : Prop where
  /-- The measured length and address recover exactly these bytes. -/
  bytes : ShaReply.argument m src (word payload.length) = payload
  /-- The measured length does not exceed the slice capacity. -/
  size : payload.length ≤ cap.toNat
  /-- A nonempty payload lies above the active stack. -/
  above : payload.length = 0 ∨ 0x9000 ≤ src.toNat
  /-- The entire source lies below the digest. -/
  below : src.toNat + payload.length ≤ hashPtr.toNat

/-- The length passed in a word is the actual length of this slice. -/
theorem PayloadSlice.len (slice : PayloadSlice m src cap payload) :
    (word payload.length).toNat = payload.length :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt slice.size cap.isLt)

/-- The selected row has a measured pointer and capacity 25. The other
rows have a nil header with a genuine zero-length payload. -/
theorem InputHeld.sourceSlice (held : InputHeld tx i hash sig method ptr q n m) :
    PayloadSlice m (inputProgram i n method ptr) (inputCapacity i n method)
      held.item.scriptSig.code.val := by
  have active := held.ctx.indexed held.active
  have actual := active.fields.2.2.2.1
  rw [active.header.1, active.fields.2.2.1] at actual
  have small := held.scriptBound
  have empty (ne : TxCopy.position i n method.toUInt32 ≠ i) :
      held.item.scriptSig.code.val.length = 0 := by
    have eq : word held.item.scriptSig.code.val.length = 0 := by
      exact active.fields.2.2.1.symm.trans (active.header.2.1.trans (ite_eq_right ne))
    have bound : held.item.scriptSig.code.val.length < 2 ^ 64 := lt_of_le_of_lt small (by decide)
    exact (Nat.mod_eq_of_lt bound).symm.trans ((congrArg BitVec.toNat eq).trans rfl)
  refine ⟨actual, ?_, ?_, ?_⟩
  · unfold inputCapacity
    split
    · exact small
    exact (empty (by assumption)).le
  · unfold inputProgram
    split
    · right
      rw [held.ctx.data.address]
      split <;> decide
    left; exact empty (by assumption)
  unfold inputProgram
  split
  · apply le_trans (Nat.add_le_add_left small _)
    rw [held.ctx.data.address]
    split <;> decide
  exact le_trans (Nat.add_le_add_left small _) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
