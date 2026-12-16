import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyFrame

/-!
  # The encoder writes and the edited transaction

  Checked claims:
  * The complete driver region, including the serializer's
    new allocation, preserves all signing data.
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

variable {len scripts sequences blanks : Nat}

/-- Every driver and serializer update ends before the input table. -/
theorem HashFrame.serializerLow (frame : HashFrame m heap 392) :
    Framed m heap 0x7000 (0x4070000 - 0x7000) := by
  intro a n gap
  exact frame a n (gap.storeField 0 _ (by decide))
    (gap.storeField (hashPtr.toNat - 0x7000) 392 (by decide))

/-- The full serializer frame preserves all four copied vectors
with their existing script, sequence and output edit counts. -/
theorem HashFrame.serializerArrays (frame : HashFrame m heap 392)
    (data : SigningData body i ptr len scripts sequences blanks m) :
    SigningData body i ptr len scripts sequences blanks heap := by
  have gap (x : Word) (k : Nat) (lo : 0x4100000 ≤ x.toNat)
      (hi : x.toNat + k ≤ 0x4a00000) :
      DisjointRead 0x7000 (0x4070000 - 0x7000) x k :=
    separate (by decide) (by omega) (.inl (le_trans (by decide) lo))
  have input := data.inputs.count
  have output := data.outputs.count
  refine ⟨data.inputs.after frame.serializerLow (gap _ _ (by decide) ?_) (gap _ _ (by decide) ?_),
    data.outputs.after frame.serializerLow (gap _ _ (by decide) ?_) (gap _ _ (by decide) ?_)⟩
  · change 0x4100000 + _ ≤ _
    omega
  · change 0x4300000 + _ ≤ _
    omega
  · change 0x4200000 + _ ≤ _
    omega
  change 0x4600000 + _ ≤ _
  omega

/-- The working header lies after the driver frame and below
all fresh storage. Its fields are unchanged. -/
theorem HashFrame.serializerHeader (frame : HashFrame m heap 392)
    (fields : SigningHeader body i method m (signingSP + 72)) :
    SigningHeader body i method heap (signingSP + 72) := by
  constructor
  all_goals rw [frame.read (by decide) (by decide) (by decide)]
  exacts [fields.version, fields.inputs, fields.length, fields.capacity,
    fields.outputs, fields.size, fields.room, fields.lock]

/-- The original 25-byte program or the shortened four-byte one
lies outside the complete serializer writes. -/
theorem HashFrame.serializerProgram (frame : HashFrame m heap 392)
    (store : ptr = if sig = hash then deletedPtr else 0x9000)
    (short : code.length ≤ 25)
    (bytes : ∀ j, ∀ hj : j < code.length, m (ptr + word j) = code[j].toBitVec)
    (j : Nat) (hj : j < code.length) :
    heap (ptr + word j) = code[j].toBitVec := by
  have lo : (signingSP + 48).toNat ≤ ptr.toNat := by rw [store]; split <;> decide
  have hi : ptr.toNat + 25 ≤ hashPtr.toNat := by rw [store]; split <;> decide
  have fits : hashPtr.toNat < 2 ^ 64 := hashPtr.isLt
  have pos : (ptr + word j).toNat = ptr.toNat + j := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have eq := frame.read (addr := ptr + word j) (len := 1) (by decide) (by omega) (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte, bytes j hj] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
