import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyCall

/-!
  # The serializer caller footprint

  Checked claims:
  * The receive call, both services and the body call affect
    only the reserved stack and the fresh eight bytes.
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

/-- The encoder may change its argument slots, local frame, nested
scratch and its eight-byte allocation, leaving the writer intact. -/
def SerializerFrame (m heap : Memory) : Prop :=
  ∀ addr n, DisjointRead 0x7000 (shaScratch encodeSP + 40) addr n →
    DisjointRead buffer 8 addr n → readLE heap addr n = readLE m addr n

/-- The three successive encoder phases and their exact writes
fit this footprint, including both independent scratch choices. -/
theorem BodyCall.frame (call : BodyCall b t) (scratch : ScratchAt method k b)
    (ask : ReceiveAt method y k) : SerializerFrame y.mem t.mem := by
  intro addr n stack gap
  rw [call.mem, serializerStack_frame _ _ _ (stack.storeField (shaScratch poolSP) 160 (by decide)),
    scratch.frame _ _ (stack.storeField 0 _ (by decide)) gap]
  exact ask.call.frame _ _ (stack.storeField (shaScratch poolSP) 208 (by decide))

/-- All caller reads between the last argument and the start of the
fresh allocation remain valid. -/
theorem SerializerFrame.read (held : SerializerFrame m heap) {addr : Word} {n : Nat}
    (lo : (encodeSP + 40).toNat ≤ addr.toNat)
    (hi : addr.toNat + n ≤ buffer.toNat) : readLE heap addr n = readLE m addr n := by
  have start : (0x7000 : Word).toNat + (shaScratch encodeSP + 40) =
      (encodeSP + 40).toNat := by decide
  have endPtr := buffer.isLt
  exact held _ _ (separate (by decide) (by omega) (.inl (by omega)))
    (separate (by decide) (by omega) (.inr hi))

/-- The driver, callback and encoder writes compose into a single
bound ending at the last scratch byte. -/
theorem SerializerFrame.total (held : SerializerFrame m heap) (earlier : HashFrame x.mem m 160) :
    HashFrame x.mem heap 392 := by
  intro addr n stack objects
  exact (held _ _ (stack.storeField 0 _ (by decide))
    (objects.storeField 384 8 le_rfl)).trans (earlier _ _ stack
      (objects.storeField 0 160 (by decide)))

/-- The initial chaining words, empty block, count and mode come
from the actual state at encoder entry. -/
theorem SerializerFrame.digest (held : SerializerFrame m heap) (init : HashInitial m hashPtr) :
    HashInitial heap hashPtr := by
  have bound : hashPtr.toNat + 120 ≤ buffer.toNat := by decide
  have fits : hashPtr.toNat + 120 ≤ 2 ^ 64 := by decide
  have stack : (encodeSP + 40).toNat ≤ hashPtr.toNat := by decide
  have agree (off k : Nat) (fit : off + k ≤ 120) :
      readLE heap (hashPtr + word off) k = readLE m (hashPtr + word off) k := by
    have pos : (hashPtr + word off).toNat = hashPtr.toNat + off := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    exact held.read (by omega) (by omega)
  constructor
  · intro j
    rw [agree _ _ (by omega)]
    exact init.1 j
  intro j lo hi
  have eq := agree j 1 hi
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte, init.2 j lo hi] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
