import BtcLean.Impl.ISA.X86.ExecuteSerializerReceive
import BtcLean.Impl.ISA.X86.EngineWitnessSigningPoolMethods

/-!
  # The stack for the first buffer request

  Checked claims:
  * The stores up to the channel load stay within the encoder
    frame. The receive link lies immediately below it.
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

/-- The stack immediately before calling the channel helper. -/
def serializerSP : Word := encodeSP - 160

/-- The memory after setting up BP and saving all five arguments. -/
def serializerSaved (m : Memory) : Memory :=
  serializerArguments (serializerStartMem m serializerSP (encodeSP + 64))
    serializerSP (signingSP + 72) writerPtr hashPtr

/-- The stack just before reading the pool handle. -/
def serializerReady (m : Memory) : Memory :=
  serializerLocals (serializerSaved m) serializerSP

/-- The call to the nonblocking receive includes its three zero
words and its actual return link. -/
def receiveStack (m : Memory) : Memory :=
  serializerReceiveMem (serializerReady m) serializerSP

/-- The two stores do not affect reads outside the local stack. -/
theorem serializerStart_frame (m : Memory) :
    Framed m (serializerStartMem m serializerSP (encodeSP + 64)) serializerSP 200 := by
  intro a n gap
  erw [serializerStartMem, (gap.storeField 144 8 (by decide)).read_store,
    (gap.storeField 152 8 (by decide)).read_store]

/-- The saved arguments fit in their incoming slots. -/
theorem serializerSaved_frame (m : Memory) :
    Framed m (serializerSaved m) serializerSP 200 := by
  intro a n gap
  dsimp only [serializerSaved, serializerArguments]
  erw [(gap.storeField 176 8 (by decide)).read_store,
    (gap.storeField 184 8 (by decide)).read_store, (gap.storeField 196 4 (by decide)).read_store,
    (gap.storeField 192 4 (by decide)).read_store, (gap.storeField 168 8 (by decide)).read_store]
  exact serializerStart_frame _ _ _ gap

/-- The encoder locals stay below the caller's argument area. -/
theorem serializerReady_frame (m : Memory) :
    Framed m (serializerReady m) serializerSP 200 := by
  intro a n gap
  erw [serializerReady, serializerLocals, clearPair,
    (gap.storeField 72 8 (by decide)).read_store, (gap.storeField 64 8 (by decide)).read_store,
    (gap.storeField 63 1 (by decide)).read_store]
  exact serializerSaved_frame _ _ _ gap

/-- The nested link is the only write outside those 200 bytes.
The entire interval lies below the hash driver's saved BP. -/
theorem receiveStack_frame (m : Memory) :
    Framed m (receiveStack m) (serializerSP - 8) 208 := by
  intro a n gap
  erw [receiveStack, serializerReceiveMem, clearPair,
    (gap.storeField 0 8 (by decide)).read_store, (gap.storeField 144 8 (by decide)).read_store,
    (gap.storeField 136 8 (by decide)).read_store, (gap.storeField 128 8 (by decide)).read_store]
  exact serializerReady_frame _ _ _ (gap.storeField 8 200 (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
