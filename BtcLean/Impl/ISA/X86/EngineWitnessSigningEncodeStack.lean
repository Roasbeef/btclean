import BtcLean.Impl.ISA.X86.EngineWitnessSigningCallback
import BtcLean.Impl.ISA.X86.ExecuteSigningEncodeCall

/-!
  # The callback stack at the serializer

  Checked claims:
  * The five writes fit the callback stack, keeping both saved
    links, the actual captured method and the two writer words.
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

open BtcLean.Impl.Btcd.RiscV (readLE_store32)

/-- The BtcEncode entry stack lies below the callback's saved BP,
56 local bytes and the new pushed link. -/
def encodeSP : Word := driverSP - 72

/-- The callback spills both arguments in the driver's stack slots. -/
def callbackSpills (m : Memory) : Memory :=
  encodeSpills m encodeSP (driverSP + 104) writerPtr hashPtr

/-- The four-byte method and the new link complete the frame. -/
def callbackStack (m : Memory) (method : UInt8) : Memory :=
  encodeCallMemory (callbackSpills m) encodeSP method.toUInt32.toBitVec

/-- Only three words of the allocated callback stack can change
before the closure fields are read. -/
theorem callbackSpills_frame (m : Memory) :
    Framed m (callbackSpills m) encodeSP 96 := by
  intro a n gap
  erw [callbackSpills, encodeSpills, (gap.storeField 80 8 (by decide)).read_store,
    (gap.storeField 88 8 (by decide)).read_store, (gap.storeField 64 8 (by decide)).read_store]

/-- Including both later writes still leaves every other byte intact. -/
theorem callbackStack_frame (m : Memory) (method : UInt8) :
    Framed m (callbackStack m method) encodeSP 96 := by
  intro a n gap
  erw [callbackStack, encodeCallMemory, (gap.storeField 0 8 (by decide)).read_store,
    (gap.storeField 56 4 (by decide)).read_store]
  exact callbackSpills_frame m _ _ gap

/-- The link slot, hash type, BP, original link and writer slots
are all readable in the reached frame. -/
theorem callbackStack_words (m : Memory) (method : UInt8) :
    let out := callbackStack m method
    readLE out encodeSP 8 = btcdAMD64CalcSignatureHashFuncBase + 60 ∧
    (readLE out (encodeSP + 56) 4).truncate 32 = method.toUInt32.toBitVec ∧
    readLE out (encodeSP + 64) 8 = driverSP + 104 ∧
    readLE out driverSP 8 = readLE m driverSP 8 ∧
    readLE out (encodeSP + 80) 8 = writerPtr ∧
    readLE out (encodeSP + 88) 8 = hashPtr := by
  dsimp only [callbackStack, encodeCallMemory, callbackSpills, encodeSpills]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, readLE_store64, readLE_store32]
  simp

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
