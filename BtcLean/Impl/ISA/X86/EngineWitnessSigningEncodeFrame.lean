import BtcLean.Impl.ISA.X86.EngineWitnessSigningEncodeCall

/-!
  # The serializer's frame and input interface

  Checked claims:
  * The caller stack and driver table are disjoint. The live
    receiver, return words and method survive the call.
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


/-- The encoder entry retains the memory above its two incoming slots. -/
theorem EncodeCall.push (call : EncodeCall method c y) : WriterFrame c.mem y.mem := by
  intro a n stack _
  rw [call.mem]
  exact callbackStack_frame _ _ _ _ (stack.storeField (shaScratch encodeSP) 96 (by decide))

/-- The five stack writes fit within the earlier driver footprint. -/
theorem EncodeCall.frame (call : EncodeCall method c y)
    (atCall : SigningCallback tx i hash sig method x e c) :
    HashFrame x.mem y.mem 160 := by
  intro a n stack gap
  exact (call.push.widen a n stack gap).trans (atCall.frame a n stack gap)

/-- The live BX and CX contain the same table and digest as the
two saved words, with their actual method and initialized state. -/
theorem EncodeCall.writer (call : EncodeCall method c y)
    (atCall : SigningCallback tx i hash sig method x e c) :
    HashInitial y.mem (y.regs 1) ∧
    readLE y.mem (y.regs 3) 8 = btcdAMD64WriterTypeBase ∧
    readLE y.mem (y.regs 3 + 8) 8 = btcdAMD64ShaDigestPointerTypeBase ∧
    readLE y.mem (y.regs 3 + 16) 8 = 0 ∧
    readLE y.mem (y.regs 3 + 24) 8 = btcdAMD64ShaWriteBase := by
  have before := atCall.initial
  have table := atCall.table
  rw [atCall.call.args.2] at before
  rw [atCall.call.args.1] at table
  rw [call.args.2.2.1, call.args.2.1]
  refine ⟨call.push.digest before, ?_⟩
  rw [call.mem]
  have same := callbackStack_frame
  unfold Framed at same
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [same]
  exact table

/-- Both caller links and the four-byte method survive in the real
frame along with the saved writer and the prior BP. -/
theorem EncodeCall.slots (call : EncodeCall method c y)
    (atCall : SigningCallback tx i hash sig method x e c) :
    readLE y.mem encodeSP 8 = btcdAMD64CalcSignatureHashFuncBase + 60 ∧
    (readLE y.mem (encodeSP + 56) 4).truncate 32 = method.toUInt32.toBitVec ∧
    readLE y.mem (encodeSP + 64) 8 = driverSP + 104 ∧
    readLE y.mem driverSP 8 = btcdAMD64DoubleHashRawBase + 165 ∧
    readLE y.mem (encodeSP + 80) 8 = y.regs 3 ∧
    readLE y.mem (encodeSP + 88) 8 = y.regs 1 := by
  rw [call.mem, call.args.2.1, call.args.2.2.1]
  obtain ⟨link, tag, bp, saved, args⟩ := callbackStack_words c.mem method
  exact ⟨link, tag, bp, saved.trans atCall.links.1, args⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
