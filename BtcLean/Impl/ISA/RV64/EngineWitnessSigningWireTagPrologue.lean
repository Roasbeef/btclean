import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagMethod
import BtcLean.Impl.ISA.RV64.ExecuteWireTagDone

/-!
  # The guarded RV64 method prologue

  Checked claims:
  * Both link words and the original argument remain available before the byte stores.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The method allocates the link word below the fast encoder. -/
def putSP : Word := fastSP - 8

/-- The guarded saves straddle the prior return link. Both the
allocated pointer and original value enter the checked writing block. -/
theorem TagMethod.start (call : TagMethod baseMem method prior k) :
    ∃ t, CheckedTrace permissions k t ∧ FastLive baseMem method prior t.mem ∧
      readLE t.mem (putSP + 0) 8 = btcdRV64BinaryFastBase + 1288 ∧
      t.pc = btcdRV64PutUint32Base + 58 ∧ t.regs 2 = putSP ∧ t.regs 27 = 0x6000 ∧
      t.regs 11 = tagPtr ∧ (t.regs 14).truncate 32 = method.toUInt32.toBitVec := by
  have code := call.live.held.ready.pool.putUint32
  obtain ⟨top, gor⟩ := call.caller
  obtain ⟨t, path, pc, sp, thread, ptr, value, mem⟩ :=
    wireTagPut (sp := putSP) code.1 code.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [gor]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [gor, top, call.live.held.ready.guard]; decide)
      call.order call.slice.2.1
  rw [← call.pc] at path
  have frame : Framed k.mem t.mem putSP 32 := mem.symm ▸ putSaved_frame _ _
  refine ⟨t, path, ⟨call.live.held.stack frame (by decide) (by decide) ?_, ?_⟩,
    ?_, pc, sp, thread.trans gor, ptr.trans call.slice.1, ?_⟩
  · exact frame _ _ (separate (by decide) (by decide) (by decide))
  · change readLE t.mem (putSP + 8) 8 = _
    rw [mem, putSaved]
    simp (disch := decide) only [DisjointRead.read_field]
    exact call.live.link
  · rw [mem, putSaved]
    simp (disch := decide) only [DisjointRead.read_field, readLE_store64, call.link]
  rw [value, call.value]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
