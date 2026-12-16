import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagMethod
import BtcLean.Impl.ISA.X86.ExecuteWireTagDone

/-!
  # The x86-64 method caller slots

  Checked claims:
  * The method saves BP and the allocated pointer around its live +1187 return address.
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

variable {sp : Word} {origin : Memory}

/-- The method's own frame lies below the fast encoder. -/
def putSP : Word := fastSP - 16

/-- The actual method entry reaches the four-byte store with SI unchanged,
preserving both higher callers, the saved BP and its incoming link. -/
theorem TagMethod.start (space : TxCopy.Buffers permissions body)
    (entry : TagMethod origin (hashAccess space.outputs.grant) method prior k) :
    let access := hashAccess space.outputs.grant
    ∃ t, CheckedTrace access k t ∧ FastLive origin access method prior t.mem ∧
      t.pc = btcdAMD64PutUint32Base + 20 ∧
      readLE t.mem (putSP + 0) 8 = fastSP + 192 ∧
      readLE t.mem (putSP + 8) 8 = btcdAMD64BinaryFastBase + 1187 ∧
      t.regs 4 = putSP ∧ t.regs 14 = 0x6000 ∧ t.fsBase = k.fsBase ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 3 = tagPtr ∧
      (t.regs 6).truncate 32 = method.toUInt32.toBitVec := by
  obtain ⟨sp, bp, thread, low, high⟩ := entry.caller
  have img := wireLoaded space entry.live.held.data.pool.putUint32
  obtain ⟨_, t, run, pos, top, _, gor, fs, lo, hi, ptr, val, mem⟩ :=
    wireTagPut (p := hashAccess space.outputs.grant) (sp := putSP) (r := k.regs)
      (f := k.flags) (fs := k.fsBase) img.1 img.2.1
      (wireWritable (wirePrior space) (by decide) (by decide))
      (sp.trans (by decide)) entry.order entry.slice.2.1
  rw [← entry.pc] at run
  have frame : Framed k.mem t.mem putSP 32 := by rw [mem]; exact putSaved_frame _ _ _
  refine ⟨t, run, ⟨entry.live.held.stack frame (by decide) (by decide),
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans entry.live.bp,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans entry.live.link⟩,
    pos, ?_, ?_, top, gor.trans thread, fs, lo.trans low, hi.trans high,
    ptr.trans entry.slice.1, val ▸ entry.value⟩
  · rw [mem, putSaved]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, bp]
  rw [mem, putSaved]
  simp (disch := decide) only [DisjointRead.read_field]
  exact entry.link

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
