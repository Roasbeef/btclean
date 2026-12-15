import BtcLean.Impl.ISA.X86.ExecutePatternHeader
import BtcLean.Impl.ISA.X86.EngineWitnessPatternReply

/-!
  # The live signature header at the linked append

  Checked claims:
  * Every admitted scratch choice leads to the same measured header,
    with the original capacity and full signature length available.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

/-- The common append instruction receives the actual length, capacity
and selected marker, already written in the allocated byte region. -/
structure PatternHeader (signature : Script.Token) (g o : State) : Prop where
  /-- The executed writer starts at the runtime continuation. -/
  trace : CheckedTrace permissions g o
  /-- The actual memory and registers are those of the selected writer. -/
  state : HeaderAt g.regs g.fsBase patternAllocSP patternPtr (word signature.data.length)
    (word (Script.pushEncoding signature.data).length)
    (word (signatureHeader signature.data).length)
    (patternBytes g.mem patternPtr signature.data.length) o
  /-- The new bytes agree with the independent Script header. -/
  bytes : ∀ i (hi : i < (signatureHeader signature.data).length),
    o.mem (patternPtr + word i) = (signatureHeader signature.data)[i].toBitVec
  /-- The images and type descriptors remain available. -/
  code : PatternCode o.mem
  /-- The stores modify only the allocated header. -/
  frame : Framed g.mem o.mem patternPtr (signatureHeader signature.data).length

/-- The only new bytes are below the chosen capacity, and the checked
writer reloads the original two lengths from its caller's stack. -/
theorem PatternAllocation.header (request : PatternAllocation signature l k)
    (saved : PatternSaved signature j k) (images : PatternCode k.mem)
    (answer : BufferGrant patternAllocSP patternPtr (patternLink signature.data.length)
      scratch k g) : ∃ o, PatternHeader signature g o := by
  have keep := bufferExternal (by decide) (by decide) (by decide) answer.keeps
  have code := images.after keep
  have image := code.code 1 rfl
  have length := saved.source.2.2.2.2
  have fit : 0 + (signatureHeader signature.data).length ≤ (k.regs 1).toNat := by
    rw [(request.size length).1, signaturePush length, List.length_append]
    omega
  have write := answer.fresh.2.1.field 0 _ fit
  rw [BitVec.add_zero] at write
  have apart : DisjointRead patternPtr (signatureHeader signature.data).length
      patternAllocSP 120 := by
    have region : Span (bufferKeep patternAllocSP patternPtr) patternAllocSP 120 :=
      bufferCaller (by decide) (by decide) (by decide)
    simpa using (answer.fresh.apart region).storeField 0 _ fit
  obtain ⟨o, path, reached⟩ := patternHeader (bytes := signature.data) image.1 image.2.1
    write (readable (by decide)) apart
    (answer.caller.2.1.trans (by rw [request.stack.1])) answer.result answer.pc
    ((answer.keeps.read (bufferCaller (by decide) (by decide) (by decide))).trans
      (saved.length.trans saved.source.1))
    ((answer.keeps.read (bufferCaller (by decide) (by decide) (by decide))).trans
      (saved.cap.trans request.args.2.2)) length
  have mem := reached.2.2.2.2.2.2.2.2.2.2.2
  have frame : Framed g.mem o.mem patternPtr (signatureHeader signature.data).length := by
    rw [mem]
    exact patternBytes_frame _ _ length
  refine ⟨o, path, reached, ?_, code.after ?_, frame⟩
  · rw [mem]
    exact patternBytes_read _ _ length
  intro addr n span gap
  have region : Span (bufferKeep patternAllocSP patternPtr) addr n :=
    ⟨span.1, fun i hi => ⟨(span.2 i hi).1.trans_le (by decide),
      outside (b := 0x7000) (k := shaScratch patternAllocSP)
        (by decide) (by decide) span gap i hi⟩⟩
  apply frame
  simpa using (answer.fresh.apart region).storeField 0 _ fit

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
