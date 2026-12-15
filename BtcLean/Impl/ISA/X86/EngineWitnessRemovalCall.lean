import BtcLean.Impl.ISA.X86.EngineWitnessLegacyInputs
import BtcLean.Impl.ISA.X86.EngineWitnessLegacyLayout
import BtcLean.Impl.ISA.X86.ExecuteRemovalInvoke

/-!
  # The removal call from the x86-64 legacy verifier

  Checked claims:
  * The installed base method checks its guard and calls the actual
    removeSignature entry on the same stack.
  * The saved embedded receiver and four return addresses survive
    together with all seven mapped helper images.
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

variable {x j : State}

/-- The link sits below the 152-byte local area and the saved BP. -/
def removalSP : Word := methodSP - 168

/-- The base method reached removeSignature with its original
receiver saved for the next call and all return links intact. -/
structure RemovalEntry (r x j : State) : Prop where
  /-- The checked caller supplied the two slice headers. -/
  call : RemovalInvocation permissions removalSP x j
  /-- R14, FS and the zero vector still belong to the same caller. -/
  thread : j.regs 14 = 0x6000 ∧ j.fsBase = r.fsBase ∧ j.regs 46 = 0 ∧ j.regs 47 = 0
  /-- The original goroutine guard remains readable. -/
  guard : readLE j.mem (0x6000 + 16) 8 = 0x7000
  /-- The new link returns to the legacy base verifier. -/
  link : readLE j.mem removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 69
  /-- The callee saved the previous BP before loading the two slices. -/
  bp : readLE j.mem (removalSP + 160) 8 = methodSP + 24
  /-- The receiver was saved above the wrapper's return address. -/
  arg : readLE j.mem (removalSP + 176) 8 = r.regs 0 + 8
  /-- The base method retains the +61 link. -/
  wrapper : readLE j.mem methodSP 8 = btcdAMD64SigVerifierVerifyBase + 61
  /-- The wrapper retains the caller's BP. -/
  saved : readLE j.mem (methodSP + 24) 8 = r.regs 5
  /-- The wrapper still returns to CHECKSIG. -/
  handler : readLE j.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2331
  /-- CHECKSIG still returns to the dispatcher. -/
  dispatch : readLE j.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543
  /-- The linked helper bytes are executable in this reached memory. -/
  code : ∀ {addr : Word} {bytes : Array (BitVec 8)} (index : Nat),
    legacyImages[index]? = some (.image addr bytes) →
    Loaded live old j.mem addr bytes (UserSpan permissions.executable addr bytes.size)

/-- The same measured method frame admits the next call, preserving
the return words even between the two prologue stores. -/
theorem LegacyMethod.removal (step : LegacyMethod r x)
    (start : SigVerifierCall q r)
    (images : Segment.Installed m legacyImages)
    (kept : Core.Heap.Preserved live old 296 m x.mem) :
    ∃ j, RemovalEntry r x j := by
  obtain ⟨sp, bp, g, seg, lo, hi⟩ := step.stack
  obtain ⟨j, call⟩ := invokeRemoval (sp := removalSP) step.code.1 step.code.2.1
    (writable (by decide) (by decide))
    (by rw [g]; exact readable (by decide))
    (by rw [g, step.guard]; decide) step.pc sp
    (by rw [step.receiver, start.2.1]; exact readable (by decide))
    (by rw [step.receiver, start.2.1]; exact separate (by decide) (by decide) (by decide))
  obtain ⟨_, _, thread, tls, zero, upper⟩ := call.stack
  have frame := call.frame
  refine ⟨j, call, ⟨thread.trans g, tls.trans seg, zero.trans lo, upper.trans hi⟩,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans step.guard,
    ?_, ?_, ?_, ?_,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans step.saved,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans step.handler,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans step.dispatch, ?_⟩
  · rw [call.mem, readLE_store64]
  · rw [call.mem, removalSaved]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [DisjointRead.read_store, readLE_store64, bp]
  · rw [call.mem, removalSaved]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [DisjointRead.read_store, readLE_store64, step.receiver]
  · rw [call.mem, removalSaved]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [DisjointRead.read_store, step.link]
  intro addr bytes index atIndex
  exact (legacyCode images index atIndex).after (kept.trans
    (fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
