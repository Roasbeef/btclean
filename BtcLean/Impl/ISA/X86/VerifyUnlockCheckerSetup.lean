import BtcLean.Impl.ISA.X86.EvalCheckerSigHeader
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerRequest

/-!
  # The signature vector at the x86-64 copy branch

  The caller resuming at +229 reloads the old vector and saved
  count, installs the empty local vector and sets both pointers.

  Checked claims:
  * The new vector has zero length and exactly the measured capacity.
  * Both source vectors and the local key survive through +281.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

/-- The three stores install an empty local signature vector and
modify only its header. -/
theorem signatureFields (m : Memory) (n : Nat) :
    let out := signatureSlots m checkerSP (payload 4) n
    Core.Output.Header out (checkerSP + 16) (payload 4) (payload 4) (payload 4 + word n) ∧
    Scan.Framed m out checkerSP 40 := by
  refine ⟨?_, ?_⟩
  · change readLE _ (checkerSP + 16) 8 = _ ∧
      readLE _ (checkerSP + 24) 8 = _ ∧ readLE _ (checkerSP + 32) 8 = _
    simp (disch := first | apply separate <;> decide | fail) only
      [signatureSlots, DisjointRead.read_store, Scan.read_eight, and_self]
  unfold signatureSlots
  iterate 3 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker at +281 has a protected source and a distinct
writable destination of the exact same byte count. -/
structure SignatureSetup (hash signature key : List UInt8) (ptr address array : Word)
    (z alloc setup : State) : Prop where
  /-- The first block runs from the allocator's return. -/
  path : CheckedTrace permissions alloc setup
  /-- Only the vector header and nearby temporary slots have changed. -/
  writes : Scan.Framed alloc.mem setup.mem checkerSP 40
  /-- The checker next selects the byte or memmove path. -/
  pc : setup.pc = coreAMD64CheckECDSASignatureBase + 281
  /-- The stack and TLS pointers are unchanged and DF is clear. -/
  regs : setup.regs 4 = checkerSP ∧ setup.regs 5 = checkerSP + 208 ∧
    setup.fsBase = 0x6000 ∧ setup.directionFlag = false
  /-- The checker, script, mode and local key remain live. -/
  args : setup.regs 3 = 0x4800 ∧ setup.regs 14 = scriptCode ∧
    setup.regs 13 = 0 ∧ setup.regs 15 = checkerSP + 80
  /-- RDI, RSI and RDX describe the exact transfer and R12 its end. -/
  transfer : setup.regs 7 = payload 4 ∧ setup.regs 6 = ptr ∧
    setup.regs 2 = word signature.length ∧ setup.regs 12 = payload 4 + word signature.length
  /-- The local copy of the public key still contains every original byte. -/
  localKey : ∀ i, i < 65 → setup.mem (checkerSP + 80 + word i) =
    z.mem (checkerSP + 80 + word i)
  /-- The caller has just created an empty vector with the measured capacity. -/
  header : Core.Output.Header setup.mem (checkerSP + 16) (payload 4) (payload 4)
    (payload 4 + word signature.length)
  /-- The destination remains fresh relative to the protected inputs. -/
  space : StackCopy.DataAllocation (survivors signature key ptr address array)
    permissions (payload 4) signature.length
  /-- The two source vectors and script are still represented. -/
  memory : CheckerData hash signature key array ptr address setup.mem

/-- Resuming the checked allocation initializes the destination from
the measured length and reloads the original source pointers. -/
theorem SignatureAllocated.prepare
    (h : SignatureAllocated hash signature key ptr address array z request alloc)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ setup, SignatureSetup hash signature key ptr address array z alloc setup := by
  obtain ⟨pc, buf, df, fs, top, bp⟩ := h.returned
  obtain ⟨vec, obj, script, version, keyAt⟩ := h.args
  have read : UserSpan permissions.readable (alloc.regs 12) 16 := by
    rw [vec]
    have access : UserSpan permissions.readable array 96 := h.memory.stack.storage.2.2.1.2.1
    simpa using access.field 0 16 (by decide)
  have old := h.memory.stack.storage.1.head.1
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, u, path, next, seg, mem, dst, src, n, stop, rsp, rbp, bx, ver, code, localKey⟩ :=
    Eval.Checker.signatureHeader (f := alloc.flags) (fs := alloc.fsBase) (src := ptr)
      (h.memory.source.checker size).2.2.2 ex bp (by decide) buf read
      (by rw [vec]; exact old.1) (by rw [vec]; exact old.2.1) h.len (readable (by decide))
      (writable (by decide) (by decide))
  rw [← pc] at path
  have step : CheckedTrace permissions alloc u := path
  obtain ⟨header, frame⟩ := signatureFields alloc.mem signature.length
  rw [← mem] at header frame
  have child : Scan.Framed alloc.mem u.mem findScratch 288 :=
    fun a k away => frame a k (away.storeField 64 40 (by decide))
  refine ⟨u, step, frame, next, ⟨rsp.trans top, rbp, seg.trans fs, step.direction.trans df⟩,
    ⟨bx.trans obj, code.trans script, ver.trans version, localKey.trans keyAt⟩,
    ⟨dst, src, n, stop⟩, ?_, header, h.space, h.memory.child child size bound⟩
  intro i hi
  exact (frame.byte (a := checkerSP + 80) (separate (by decide) (by decide) (by decide)) hi).trans
    (h.frame.byte (a := checkerSP + 80) (separate (by decide) (by decide) (by decide)) hi)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
