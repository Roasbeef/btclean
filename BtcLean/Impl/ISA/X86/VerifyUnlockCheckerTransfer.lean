import BtcLean.Impl.ISA.X86.EvalCheckerSigTransfer
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerSetup

/-!
  # The x86-64 checker's nonempty signature copy

  One byte goes through a direct load and store. Every longer item
  uses the linked PLT stub and its resolved memmove response.

  Checked claims:
  * Both paths retain the vector header and caller data.
  * The singleton branch copies the byte from the original payload.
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

/-- Both transfer branches reach the endpoint update with the complete
signature in the fresh buffer and the original registers intact. -/
structure SignatureTransfer (signature key : List UInt8) (ptr address array : Word)
    (setup s : State) : Prop where
  /-- The direct branch or the checked bulk call and its return executed. -/
  path : (signature.length = 1 ∧ CheckedTrace permissions setup s) ∨
    (1 < signature.length ∧ ∃ stub back, CheckedTrace permissions setup stub ∧
      Memmove.Via permissions (survivors signature key ptr address array) respond move
        (coreAMD64CheckECDSASignatureBase + 296) (checkerSP - 8) ptr (payload 4)
        signature.length stub back ∧ CheckedTrace permissions back s)
  /-- The next block publishes the copied endpoint. -/
  pc : s.pc = coreAMD64CheckECDSASignatureBase + 299
  /-- Only a possible link push and a copy outside the live set intervened. -/
  frame : ∃ m, Scan.Framed setup.mem m (checkerSP - 8) 8 ∧
    Keeps (survivors signature key ptr address array) m s.mem
  /-- RDI returns to the base of the freshly filled allocation. -/
  dst : s.regs 7 = payload 4
  /-- The stack, checker, endpoint, mode and public key pointers survive. -/
  saved : ∀ j, j ∈ [3, 4, 5, 12, 13, 14, 15] → s.regs j = setup.regs j
  /-- TLS and DF are ready for the following linked call. -/
  tls : s.fsBase = setup.fsBase ∧ s.directionFlag = false
  /-- The copy includes the original trailing method byte. -/
  bytes : ∀ i, ∀ hi : i < signature.length, s.mem (payload 4 + word i) = signature[i].toBitVec

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The transfer retains the complete source and the local copy header
across its optional call and the write to the fresh region. -/
theorem SignatureTransfer.retains (h : SignatureTransfer signature key ptr address array setup s)
    (ready : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CheckerData hash signature key array ptr address s.mem ∧
    Core.Output.Header s.mem (checkerSP + 16) (payload 4) (payload 4)
      (payload 4 + word signature.length) ∧
    ∀ i, i < 65 → s.mem (checkerSP + 80 + word i) = z.mem (checkerSP + 80 + word i) := by
  obtain ⟨before, frame, keep⟩ := h.frame
  have child : Scan.Framed setup.mem before findScratch 288 :=
    fun a n away => frame a n (away.storeField 56 8 (by decide))
  refine ⟨(ready.memory.child child size bound).survives keep size bound,
    ready.header.after ?_, ?_⟩
  · intro i hi
    have safe : DisjointRead (checkerSP - 8) 8 (checkerSP + 16) 24 :=
      separate (by decide) (by decide) (by decide)
    exact (keep.read ((survivorSpan (held (a := checkerSP + 16) (n := 24)
      (by decide))).field i 8 hi)).trans (frame _ _ (safe.field i 8 hi))
  intro i hi
  have safe : DisjointRead (checkerSP - 8) 8 (checkerSP + 80) 65 :=
    separate (by decide) (by decide) (by decide)
  exact (keep _ ((survivorSpan (held (a := checkerSP + 80) (n := 65) (by decide))).2 i hi)).trans
    ((frame.byte safe hi).trans (ready.localKey i hi))

/-- The direct byte path loads and stores the sole signature byte and
needs no memmove reply. -/
theorem SignatureSetup.byte (h : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (one : signature.length = 1) :
    ∃ s, SignatureTransfer signature key ptr address array setup s := by
  obtain ⟨dst, src, n, _⟩ := h.transfer
  rw [one] at n
  have alloc := h.memory.stack.storage.2.1.fresh (ptr := ptr) (bytes := signature) (by simp)
  have read : UserSpan permissions.readable (setup.regs 6) 1 := by
    rw [src, ← one]
    exact alloc.1.2.1
  have write : UserSpan permissions.writable (setup.regs 7) 1 := by
    rw [dst, ← one]
    exact h.space.2.1
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, t, path, pc, fs, mem, buf, saved⟩ := signatureByte (f := setup.flags)
    (fs := setup.fsBase) (h.memory.source.checker size).2.2.2 ex n read write
  rw [← h.pc] at path
  have step : CheckedTrace permissions setup t := path
  rw [dst, src] at mem
  refine ⟨t, .inl ⟨one, step⟩, pc, ⟨setup.mem, fun _ _ _ => rfl, ?_⟩, buf.trans dst,
    saved, ⟨fs, step.direction.trans h.regs.2.2.2⟩, ?_⟩
  · intro a held
    rw [mem]
    apply ite_eq_right
    intro hit
    have fresh := h.space.1.2.2.2 _ (hit.trans_le one.ge)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at fresh
    exact fresh held
  intro i hi
  have zero : i = 0 := by omega
  subst i
  rw [mem]
  simpa [storeLE, word, Btcd.RiscV.readByte, BitVec.zeroExtend, BitVec.truncate] using
    h.memory.stack.storage.1.head.2 0 hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
