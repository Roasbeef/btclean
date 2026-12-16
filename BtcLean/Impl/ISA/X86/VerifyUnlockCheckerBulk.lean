import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerTransfer

/-!
  # Bulk copies of checked x86-64 signatures

  From +281 a count greater than one selects memmove. The linked
  jump stub reads the original slot. The service copies the source
  bytes and returns through the pushed +296 link.

  Checked claims:
  * Every bounded longer signature reaches +299 after memmove.
  * The endpoint, local public key and input vectors stay live.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every longer signature copies through the linked memmove import
with the exact byte count and a fresh destination. -/
theorem SignatureSetup.bulk (h : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (long : 1 < signature.length) (bound : signature.length ≤ 520) :
    ∃ s, SignatureTransfer signature key ptr address array setup s := by
  obtain ⟨dst, src, n, _⟩ := h.transfer
  have code := (h.memory.source.checker size).2.2.2
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, stub, path, pc, fs, mem, top, len, source, dest, saved⟩ :=
    signatureMove (f := setup.flags) (fs := setup.fsBase) code ex n long bound
      (by rw [h.regs.1]; exact writable (by decide) (by decide))
  rw [← h.pc] at path
  have first : CheckedTrace permissions setup stub := path
  rw [src] at source
  rw [dst] at dest
  rw [h.regs.1] at top mem
  have frame : Scan.Framed setup.mem stub.mem (checkerSP - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have child : Scan.Framed setup.mem stub.mem findScratch 288 :=
    fun a k away => frame a k (away.storeField 56 8 (by decide))
  have data := h.memory.child child size bound
  have link : readLE stub.mem (stub.regs 4) 8 = coreAMD64CheckECDSASignatureBase + 296 := by
    rw [top, mem, Scan.read_eight]
  let keep := survivors signature key ptr address array
  have owned := data.stack.storage.2.1
  have old := owned.fresh (ptr := ptr) (bytes := signature) (by simp)
  have original : Span keep ptr signature.length :=
    (owned.span (ptr := ptr) (bytes := signature) (by simp)).mono
      fun _ hx => .inl (hx.imp_left Or.inl)
  obtain ⟨back, via, moved⟩ :=
    Memmove.invoke (r := stub.regs) (f := stub.flags) (fs := stub.fsBase)
      (data.source.memmove size) (library keep) (by rw [top]; decide)
      (by rw [top]; exact readable (by decide))
      (by rw [top]; exact survivorSpan (held (by decide))) (by rw [link]; decide)
      len long bound (by rw [source]; exact old.1.2.1) (by rw [source]; exact original)
      (by rw [dest]; exact h.space.2.1) (by rw [dest]; exact h.space.1.2.2)
  have same : (⟨0 + coreAMD64MemmovePLTBase, stub.regs, stub.flags, stub.mem, stub.fsBase⟩ :
      State) = stub := by rw [← show stub.pc = 0 + coreAMD64MemmovePLTBase from pc]
  rw [same, link, top, source, dest] at via
  rw [same] at moved
  obtain ⟨abi, val, bytes⟩ := moved
  have returned := abi.1.trans link
  have loaded := abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel)))
    (Eval.preserve first code ex)
  obtain ⟨_, t, step, site, tls, unchanged, buf, kept⟩ :=
    signatureMoved (r := back.regs) (f := back.flags) (fs := back.fsBase) loaded ex
  rw [← returned] at step
  have last : CheckedTrace permissions back t := step
  refine ⟨t, .inr ⟨long, stub, back, first, via, last⟩, site, ⟨stub.mem, frame, ?_⟩,
    buf.trans (val.trans dest), ?_, ⟨tls.trans (abi.2.2.1.trans fs),
      last.direction.trans (afterMove via)⟩, ?_⟩
  · rw [unchanged]
    exact abi.2.2.2.2
  · intro j hj
    rw [kept j hj]
    by_cases rsp : j = 4
    · rw [rsp, abi.2.1, top, BitVec.sub_add_cancel, h.regs.1]
    have inSet : j ∈ [3, 5, 12, 13, 14, 15] := by simp at hj ⊢; omega
    exact (abi.2.2.2.1 j inSet).trans (saved j inSet)
  intro i hi
  rw [unchanged]
  rw [dest, source] at bytes
  exact (bytes i hi).trans (data.stack.storage.1.head.2 i hi)

/-- Every represented nonempty signature uses exactly one of the
direct or resolved copy paths. -/
theorem SignatureSetup.copy (h : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ s, SignatureTransfer signature key ptr address array setup s := by
  have pos : 0 < signature.length := h.memory.stack.storage.2.1.1
  by_cases one : signature.length = 1
  · exact h.byte size one
  exact h.bulk size (by omega) bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
