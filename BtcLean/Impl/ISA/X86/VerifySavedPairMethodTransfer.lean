import BtcLean.Impl.ISA.X86.VerifySavedPairMethodAllocate
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerTransfer

/-!
  # The flagged signature copy preserves the P2SH backup

  The caller reserves the backup above the two active payloads.
  The checker allocates its signature copy in the fifth slot. For a
  bulk copy we follow the import stub to the concrete service so the
  write bound also covers the saved stack.

  Checked claims:
  * Both copy paths put all the signature bytes in the new buffer.
  * The outer checker and every byte in the backup interval survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.EvalImages
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {s z alloc setup : State}

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (storeLE)

/-- Every byte in the caller or the saved pair lies outside the
checker's fifth payload slot, even for a 520-byte signature. -/
theorem reserved.awayFromSignature {x : Word} (inside : reserved x) :
    520 ≤ (x - Core.SequencePool.payload 4).toNat := by
  by_contra! hit
  have bounds := Core.SequencePool.region (pointer := Core.SequencePool.payload 4)
    (n := 520) (by decide) hit
  rcases inside with old | saved
  · exact (not_le_of_gt (lt_of_lt_of_le (lower _ old) (by decide))) bounds.1
  have lo := (Core.SequencePool.region (pointer := vector) (n := 4096) (by decide) saved).1
  exact (not_le_of_gt (lt_of_lt_of_le bounds.2 (by decide))) lo

/-- A response at the resolved memmove entry with the measured length
and fifth destination preserves all bytes of the saved caller. -/
theorem methodMoveKeeps {back : State} (pc : s.pc = move)
    (dst : s.regs 7 = Core.SequencePool.payload 4) (len : s.regs 2 = word signature.length)
    (bound : signature.length ≤ 520) (reply : respond s = some back) :
    Keeps reserved s.mem back.mem := by
  have step : respond s = some (SequencePool.copy s) := by
    simp only [respond, pc]
    rfl
  rw [step, Option.some.injEq] at reply
  subst back
  intro x hx
  apply ite_eq_right
  rw [dst, len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact not_lt.mpr (bound.trans (reserved.awayFromSignature hx))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The one-byte load and store copy the method byte and preserve the
verifier, the reader and the optional P2SH backup. -/
theorem copySignatureByte
    (h : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (one : signature.length = 1) :
    ∃ s, SignatureTransfer signature key ptr address array setup s ∧
      CheckKeeps setup.mem s.mem := by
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
  have keep : Keeps reserved setup.mem t.mem := by
    intro x hx
    rw [mem]
    apply ite_eq_right
    exact not_lt.mpr (le_trans (by decide : 1 ≤ 520) (reserved.awayFromSignature hx))
  refine ⟨t, ⟨.inl ⟨one, step⟩, pc, ⟨setup.mem, fun _ _ _ => rfl, ?_⟩, buf.trans dst,
    saved, ⟨fs, step.direction.trans h.regs.2.2.2⟩, ?_⟩,
    fun _ _ span _ => keep.read span⟩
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


/-- A longer signature goes through the linked memmove stub. Its reply
writes the requested bytes and leaves the saved caller intact. -/
theorem copySignatureBulk
    (h : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (long : 1 < signature.length) (bound : signature.length ≤ 520) :
    ∃ s, SignatureTransfer signature key ptr address array setup s ∧
      CheckKeeps setup.mem s.mem := by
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
  obtain ⟨image, exec, slotRead, resolved, canonical⟩ := data.source.memmove size
  let call : State := ⟨move, stub.regs, stub.flags, stub.mem, stub.fsBase⟩
  have jump : CheckedTrace permissions stub call := by
    have same : (⟨0 + coreAMD64MemmovePLTBase, stub.regs, stub.flags, stub.mem, stub.fsBase⟩ :
        State) = stub := by rw [← show stub.pc = 0 + coreAMD64MemmovePLTBase from pc]
    rw [← same]
    exact Memmove.arrives image exec slotRead resolved canonical
  have req : Memmove.Request permissions keep move signature.length call := by
    dsimp only [call]
    exact ⟨rfl, canonical, by rw [top]; decide, by rw [top]; exact readable (by decide),
      by rw [top]; exact survivorSpan (held (by decide)), by rw [link]; decide,
      long, bound, len, by rw [source]; exact old.1.2.1, by rw [source]; exact original,
      by rw [dest]; exact h.space.2.1, by rw [dest]; exact h.space.1.2.2⟩
  obtain ⟨back, reply, moved⟩ := library keep signature.length call req
  have via : Memmove.Via permissions keep respond move
      (coreAMD64CheckECDSASignatureBase + 296) (checkerSP - 8) ptr
      (Core.SequencePool.payload 4) signature.length stub back :=
    ⟨call, jump, req, top, by rw [← top]; exact link, dest, source, reply, moved⟩
  have high : Keeps reserved stub.mem back.mem :=
    methodMoveKeeps (s := call) req.1 dest len bound reply
  have moved : Memmove.Moved keep signature.length stub back := moved
  obtain ⟨abi, val, bytes⟩ := moved
  have returned := abi.1.trans link
  have loaded := abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel)))
    (Eval.preserve first code ex)
  obtain ⟨_, t, step, site, tls, unchanged, buf, kept⟩ :=
    signatureMoved (r := back.regs) (f := back.flags) (fs := back.fsBase) loaded ex
  rw [← returned] at step
  have last : CheckedTrace permissions back t := step
  have outside : CheckKeeps setup.mem t.mem := by
    intro a k span gap
    rw [unchanged, high.read span]
    exact frame a k (gap.storeField 3648 8 (by decide))
  refine ⟨t, ⟨.inr ⟨long, stub, back, first, via, last⟩, site, ⟨stub.mem, frame, ?_⟩,
    buf.trans (val.trans dest), ?_, ⟨tls.trans (abi.2.2.1.trans fs),
      last.direction.trans (afterMove via)⟩, ?_⟩, outside⟩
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


/-- The checker copies the entire nonempty signature before removing
the method byte. Both transfer branches preserve the same caller. -/
theorem copyMethodSignature
    (h : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ s, SignatureTransfer signature key ptr address array setup s ∧
      CheckKeeps setup.mem s.mem := by
  have pos : 0 < signature.length := h.memory.stack.storage.2.1.1
  by_cases one : signature.length = 1
  · exact copySignatureByte h size one
  exact copySignatureBulk h size (by omega) bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
