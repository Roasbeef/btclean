import BtcLean.Impl.ISA.RV64.EngineWitnessFlagDigest

/-!
  # The RV64 SHA-256 request with consensus flags

  The checked prologue starts at Hash160 on the selected key and
  ends at Sum256 before any reply. It writes only in the frame of
  the active hash handler.

  Checked claims:
  * The SHA call receives the exact key even after an OP_0 signature.
  * The reached argument points to the complete second payload.
  * The SHA input and scratch regions have the required permissions.
  * The constructor fields and the two original items survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s t v w y u : State}

private theorem enterSha (run : EnteredHash m sig hash signature key s t v w y)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ u, ShaCall sig signature key y u := by
  have call := run.call
  have saved := call.saved
  have code := run.data.caller
  have kept := run.data.kept
  have guard : readLE m (0x6000 + 16) 8 = 0x7000 := DigestLayout.guardIn ok
  have jump := DigestLayout.codeIn (a := btcdRV64Sha256TrampolineBase)
    (bytes := btcdRV64Sha256Trampoline) ok 19 rfl (by decide +kernel)
  have stub := jump.after kept
  have room : (readLE y.mem (y.regs 27 + 16) 8).toNat < (hashBase old + 136).toNat := by
    rw [call.thread, kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide)),
      guard]
    decide
  obtain ⟨u, path, pc, link, stack, g, ptr, len, cap, mem⟩ :=
    invokeSha code.1 code.2.1 (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      stub.1 stub.2.1 hashFrame.1 hashFrame.2 call.stack
      (by rw [call.thread]; exact ⟨by decide, readable (by decide)⟩) room
  rw [← call.pc] at path
  obtain ⟨outer, spill, _, result⟩ :=
    shaStores_saved y.mem (hashBase old) (y.regs 1) (y.regs 10)
  rw [call.stack, BitVec.add_assoc] at saved
  refine ⟨u, path, pc, link, stack, g.trans call.thread, ptr.trans call.ptr, len.trans call.len,
    cap.trans call.cap, mem, ?_, ?_, ?_, ?_⟩
  · rw [stack, mem, outer, call.link]
  · rw [mem, spill, ptr]
  · rw [mem, result]
    exact saved
  · rw [mem]
    exact shaStores_zero _ _ _ _

/-- The original engine executes through the SHA-256 request on the
second scriptSig payload, before the cryptographic primitive returns. -/
structure ReachedSha (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s u : State) : Prop where
  /-- The flagged handler and the checked prologue reach this exact state. -/
  path : ∃ t v w y, EnteredHash m sig hash signature key s t v w y ∧
    ShaCall sig signature key y u
  /-- The entry, return link, mapped code and access permissions are established. -/
  request : ShaRequest u
  /-- The engine, both original items and the fresh result buffer remain available. -/
  data : HashLive m u.mem sig signature key
  /-- The original constructor fields survive every step to the primitive. -/
  fixed : LockFields (window 0) (window 1) s.mem u.mem
  /-- The argument length names the complete public key. -/
  length : (u.regs 11).toNat = key.data.length
  /-- The argument bytes agree pointwise with the selected payload. -/
  input : ∀ j (hj : j < key.data.length), u.mem (u.regs 10 + word j) = key.data[j].toBitVec

/-- The measured SHA request has the complete second-push key
for either supported form of the initial signature. -/
theorem EnteredHash.shaInitial
    (run : EnteredHash m sig hash signature key s t v w y)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) :
    ∃ u, ReachedSha m sig hash signature key s u := by
  obtain ⟨u, call⟩ := enterSha run ok
  obtain ⟨pos, bound⟩ := seq.keyBounds
  have length : (u.regs 11).toNat = key.data.length := by
    rw [call.len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have writes : Scan.Framed y.mem u.mem (hashBase old) 296 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have data := run.data.after writes
  have code := DigestLayout.codeIn (a := btcdRV64Sha256Base) (bytes := btcdRV64Sha256)
    ok 15 rfl (by decide +kernel)
  refine ⟨u, ⟨t, v, w, y, run, call⟩, ?_, data, ?_, length, ?_⟩
  · refine ⟨call.pc, call.link, call.stack, call.thread, code.after data.kept, ?_, ?_,
      writable (by decide) (by decide), ?_, ?_⟩
    · rw [length]
      exact ⟨pos, bound⟩
    · rw [length, call.ptr]
      exact (data.second.2.2 pos).access
    · rw [call.stack]
      exact writable (by decide) (by decide)
    rw [length, call.ptr]
    have view := data.second.2.2 pos
    exact outside (by decide) (by decide) view.backing view.outside
  · intro a n read
    refine (writes _ _ (read.apart separateHash ?_)).trans (run.fixed.1 a n read)
    exact separate (by decide) (by decide) (by decide)
  rw [call.ptr]
  exact data.second.2.1

/-- The checked call on the allocated digest and the original key has
all permissions for the SHA-256 request and preserves the fixed fields. -/
theorem EnteredHash.sha (run : EnteredHash m sig hash signature key s t v w y)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) :
    ∃ u, ReachedSha m sig hash signature key s u := by
  exact EnteredHash.shaInitial run ok (.inl seq)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
