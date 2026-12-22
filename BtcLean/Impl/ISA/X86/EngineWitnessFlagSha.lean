import BtcLean.Impl.ISA.X86.EngineWitnessFlagDigest

/-!
  # The x86-64 SHA-256 request with consensus flags

  The checked prologue starts at Hash160 on the selected key and
  ends at Sum256 before any reply. It writes only in the frame of
  the active hash handler.

  Checked claims:
  * The SHA call receives the exact key even after an OP_0 signature.
  * The reached argument points to the complete second payload.
  * The SHA input and scratch regions have the required permissions.
  * The constructor fields and the two original items survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s t v w y u : State}

private theorem enterSha (run : EnteredHash m sig hash signature key s t v w y)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ u, ShaCall sig signature key y u := by
  have call := run.call
  have text := run.data.caller
  have guard : readLE m (0x6000 + 16) 8 = 0x7000 := ok.readField (i := 6) rfl
  have image : ParserImage permissions live m old 0x6000 := DigestLayout.parserIn ok
  have g := call.thread.1
  have top : readLE y.mem (y.regs 14 + 16) 8 = 0x7000 := by
    rw [g]
    exact (run.data.kept _ _ image.guard image.apart).trans guard
  have write : UserSpan permissions.writable hashFrame 448 := writable (by decide) (by decide)
  obtain ⟨_, u, path, pc, stack, bp, thread, tls, lo, hi, ptr, len, cap, mem⟩ :=
    invokeSha (f := y.flags) (fs := y.fsBase) text.1 text.2.1 write
      (by rw [g]; exact readable (by decide)) (by rw [top]; decide) call.top call.zero.1 call.zero.2
  rw [← call.pc] at path
  obtain ⟨link, base, outer, spill, result, _⟩ :=
    shaStores_saved y.mem hashFrame (y.regs 5) (y.regs 0)
  have back := call.link
  rw [call.top] at back
  refine ⟨u, path, pc, stack, bp, ⟨thread.trans g, tls.trans call.thread.2⟩, ⟨lo, hi⟩,
    ptr.trans call.ptr, len.trans call.len, cap.trans call.cap, mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack, mem, link]
  · rw [mem, base, call.base]
  · rw [mem, outer, back]
  · rw [mem, spill, ptr]
  · rw [mem, result, call.result]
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
  length : (u.regs 3).toNat = key.data.length
  /-- The argument bytes agree pointwise with the selected payload. -/
  input : ∀ j (hj : j < key.data.length), u.mem (u.regs 0 + word j) = key.data[j].toBitVec

/-- The measured SHA request has the complete second-push key
for either supported form of the initial signature. -/
theorem EnteredHash.shaInitial
    (run : EnteredHash m sig hash signature key s t v w y)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) :
    ∃ u, ReachedSha m sig hash signature key s u := by
  obtain ⟨u, call⟩ := enterSha run ok
  obtain ⟨pos, bound⟩ := seq.keyBounds
  have length : (u.regs 3).toNat = key.data.length := by
    rw [call.len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have writes : Scan.Framed y.mem u.mem hashFrame 448 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses (seq.pairLength.trans (by decide))
  have data := run.data.after src writes
  refine ⟨u, ⟨t, v, w, y, run, call⟩, ?_, data, ?_, length, ?_⟩
  · refine ⟨call.pc, data.sha, call.top, call.link, ?_, ?_, ?_, ?_, ?_⟩
    · rw [call.top]
      exact readable (by decide)
    · rw [length, call.ptr]
      exact data.second.readable pos
    all_goals rw [call.top]; exact writable (by decide) (by decide)
  · intro a n read
    refine (writes _ _ (read.apart frameApart ?_)).trans (run.fixed a n read)
    exact separate (by decide) (by decide) (by decide)
  rw [call.ptr]
  exact data.second.contents

/-- The checked call on the allocated digest and the original key has
all permissions for the SHA-256 request and preserves the fixed fields. -/
theorem EnteredHash.sha (run : EnteredHash m sig hash signature key s t v w y)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) :
    ∃ u, ReachedSha m sig hash signature key s u := by
  exact EnteredHash.shaInitial run ok (.inl seq)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
