import BtcLean.Impl.ISA.X86.EngineWitnessFlagSha
import BtcLean.Impl.ISA.Spend.ZeroKeyPush
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyDigest

/-!
  # The empty-key x86-64 SHA request

  Checked claims:
  * The actual SHA call has zero length and the original source pointer
    and capacity. The input span contains no addresses, even for OP_0.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m : Memory} {s t v w y u : State}

private theorem enterSha (run : EnteredHash m sig hash signature ⟨op, []⟩ s t v w y)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ u, ShaCall sig signature ⟨op, []⟩ y u := by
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

/-- The SHA request uses the linked entry and saved return address.
Its source span is empty and its result and scratch areas are writable. -/
theorem EnteredHash.shaZeroKey
    (run : EnteredHash m sig hash signature ⟨op, []⟩ s t v w y)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) :
    ∃ u, ReachedSha m sig hash signature ⟨op, []⟩ s u := by
  obtain ⟨u, call⟩ := enterSha run ok
  have length : (u.regs 3).toNat = 0 := by
    rw [call.len]
    rfl
  have writes : Scan.Framed y.mem u.mem hashFrame 448 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses (seq.length.trans (by decide))
  have data := run.data.after src writes
  refine ⟨u, ⟨t, v, w, y, run, call⟩, ?_, data, ?_, length, ?_⟩
  · refine ⟨call.pc, data.sha, call.top, call.link, ?_, ?_, ?_, ?_, ?_⟩
    · rw [call.top]
      exact readable (by decide)
    · rw [length]
      exact ⟨by have h := (u.regs 0).isLt; omega, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    all_goals rw [call.top]; exact writable (by decide) (by decide)
  · intro a n read
    refine (writes _ _ (read.apart frameApart ?_)).trans (run.fixed a n read)
    exact separate (by decide) (by decide) (by decide)
  rw [call.ptr]
  exact data.second.contents

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
