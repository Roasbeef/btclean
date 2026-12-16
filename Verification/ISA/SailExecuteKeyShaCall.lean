import SailExecuteKeyShaText

/-!
  # A paired call to SHA-256 on the selected public key

  Hash160 reserves its frame and calls the pinned SHA-256 trampoline
  with the original slice. The verified call retains the allocation,
  outer link and stack return area.

  Checked claims:
  * The actual helper entry reaches Sum256 with matched Sail steps.
  * The original request admits all the measured accesses, including
    the protected key slice and result words.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old permissions)
open PushFixture (ram ordinary below)
open EngineWitness (Segment separate)
open Execute (hashBase)
open EngineWitness.KeyHash (hashFrame HashAt ShaAt ShaCall)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {t u : State}

/-- The client instructions before the SHA-256 request all retire in
Sail on the same states used by the original checked ShaCall. -/
structure ShaInvoke (sig : List UInt8) (signature key : Script.Token) (t u : State) : Prop where
  /-- The client uses the original checked ABI and stack frame. -/
  call : ShaCall sig signature key t u
  /-- Each step fetches only the helper or trampoline. -/
  narrow : CheckedTrace shaPolicy t u
  /-- Sail retirement agrees with each client step. -/
  sail : Relation.ReflTransGen (PairedIn ram ShaImages) t u

/-- The actual Hash160 entry supplies the key pointer and calls
the pinned SHA-256 target without changing either slice bound. -/
theorem toSha (run : HashAt m i sig h signature key t)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ u, ShaInvoke sig signature key t u := by
  have loaded := shaLoaded run ok
  obtain ⟨⟨_, _, _, _, _, _, _, call⟩, kept, code, saved, _⟩ := run
  obtain ⟨ex, image, _⟩ := loaded _ _ .caller
  obtain ⟨jx, jump, _⟩ := loaded _ _ .jump
  have guard : readLE m (0x6000 + 16) 8 = 0x7000 := EngineWitness.DigestLayout.guardIn ok
  have room : (readLE t.mem (t.regs 27 + 16) 8).toNat < (hashBase old + 136).toNat := by
    rw [call.thread, kept _ _ (EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide)), guard]
    decide
  obtain ⟨u, path, pc, link, stack, g, ptr, len, cap, mem⟩ :=
    Execute.invokeSha (p := shaPolicy) image (member_access .caller ex)
      (separate (by decide) ex.2.1 (.inl (by decide)))
      jump (member_access .jump jx) hashFrame.1 hashFrame.2 call.stack
      (by rw [call.thread]; exact ⟨by decide, below (by decide)⟩) room
  rw [← call.pc] at path
  obtain ⟨outer, spill, _, result⟩ :=
    Execute.shaStores_saved t.mem (hashBase old) (t.regs 1) (t.regs 10)
  rw [call.stack, BitVec.add_assoc] at saved
  have sub : shaPolicy.Within permissions :=
    ⟨(images_within ram ShaImages).1, within.2⟩
  have sail := paired_segment ordinary shaGap loaded path (by rw [pc]; decide)
  refine ⟨u, ⟨path.mono sub, pc, link, stack, g.trans call.thread, ptr.trans call.ptr,
    len.trans call.len, cap.trans call.cap, mem, ?_, ?_, ?_, ?_⟩, path, sail⟩
  · rw [stack, mem, outer, call.link]
  · rw [mem, spill, ptr]
  · rw [mem, result]
    exact saved
  rw [mem]
  exact Execute.shaStores_zero _ _ _ _

/-- The same paired invocation has the complete checked SHA request
with the original key bytes, output and caller ranges. -/
theorem ShaInvoke.client (path : ShaInvoke sig signature key t u)
    (run : HashAt m i sig h signature key t)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ShaAt m i sig h signature key u := by
  have call := path.call
  have frame : Scan.Framed t.mem u.mem (hashBase old) 296 := by
    rw [call.memory]
    exact Execute.shaStores_framed _ _ _ _
  have data := run.views.after frame
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pos, bound, _⟩ := id run
  refine ⟨⟨t, run, call⟩, data,
    (EngineWitness.DigestLayout.codeIn ok 15 rfl (by decide +kernel)).after data.kept,
    pos, bound, call.len, ?_, ?_, ?_⟩
  · rw [call.ptr]
    exact (data.second.2.2 pos).access
  · rw [call.stack]
    exact EngineWitness.writable (by decide) (by decide)
  rw [call.ptr]
  exact data.second.2.1

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.toSha
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ShaInvoke.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
