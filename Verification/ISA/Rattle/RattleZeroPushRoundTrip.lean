import RattleZeroPushCall

/-!
  # The direct key check for an empty signature

  Checked claims:
  * The actual popped stack supplies the receiver flags, stack guard and link.
  * The key checker returns to CHECKSIG at offset 2775 in the same processor run.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (readLE_store64 DisjointRead)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (window separate)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

variable {op : UInt8} {m : Memory} {sig : List UInt8} {key : BtcLean.Script.Token}
  {a s t : State} {flags : BtcLean.Script.Flags}

/-- At a direct call after a zero-length push the checked key method reads the
original consensus word and returns nil for every allowed flag combination. -/
theorem zero_push_key_return
    (call : ZeroEncodingCall sig op key a s t)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (code : CheckSigCode a.mem)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags) :
    Segment permissions t (fun k e =>
      k = 16 ∧ EncodingReturned permissions (checkFrame + 240) t e) := by
  have guard : readLE t.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [call.frameWrites _ _ (separate (by decide) (by decide) (by decide)),
      pops.path.keep (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)), code.guard]
  have image := Eval.preserve (pops.path.trace.trans call.path) code.encoding.1 code.encoding.2.1
  exact key_encoding (bits := btcdFlagArgument flags) image code.encoding.2.1
    (readable (by decide)) (writable (by decide) (by decide)) (by decide)
    (by rw [call.frame.2.1]; exact readable (by decide))
    (by rw [call.frame.2.1]; decide)
    (by rw [call.frame.2.1, guard]; decide) call.pc call.frame.1
    (by rw [call.args.1]; exact readable (by decide))
    (by rw [call.args.1]; decide)
    (by rw [call.args.1, call.frameWrites _ _ (separate (by decide) (by decide) (by decide))]
        simpa using wordAt)
    (by rw [btcdFlagArgument_stored]; exact (btcdFlagArgument_skipKey flags).2)
    (by rw [call.args.1]; exact separate (by decide) (by decide) (by decide))
    (by change (readLE t.mem (checkFrame + 288) 8).toNat < 2 ^ 47
        rw [call.link]; decide)

/-- With an empty signature already popped, the handler saves its slice, checks the
key with the live flags and resumes at the nil test after 37 cycles.
The proof retains the split at cycle 21, including the actual key request. -/
theorem zero_push_round_trip
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (code : CheckSigCode a.mem)
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0) :
    Segment permissions { s with flags := .unknown } (fun k e =>
      k = 37 ∧ e.pc = btcdAMD64OpcodeCheckSigBase + 2775 ∧
      ∃ t, ZeroEncodingCall sig op key a s t ∧
        Runs false { s with flags := .unknown } t 21 ∧ Runs false t e 16 ∧
        EncodingReturned permissions (checkFrame + 240) t e) := by
  obtain ⟨pc, _, t, before, first, rfl, call⟩ :=
    zero_push_encoding_call pops code program wordAt taproot
  obtain ⟨_, _, e, after, second, rfl, back⟩ := zero_push_key_return call pops code wordAt
  exact ⟨pc, 37, e, before.trans after, first.append second, rfl, back.2.1.trans call.link,
    t, call, first, second, back⟩

#assert_axioms zero_push_key_return
#assert_axioms zero_push_round_trip

end BtcLean.Impl.ISA.X86.Rattle
