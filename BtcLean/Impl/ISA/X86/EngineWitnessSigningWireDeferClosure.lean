import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDeferSlots

/-!
  # Entering the x86-64 buffer release closure

  Checked claims:
  * The earlier closure provides the actual channel, payload pointer and both bounds.
  * The linked R11 call installs its own return below the two nil words.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word} {origin : Memory}

/-- The release entry has all four channel and buffer words from the
original active defer and the actual return address. -/
structure ReleaseEntry (origin : Memory) (method : UInt8)
    (prior : List UInt8) (s : State) : Prop where
  /-- The writer, code and pool remain available. -/
  data : ReleaseData origin s.mem prior
  /-- Both saved nil words and all outer links survive. -/
  slots : ReleaseSlots method s.mem
  /-- The indirect call uses the closure's code word. -/
  pc : s.pc = btcdAMD64TxEncodeDeferBase
  /-- The caller pushed its link before transfer. -/
  link : readLE s.mem (releaseSP + 48) 8 = btcdAMD64TxEncodeBase + 348
  /-- The actual closure contains the initialized channel and the measured slice. -/
  args : s.regs 2 = serializerSP + 80 ∧
    readLE s.mem (serializerSP + 88) 8 = SerializerChannel.channel ∧
    readLE s.mem (serializerSP + 96) 8 = buffer ∧
    readLE s.mem (serializerSP + 104) 8 = 8 ∧ readLE s.mem (serializerSP + 112) 8 = 8
  /-- The caller frame and thread survive the indirect call. -/
  caller : s.regs 4 = releaseSP + 48 ∧ s.regs 5 = serializerSP + 152 ∧
    s.regs 14 = 0x6000 ∧ s.regs 46 = 0 ∧ s.regs 47 = 0

/-- The saved errors and flag leave the original release pointer and all
closure words intact. The actual loaded R11 yields the linked call. -/
theorem BodyReturned.enter (done : BodyReturned tx i hash sig method ptr q z)
    (code : PatternCode q.mem) :
    ∃ s, CheckedTrace (hashAccess done.ctx.space.outputs.grant) z s ∧
      ReleaseEntry q.mem method (Codec.encode done.ctx.effective) s ∧ s.fsBase = z.fsBase := by
  have prev := wirePrior done.ctx.space
  have img := SigningSerial.encoder done.ready.linked
  have ex : UserSpan (hashAccess done.ctx.space.outputs.grant).executable btcdAMD64TxEncodeBase
      btcdAMD64TxEncode.size := img.2.1.mono (fun a h => ⟨h.1, prev.1 a h.2⟩)
  obtain ⟨sp, bp, gor, _, low, high⟩ := done.caller
  obtain ⟨_, a, first, pos, regs, seg, mem⟩ :=
    wireDeferClear (p := hashAccess done.ctx.space.outputs.grant) (f := z.flags)
      (fs := z.fsBase) img.1 ex (wireWritable prev (by decide) (by decide))
      sp done.result.1 done.result.2
  rw [← done.pc] at first
  have frame : Framed z.mem a.mem (serializerSP + 63) 17 := mem.symm ▸ wireDisarm_frame _
  have data := (done.resources code).stack frame (by decide) (by decide)
  obtain ⟨_, fn, channel, ptr, len, cap, _, _, _, closure⟩ := done.ctx.active
  have saved := SigningSerial.encoder data.ready.linked
  obtain ⟨_, s, second, pc, top, base, thread, fs, lo, hi, dx, _, out⟩ :=
    wireDeferCall (p := hashAccess done.ctx.space.outputs.grant) (r := a.regs)
      (f := a.flags) (fs := a.fsBase) saved.1 ex (cloneRead prev (by decide))
      (wireWritable prev (by decide) (by decide)) (regs.symm ▸ sp)
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans closure)
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans fn)
  rw [← pos] at second
  have localSlots : ReleaseSlots method a.mem := mem.symm ▸ done.ctx.slots.disarm
  have push : Framed a.mem s.mem (serializerSP - 8) 8 := by
    rw [out]
    exact fun _ _ gap => gap.read_store _ _
  rw [regs] at base thread lo hi
  refine ⟨s, first.trans second,
    ⟨data.stack push (by decide) (by decide), localSlots.keep push (by decide),
    pc, ?_, ⟨dx, ?_, ?_, ?_, ?_⟩, top, base.trans bp, thread.trans gor,
    lo.trans low, hi.trans high⟩, fs.trans seg⟩
  · rw [out]
    exact Scan.read_eight _ _ _
  all_goals rw [push _ _ (separate (by decide) (by decide) (by decide)),
    frame _ _ (separate (by decide) (by decide) (by decide))]
  exacts [channel, ptr, len, cap]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
