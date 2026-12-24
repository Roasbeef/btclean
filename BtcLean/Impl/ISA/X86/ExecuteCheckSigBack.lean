import BtcLean.Impl.ISA.X86.ExecuteCheckSigStep
import BtcLean.Impl.ISA.X86.ExecuteOverCount
import BtcLean.Impl.ISA.X86.ExecuteResumed
import BtcLean.Impl.ISA.X86.ExecuteSigDispatch
import BtcLean.Impl.ISA.X86.ExecuteSplitDrop

/-!
  # Step goes on after opcodeCheckSig on x86-64

  Checked claims:
  * The saved links and the fields of the engine are the ones before the call.
  * After a nil return of the last opcode of a script, Step calls DropN.
  * After an error return, Execute returns the same error to its caller.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap start : Memory}
  {old fs vm main bp ra g data index ordinal capacity : Word}
  {bytes : List UInt8} {pos cap d depth count len : Nat} {s v t : State}

/-- The callers of opcodeCheckSig find their links and the engine again. -/
theorem CheckSigPath.resumed
    (path : CheckSigPath p live m old fs vm main bp ra g data index bytes pos cap d count ordinal
      s v)
    (callers : CallersKept live old vm v.mem heap)
    (gap : DisjointRead (child old) 440 vm 440) (small : pos + 1 < 2 ^ 31) :
    Resumed live m old vm bp ra index bytes.length (pos + 1) ordinal s.mem heap := by
  obtain ⟨u, w, -, -, at_, -, entry⟩ := path
  obtain ⟨frames, engine, same⟩ := callers
  have upper (off : Word) (low : 32 ≤ off.toNat) (fits : off.toNat + 8 ≤ 440) :
      readLE heap (child old + off) 8 = readLE w.mem (child old + off) 8 := by
    have eq := frames off.toNat 8 low fits
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, entry.memory] at eq
    refine eq.trans (DisjointRead.read_store ?_ _ _)
    rw [show dupBase (child old) + 128 = child old + 18446744073709551544#64 from
      BitVec.add_assoc _ _ _]
    refine DisjointRead.atOffsets _ fun i => ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (miss : off.toNat + n ≤ 288 ∨ 312 ≤ off.toNat) :
      readLE heap (vm + off) n = readLE w.mem (vm + off) n := by
    simpa [word] using (engine off.toNat n fits miss).trans (entry.engine off.toNat n fits)
  have links := at_.links gap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, entry.kept.trans same⟩
  · simpa (disch := decide) only [upper] using links
  · simpa (disch := decide) only [SavedCalls, upper] using at_.saved
  · simpa (disch := decide) only [PushContext, field] using at_.context
  · simpa (disch := decide) only [PushControl, field] using at_.control
  · rw [field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using at_.next.clear
  · rw [field _ _ (by decide) (by decide)]
    have pos := congrArg (BitVec.ofInt 32) at_.next.view.cursor
    rw [BitVec.add_assoc, signed32, BitVec.ofInt_toInt, BitVec.ofInt_natCast] at pos
    change (readLE w.mem (vm + 204) 4).truncate 32 = _ at pos
    rw [← Next.readFour, pos]
    apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.zeroExtend]
    omega
  · rw [field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using at_.next.view.size
  · exact (field _ _ (by decide) (by decide)).trans at_.position

/-- After a nil return of the last opcode, Step checks the new depth and calls
DropN. -/
theorem Resumed.drop
    (at_ : Resumed live m old vm bp ra index len len ordinal start t.mem)
    (pc : t.pc = btcdAMD64DispatchOpcodeBase + 2543) (top : t.regs 4 = child old + (-64))
    (thread : t.regs 14 = g ∧ t.fsBase = fs) (zero : t.regs 46 = 0 ∧ t.regs 47 = 0)
    (nil : t.regs 0 = 0)
    (header : SliceAt t.mem (vm + 288) main (word (d + 1)) 1003)
    (engine : Allocated p live old vm 440) (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data capacity bytes) (code : DispatchImages p live old m)
    (allowed : d + 1 ≤ 1000) :
    CheckedArrives p t (DropAt t.mem (child old) fs vm g (ordinal + 1)) := by
  obtain ⟨pc', r, f, heap, tls⟩ := t
  dsimp only at pc top thread zero nil header at_ ⊢
  subst pc
  obtain ⟨l1, l2, l3, l4⟩ := at_.links
  have read := region ctx.access.layout.read env.read
  have dispatch := code.dispatch.after at_.kept
  have execute := code.execute.after at_.kept
  obtain ⟨before1, ⟨_, r1, f1, m1, fs1⟩, path1, -, last1, pc1, sp1, -, g1, tls1, lo1, hi1, mem1,
    tag1, -⟩ := leaveSigDispatch (f := f) (fs := tls) dispatch.1 dispatch.2.1 read top l1 l2
  dsimp only at pc1 sp1 g1 tls1 lo1 hi1 mem1 tag1
  subst pc1 mem1 tls1
  obtain ⟨before2, w, path2, -, last2, pc2, sp2, bp2, g2, tls2, lo2, hi2, mem2, tag2, -⟩ :=
    leaveOpcode (f := f1) (fs := fs1) execute.1 execute.2.1 read sp1 l3 l4
  have depth : readLE m1 (vm + 296) 8 = word (d + 1) := by
    simpa [BitVec.add_assoc] using header.2.1
  rw [← mem2] at at_ depth
  obtain ⟨_, x, path3, arrived⟩ := terminalDepthAt
    ⟨pc2, sp2, bp2, g2.trans (g1.trans thread.1), tls2.trans thread.2, lo2.trans (lo1.trans zero.1),
      hi2.trans (hi1.trans zero.2), tag2.trans (tag1.trans nil)⟩
    at_.saved.2.2.2.2.2.2.2 at_.position at_.clear at_.cursor at_.size depth at_.kept engine env
    images ctx allowed at_.context.2.2.2.2.2.1 at_.context.2.2.2.1
  rw [mem2] at arrived
  exact ⟨by dsimp only; decide, x, (path1.tail last1).trans ((path2.tail last2).trans path3),
    arrived⟩

/-- After an error return of the opcode, Execute returns the same error value
to its caller. -/
theorem Resumed.fail
    (at_ : Resumed live m old vm bp ra index len pos ordinal start t.mem)
    (pc : t.pc = btcdAMD64DispatchOpcodeBase + 2543) (top : t.regs 4 = child old + (-64))
    (thread : t.regs 14 = g ∧ t.fsBase = fs) (tag : t.regs 0 = btcdAMD64ErrorITabBase)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data capacity bytes) (code : DispatchImages p live old m)
    (link : ra.toNat < 2 ^ 47) :
    CheckedArrives p t (fun u => u.pc = ra ∧ u.regs 4 = child old + 440 ∧ u.regs 5 = bp ∧
      u.regs 14 = g ∧ u.fsBase = fs ∧ u.regs 0 = btcdAMD64ErrorITabBase ∧
      u.regs 3 = t.regs 3 ∧ u.mem = t.mem) := by
  obtain ⟨pc', r, f, heap, tls⟩ := t
  dsimp only at pc top thread tag at_ ⊢
  subst pc
  obtain ⟨l1, l2, l3, l4⟩ := at_.links
  obtain ⟨c1, c2, c3, c4, -, c6, c7, -⟩ := at_.saved
  have read := region ctx.access.layout.read env.read
  have dispatch := code.dispatch.after at_.kept
  have execute := code.execute.after at_.kept
  have method := images.method.after at_.kept
  have loop := images.loop.after at_.kept
  have wrapper := images.wrapper.after at_.kept
  obtain ⟨before1, ⟨_, r1, f1, m1, fs1⟩, path1, -, last1, pc1, sp1, -, g1, tls1, -, -, mem1,
    tag1, val1⟩ := leaveSigDispatch (f := f) (fs := tls) dispatch.1 dispatch.2.1 read top l1 l2
  dsimp only at pc1 sp1 g1 tls1 mem1 tag1 val1
  subst pc1 mem1 tls1
  obtain ⟨before2, ⟨_, r2, f2, m2, fs2⟩, path2, -, last2, pc2, sp2, -, g2, tls2, -, -, mem2, tag2,
    val2⟩ := leaveOpcode (f := f1) (fs := fs1) execute.1 execute.2.1 read sp1 l3 l4
  dsimp only at pc2 sp2 g2 tls2 mem2 tag2 val2
  subst pc2 mem2 tls2
  obtain ⟨before3, ⟨_, r3, f3, m3, fs3⟩, path3, -, last3, pc3, sp3, -, g3, tls3, -, -, mem3, tag3,
    val3⟩ := leaveFailedStep (f := f2) (fs := fs2) method.1 method.2.1 read
      (tag2.trans (tag1.trans tag)) sp2 c7 c6
  dsimp only at pc3 sp3 g3 tls3 mem3 tag3 val3
  subst pc3 mem3 tls3
  have now := tag3.trans (tag2.trans (tag1.trans tag))
  obtain ⟨before4, ⟨_, r4, f4, m4, fs4⟩, path4, -, last4, pc4, sp4, -, g4, tls4, -, -, mem4, tag4,
    val4⟩ := leaveFailedLoop (f := f3) (fs := fs3) loop.1 loop.2.1 read now sp3 c4 c3
  dsimp only at pc4 sp4 g4 tls4 mem4 tag4 val4
  subst pc4 mem4 tls4
  obtain ⟨before5, u, path5, -, last5, pc5, sp5, bp5, g5, tls5, -, -, mem5, tag5, val5⟩ :=
    leaveWrapper (f := f4) (fs := fs4) wrapper.1 wrapper.2.1 read sp4 c2 c1 link
  exact ⟨by dsimp only; decide, u, (path1.tail last1).trans ((path2.tail last2).trans
    ((path3.tail last3).trans ((path4.tail last4).trans (path5.tail last5)))), pc5, sp5, bp5,
    g5.trans (g4.trans (g3.trans (g2.trans (g1.trans thread.1)))), tls5.trans thread.2,
    tag5.trans (tag4.trans now), val5.trans (val4.trans (val3.trans (val2.trans val1))), mem5⟩

end BtcLean.Impl.ISA.X86.Execute
