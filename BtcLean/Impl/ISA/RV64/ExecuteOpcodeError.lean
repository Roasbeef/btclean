import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBack
import BtcLean.Impl.ISA.RV64.ExecuteOverReturn
import BtcLean.Impl.ISA.RV64.ExecutePushVerdict

/-!
  # A script error of an RV64 opcode reaches the caller of Execute

  Checked claims:
  * The dispatcher, executeOpcode, Step, the loop and the wrapper pass the
    error value on and change no memory.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {old vm main ra g data index capacity : Word} {bytes : List UInt8}
  {pos d ordinal count : Nat} {step w t : State}

/-- After an error return of an opcode to any site of the dispatcher, Execute
returns the same error value to its caller. -/
theorem HandlerFrame.failed
    (at_ : HandlerFrame p live m old vm main ra g data index bytes pos capacity.toNat d
      ordinal count step w)
    (leave : ∀ {r : Nat → Word} {heap : Memory}, t = ⟨t.pc, r, heap⟩ →
      Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode heap →
      r 2 = dispatchBase old →
      readLE heap (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 →
      DataAccess p.readable (dispatchBase old) 8 →
      RunToRet (some p) ⟨t.pc, r, heap⟩ (fun u =>
        u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧ u.regs 2 = dispatchBase old + 104 ∧
        u.regs 27 = r 27 ∧ u.mem = heap ∧ u.regs 10 = r 10 ∧ u.regs 11 = r 11))
    (top : t.regs 2 = dispatchBase old)
    (thread : t.regs 27 = g) (tag : t.regs 10 = btcdRV64ErrorITabBase)
    (callers : CallersKept live old vm w.mem t.mem)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (frame : DispatchStack p live old vm main)
    (stack : Span p.readable (base old) 296) (lined : (base old).toNat % 8 = 0)
    (even : ra &&& ~~~1 = ra) :
    CheckedArrives p t (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      u.regs 10 = btcdRV64ErrorITabBase ∧ u.regs 11 = t.regs 11 ∧ u.mem = t.mem) := by
  obtain ⟨pc', r, heap⟩ := t
  dsimp only at top thread tag callers ⊢
  obtain ⟨link, upper, -, same⟩ := callers
  have kept : Preserved live old 296 m heap := at_.kept.trans same
  have second : readLE heap (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 :=
    (upper 104 8 (by decide) (by decide)).trans at_.links.2
  have read (off : Nat) (fits : off + 8 ≤ 136) (even : off % 8 = 0) :
      DataAccess p.readable (dispatchBase old + BitVec.ofNat 64 off) 8 := by
    refine ⟨?_, frame.read.field off 8 fits⟩
    have := frame.aligned
    have := frame.read.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have base_ (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE heap (base old + off) 8 = readLE w.mem (base old + off) 8 := by
    have eq := upper (176 + off.toNat) 8 (by omega) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show dispatchBase old + BitVec.ofNat 64 176 = base old from pushTop old] at eq
  have calls : SavedCalls heap (base old) vm ra := by
    simpa (disch := decide) only [SavedCalls, base_] using at_.calls
  obtain ⟨before1, ⟨_, r1, m1⟩, path1, -, last1, pc1, sp1, g1, mem1, tag1, val1⟩ :=
    leave (r := r) (heap := heap) rfl (dispatch.after kept).1 top (link.trans at_.links.1)
      (by simpa using read 0 (by decide) (by decide))
  dsimp only at pc1 sp1 g1 mem1 tag1 val1
  subst pc1 mem1
  obtain ⟨before2, ⟨_, r2, m2⟩, path2, -, last2, pc2, sp2, g2, mem2, tag2, val2⟩ :=
    leaveOpcode (r := r1) (code.after kept).1 code.2.1 sp1 second (by decide)
      (read 104 (by decide) (by decide))
  dsimp only at pc2 sp2 g2 mem2 tag2 val2
  subst pc2 mem2
  have method := images.method.after kept
  have top2 : r2 2 = base old := by
    rw [sp2, BitVec.add_assoc]
    exact pushTop old
  obtain ⟨before3, ⟨_, r3, m3⟩, path3, -, last3, pc3, sp3, g3, mem3, tag3, val3⟩ :=
    leaveStepError (r := r2) method.1 method.2.1 (tag2.trans (tag1.trans tag)) top2
      (by simpa using calls.1) (by decide)
      ⟨lined, by simpa using stack.field 0 8 (by decide)⟩
  dsimp only at pc3 sp3 g3 mem3 tag3 val3
  subst pc3 mem3
  have loop := images.loop.after kept
  obtain ⟨before4, ⟨_, r4, m4⟩, path4, -, last4, pc4, sp4, g4, mem4, tag4, val4⟩ :=
    leaveLoopError (r := r3) loop.1 loop.2.1 tag3 sp3 calls.2.1 (by decide)
      (Spend.rvSlot stack lined (by decide) (by decide) (by decide))
  dsimp only at pc4 sp4 g4 mem4 tag4 val4
  subst pc4 mem4
  have wrapper := images.wrapper.after kept
  have top4 : r4 2 = base old + 280 := by rw [sp4, BitVec.add_assoc]; rfl
  obtain ⟨before5, u, path5, -, last5, pc5, sp5, g5, mem5, tag5, val5⟩ :=
    leaveWrapper (r := r4) wrapper.1 wrapper.2.1 top4 calls.2.2.2.1 even
      (Spend.rvSlot stack lined (by decide) (by decide) (by decide))
  refine ⟨u, (path1.tail last1).trans ((path2.tail last2).trans ((path3.tail last3).trans
    ((path4.tail last4).trans (path5.tail last5)))), pc5, ?_,
    g5.trans (g4.trans (g3.trans (g2.trans (g1.trans thread)))), tag5.trans tag4,
    val5.trans (val4.trans (val3.trans (val2.trans val1))), mem5⟩
  rw [sp5, BitVec.add_assoc]
  exact caller old

/-- After an error return of OP_CHECKSIG, Execute returns the same error value
to its caller. -/
theorem HandlerFrame.fail
    (at_ : HandlerFrame p live m old vm main ra g data index bytes pos capacity.toNat d
      ordinal count step w)
    (pc : t.pc = btcdRV64DispatchOpcodeBase + 2760) (top : t.regs 2 = dispatchBase old)
    (thread : t.regs 27 = g) (tag : t.regs 10 = btcdRV64ErrorITabBase)
    (callers : CallersKept live old vm w.mem t.mem)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (frame : DispatchStack p live old vm main)
    (stack : Span p.readable (base old) 296) (lined : (base old).toNat % 8 = 0)
    (even : ra &&& ~~~1 = ra) :
    CheckedArrives p t (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      u.regs 10 = btcdRV64ErrorITabBase ∧ u.regs 11 = t.regs 11 ∧ u.mem = t.mem) :=
  at_.failed (fun _ mapped rsp saved access => by
    rw [pc]
    exact leaveSigDispatch mapped dispatch.2.1 rsp saved (by decide) access) top thread tag callers
    images code dispatch frame stack lined even

end BtcLean.Impl.ISA.RV64.Execute
