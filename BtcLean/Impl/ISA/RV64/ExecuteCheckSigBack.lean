import BtcLean.Impl.ISA.RV64.ExecuteCheckSigStep
import BtcLean.Impl.ISA.RV64.ExecuteSigLeave
import BtcLean.Impl.ISA.RV64.ExecutePushAfter

/-!
  # OP_CHECKSIG returns to Step on RV64

  Checked claims:
  * The dispatcher and executeOpcode pass the nil error on through their saved
    links.
  * The cursor is after the opcode, and the charge counts it.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {old vm main ra g data index capacity : Word} {bytes : List UInt8}
  {pos d depth ordinal count : Nat} {step w t : State}

/-- What the opcode keeps for its callers: the frames above its own, the engine
except for the header of the main stack, and the live bytes. -/
def CallersKept (live : Word → Prop) (old vm : Word) (m heap : Memory) : Prop :=
  readLE heap (dispatchBase old) 8 = readLE m (dispatchBase old) 8 ∧
  (∀ off n : Nat, 104 ≤ off → off + n ≤ 472 →
    readLE heap (dispatchBase old + word off) n = readLE m (dispatchBase old + word off) n) ∧
  (∀ off n : Nat, off + n ≤ 440 → off + n ≤ 288 ∨ 312 ≤ off →
    readLE heap (vm + word off) n = readLE m (vm + word off) n) ∧
  Preserved live old 296 m heap

/-- After a nil return of an opcode to any site of the dispatcher, Step
continues behind the opcode with the new stack depth. -/
theorem HandlerFrame.returned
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
    (thread : t.regs 27 = g) (nil : t.regs 10 = 0 ∧ t.regs 11 = 0)
    (callers : CallersKept live old vm w.mem t.mem)
    (header : SliceAt t.mem (vm + 288) main (word depth) 1003)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (frame : DispatchStack p live old vm main) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧ PushAfter live m old vm main ra g data index
      bytes (pos + 1) capacity.toNat depth ordinal (count + 1) u) := by
  obtain ⟨pc', r, heap⟩ := t
  dsimp only at top thread nil callers header ⊢
  obtain ⟨link, upper, engine, same⟩ := callers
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
  refine ⟨_, (path1.tail last1).trans (path2.tail last2), rfl, ?_⟩
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (miss : off.toNat + k ≤ 288 ∨ 312 ≤ off.toNat) :
      readLE m2 (vm + off) k = readLE w.mem (vm + off) k := by
    simpa [word] using engine off.toNat k fits miss
  have base_ (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE m2 (base old + off) 8 = readLE w.mem (base old + off) 8 := by
    have eq := upper (176 + off.toNat) 8 (by omega) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show dispatchBase old + BitVec.ofNat 64 176 = base old from pushTop old] at eq
  have view := at_.input.view
  refine {
    pc := rfl
    top := by
      dsimp only
      rw [sp2, BitVec.add_assoc]
      exact pushTop old
    thread := g2.trans (g1.trans thread)
    nil := tag2.trans (tag1.trans nil.1)
    value := val2.trans (val1.trans nil.2)
    fields := ?_
    calls := ?_
    header := header
    input := ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside kept, ?_, ?_,
      (env.after kept).disabled⟩
    current := ?_
    opcode := ?_
    charged := ?_
    kept := kept }
  · simpa (disch := decide) only [PushFields, field] using at_.fields
  · simpa (disch := decide) only [SavedCalls, base_] using at_.calls
  · exact (field 176 8 (by decide) (by decide)).trans view.basePtr
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using view.size
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using view.cursor
  · exact fun j hj => (kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using at_.input.capacity
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using at_.input.clear
  · rw [field _ _ (by decide) (by decide)]
    exact at_.current
  · exact (field _ _ (by decide) (by decide)).trans at_.opcode
  · exact (field _ _ (by decide) (by decide)).trans at_.charged

/-- After a nil return of OP_CHECKSIG, Step continues behind the opcode with the
new stack depth. -/
theorem HandlerFrame.back
    (at_ : HandlerFrame p live m old vm main ra g data index bytes pos capacity.toNat d
      ordinal count step w)
    (pc : t.pc = btcdRV64DispatchOpcodeBase + 2760) (top : t.regs 2 = dispatchBase old)
    (thread : t.regs 27 = g) (nil : t.regs 10 = 0 ∧ t.regs 11 = 0)
    (callers : CallersKept live old vm w.mem t.mem)
    (header : SliceAt t.mem (vm + 288) main (word depth) 1003)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (frame : DispatchStack p live old vm main) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧ PushAfter live m old vm main ra g data index
      bytes (pos + 1) capacity.toNat depth ordinal (count + 1) u) := by
  refine at_.returned (fun {r heap} _ mapped top saved link => ?_) top thread nil callers header
    env image ctx code dispatch frame
  rw [pc]
  exact leaveSigDispatch mapped dispatch.2.1 top saved (by decide) link

end BtcLean.Impl.ISA.RV64.Execute
