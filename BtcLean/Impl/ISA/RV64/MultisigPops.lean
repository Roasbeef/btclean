import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.RV64.MultisigFrame
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.PopNumber

/-!
  # The pops of btcd's RV64 opcodeCheckMultiSig

  The opcode takes every operand off the main stack with nipN or with PopInt.
  Both routines write the depth of the stack and nothing else that the opcode
  uses.

  Checked claims:
  * nipN returns the slice of the top operand.
  * PopInt returns the number in the top operand.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Operand Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {a : StackArea}
  {c : Call} {cur : SigParse.Cursor} {index e i d : Nat} {flags : Script.Flags}
  {script : List UInt8} {start m heap : Memory} {x : Item} {s : State}

/-- The slot of an operand still holds its slice. -/
theorem _root_.BtcLean.Impl.ISA.Multisig.Operand.now {main g : Word}
    (row : Operand p I main start d x) (f : GoFrame p H a g I start m) :
    SliceAt m (StackPush.slot main d) x.ptr (word x.bytes.length) (word x.cap) := by
  obtain ⟨one, two, three⟩ := row.slice
  have own := row.slot.mono fun _ h => h.2
  exact ⟨(f.read (own.field 0 8 (by decide))).trans one,
    (f.read (own.field 8 8 (by decide))).trans two,
    (f.read (own.field 16 8 (by decide))).trans three⟩

/-- Every operand of a full stack is ready. -/
theorem Env.operand (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e a c cur script) (at_ : c.items[i]? = some x) :
    Operand p I c.main start (c.below + i) x := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have := frame.height
  exact ⟨by omega, (env.rows i x at_).1, (env.rows i x at_).2,
    env.items x (List.mem_of_getElem? at_)⟩

/-- The slots of the main stack are aligned. -/
theorem Base.slot_even (env : Base p I c start) (d : Nat) :
    (StackPush.slot c.main d).toNat % 8 = 0 := by
  have := env.even
  rw [StackPush.slot, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The two written words are aligned and can be written. -/
theorem Base.update (env : Base p I c start) {off : Nat}
    (fits : off + 8 ≤ 440) (even : off % 8 = 0) :
    DataAccess p.writable (c.vm + BitVec.ofNat 64 off) 8 := by
  refine ⟨?_, env.engine.2.1.field off 8 fits⟩
  have lined := env.engine.2.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The stack bound of the goroutine lies below the frames of a callee. -/
theorem guard_low (f : GoFrame p H a c.thread I start m) {k : Nat} (deep : k ≤ a.depth) :
    (readLE m (c.thread + 16) 8).toNat ≤ (a.sp - word k).toNat := by
  have low := f.held.deep
  have bound := f.bound
  rw [f.read f.guard.2.2, StackArea.below_nat (by omega)]
  omega

/-- nipN takes the top operand off the main stack. -/
theorem Base.nip (env : Base p I c start)
    (f : GoFrame p H a c.thread I start s.mem) (frame : Frame H S V e a c cur script)
    (row : Operand p I c.main start d x)
    (depth : readLE s.mem (c.vm + 296) 8 = word (d + 1))
    (pc : s.pc = btcdRV64NipNBase) {link : Word} (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = a.sp) (thread : s.regs 27 = c.thread)
    (arg : s.regs 10 = c.vm + 288)
    (zero : s.regs 11 = 0) :
    CheckedArrives p s (fun t => t.pc = link ∧ t.regs 2 = a.sp ∧ t.regs 27 = c.thread ∧
      t.regs 10 = x.ptr ∧ t.regs 11 = word x.bytes.length ∧ t.regs 12 = word x.cap ∧
      t.regs 13 = 0 ∧ GoSpent H a.sp [(c.vm + 296, 8)] 0 s.mem t.mem ∧
      readLE t.mem (c.vm + 296) 8 = word d) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at f depth pc back stack thread arg zero
  subst pc back
  have nip : (btcdRV64NipNBase, btcdRV64NipN) ∈ texts := by simp [texts]
  have code := env.text _ nip
  have deep : 136 ≤ a.depth := by have := frame.deep; omega
  have low := f.held.deep
  have align := f.aligned
  have write : Span p.writable (a.sp - word 136) 136 :=
    f.held.low f.held.write deep (by omega)
  have read : Span p.readable (a.sp - word 136) 136 := f.held.low f.held.read deep (by omega)
  have top : a.sp - word 136 + 136 = a.sp := BitVec.sub_add_cancel _ _
  have base := StackArea.below_nat (sp := a.sp) (k := 136) (by omega)
  have span := row.slot
  have lined := env.slot_even d
  have pops : c.vm + 288 + 8 = c.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have room := guard_low f (k := 136) deep
  have done := OpCheckSig.returns_arrive (Execute.nipTop (r := r) (sp := a.sp - word 136)
    (vm := c.vm + 288) (main := c.main) (d := d) (row.few) (code.now f) code.1
    (Deletion.codeApart write code.1.2) write (by omega)
    ⟨by omega, by simpa using read.field 0 8 (by decide)⟩ (stack.trans top.symm)
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by
      rw [thread]
      refine Nat.lt_of_le_of_lt room ?_
      rw [show a.sp - word 136 + 128 = a.sp - word 8 by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        base, StackArea.below_nat (by omega)]
      omega)
    (env.engine.1.field 288 24 (by decide)) (env.update (off := 288) (by decide) rfl).1
    (by rw [pops]; exact env.update (off := 296) (by decide) rfl) (span.mono fun _ h => h.1) lined
    (f.held.apart_low (frame.engine.field 288 24 (by decide)) deep (by omega))
    (f.held.apart_low (span.mono fun _ h => f.off _ h.2) deep (by omega)) arg zero even
    ((f.read (env.fixed.1.field 288 8 (by decide))).trans env.header.1)
    (by rw [pops]; exact depth) (row.now f))
  obtain ⟨t, path, tpc, tsp, tg, tm, t10, t11, t12, t13, -⟩ := done
  refine ⟨t, path, tpc, tsp.trans stack, tg.trans thread, t10, t11, t12, t13, ?_, ?_⟩
  · refine GoSpent.changed (k := 136) (n := 8) f ?_ deep (by decide) fun y mine r one =>
      frame.free y mine r (by simp only [gaps, List.mem_cons] at one ⊢; tauto)
    rw [tm, Execute.nippedAt, pops]
    exact (Changes.store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _).trans
      (.store (off := 0) (width := 8) (.tail _ (.head _)) (by decide) (by simp) _ _)
  rw [tm, Execute.nippedAt, pops]
  exact Scan.read_eight _ _ _

/-- PopInt takes the top operand off the main stack and returns its number. -/
theorem Base.popInt (env : Base p I c start)
    (f : GoFrame p H a c.thread I start s.mem) (frame : Frame H S V e a c cur script)
    (top : 16 ≤ a.top) (row : Operand p I c.main start d x) (few : x.bytes.length ≤ 4)
    (depth : readLE s.mem (c.vm + 296) 8 = word (d + 1))
    (pc : s.pc = btcdRV64StackPopIntBase) {link : Word} (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = a.sp) (thread : s.regs 27 = c.thread)
    (arg : s.regs 10 = c.vm + 288) :
    CheckedArrives p s (fun t => t.pc = link ∧ t.regs 2 = a.sp ∧ t.regs 27 = c.thread ∧
      t.regs 10 = BitVec.ofInt 64 (Script.ScriptNum.decode x.bytes) ∧ t.regs 11 = 0 ∧
      GoSpent H a.sp [(a.sp + word 8, 8), (c.vm + 296, 8)] 0 s.mem t.mem ∧
      readLE t.mem (c.vm + 296) 8 = word d) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at f depth pc back stack thread arg
  subst pc back
  have deep : 184 ≤ a.depth := by have := frame.deep; omega
  have low := f.held.deep
  have align := f.aligned
  have base := StackArea.below_nat (sp := a.sp) (k := 184) (by omega)
  have upper : a.sp - word 184 + 192 = a.sp + word 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have pops : c.vm + 288 + 8 = c.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have span := row.slot
  have lined := env.slot_even d
  have clear {b : Word} {n : Nat} (own : Span I b n) :
      Clear (ScriptNumber.popWrites (a.sp - word 184) (c.vm + 288)) b n := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact f.held.apart_low (own.mono f.off) deep (by omega)
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [upper]
      exact f.apart own (by omega)
    obtain rfl := List.mem_singleton.mp mem
    rw [pops]
    exact fun j hj => env.gap _ (own.2 j hj) _ (.head _)
  have done := OpCheckSig.returns_arrive (ScriptNumber.popInt_run (r := r) (m := m)
    (low := a.sp - word 184) (pops := c.vm + 288) (main := c.main) (d := d)
    (bytes := x.bytes) (value := x.ptr) (cap := word x.cap)
    (fun t mem => by
      have mine : t ∈ texts := by
        simp only [ScriptNumber.popTexts, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> simp [texts]
      exact ⟨(env.text t mine).1, (env.text t mine).now f⟩)
    (stack.trans (BitVec.sub_add_cancel _ _).symm) even arg
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by rw [thread]; exact clear f.guard.2.2)
    (by
      rw [thread]
      have bound := f.bound
      have := frame.deep
      rw [f.read f.guard.2.2, base]
      omega)
    (f.held.low f.held.read deep (by omega)) (f.held.low f.held.write deep (by omega))
    (by omega) (env.engine.1.field 288 32 (by decide))
    (env.update (off := 288) (by decide) rfl).1
    (by rw [pops]; exact env.update (off := 296) (by decide) rfl)
    (f.held.apart_low (frame.engine.field 288 32 (by decide)) deep (by omega))
    (by
      have at_ : c.vm + 288 + 24 = c.vm + 312 := by rw [BitVec.add_assoc]; rfl
      have own : Span I (c.vm + 312) 1 := by
        have := env.fixed.2.1.field 8 1 (by decide)
        rwa [BitVec.add_assoc] at this
      rw [at_]
      exact (f.read own).trans env.lax)
    (row.few) ((f.read (env.fixed.1.field 288 8 (by decide))).trans env.header.1)
    (by rw [pops]; exact depth) (row.now f) (span.mono fun _ h => h.1) lined
    (clear (span.mono fun _ h => h.2)) few
    (by
      obtain ⟨own, bytes, -⟩ := row.item
      exact ⟨own.mono fun _ h => h.1, clear (own.mono fun _ h => h.2), fun j hj =>
        (f.same _ (own.2 j hj).2).trans (bytes j hj)⟩))
  obtain ⟨t, path, tpc, tsp, tg, t10, t11, writes, left⟩ := done
  refine ⟨t, path, tpc, tsp.trans (BitVec.sub_add_cancel _ _), tg.trans thread, t10, t11, ?_, ?_⟩
  · refine GoSpent.changed (k := 184) (n := 184) f ?_ deep le_rfl fun y mine r one => ?_
    · rw [ScriptNumber.popWrites, upper, pops] at writes
      exact writes
    rcases List.mem_cons.mp one with rfl | one
    · exact f.held.off_high (f.held.records y mine) (by omega)
    exact frame.free y mine r (by simp only [gaps, List.mem_cons] at one ⊢; tauto)
  rwa [pops] at left

end BtcLean.Impl.ISA.RV64.Multisig
