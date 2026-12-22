import RattleMemoryMove
import RattleDecisions

/-!
  # The stack read and control transfer at a near return

  The linked RET instruction pops the caller address. The 64-bit
  stack pointer increases by eight and all other registers survive.
  With the shadow stack inactive, the return issues one addressed
  load and one instruction-stream fence.

  Checked claims:
  * The saved return address is fetched from the shared readable stack.
  * The two machines pop the same word and resume at the same PC.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s : State} {r : Regs} {permit : Word → Prop}

/-- The flat x86-64 mode selects a 64-bit stack pointer. -/
theorem stackBits64 (flat : Flat r) : Sem.stackBits r = 64 := by
  rw [Sem.stackBits, Regs.in64BitMode, flat.1]
  rfl

private theorem stackAddress (e : Sem.Env) (flat : Flat r) :
    Sem.stackOffset 0#64 e r = .ret (r.gpr.get .rsp, r) := by
  unfold Sem.stackOffset
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), stackBits64 flat]
  simp [Bits.slice, Bits.zext]
  rfl

/-- Moving the flat stack adds the given delta to RSP and keeps all other registers. -/
theorem moveStack64 (e : Sem.Env) (flat : Flat r) (delta : Word) :
    Sem.moveStack delta e r = .ret ((), { r with
      gpr := r.gpr.set .rsp (r.gpr.get .rsp + delta) }) := by
  change Sem.setStack (r.gpr.get .rsp + delta) e r = _
  unfold Sem.setStack
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl)]
  simp only [stackBits64 flat]
  let x := Bits.splice (r.gpr.get .rsp) 0 (Bits.slice (r.gpr.get .rsp + delta) 0 (Sem.stackBits r))
  change Prog.ret ((), { r with gpr := r.gpr.set .rsp x }) = _
  unfold x
  have splice (x y : Word) : Bits.splice x 0 (Bits.slice y 0 64) = y := by
    simp [Bits.splice, Bits.slice, Bits.zext, ← BitVec.xor_assoc]
  rw [stackBits64 flat, splice]

private theorem moveStack_zero (e : Sem.Env) (flat : Flat r) :
    Sem.moveStack 0 e r = .ret ((), r) := by
  have keep : r.gpr.set .rsp (r.gpr.get .rsp) = r.gpr := by
    apply Table.ext
    intro g
    rw [Table.get_set]
    by_cases eq : g = .rsp <;> simp [eq]
  rw [moveStack64 e flat, show r.gpr.get .rsp + 0 = r.gpr.get .rsp from BitVec.add_zero _, keep]

/-- Sequencing a third computation after two programs composes their continuations. -/
theorem program_bind_assoc {α β γ : Type} (tree : Prog α) (f : α → Prog β) (g : β → Prog γ) :
    (tree.bind f).bind g = tree.bind (fun x => (f x).bind g) := by
  induction tree with
  | ret x => rfl
  | exit e => rfl
  | ask req k ih => simp only [Prog.bind, ih]

/-- A 64-bit stack pop reads the current word and advances RSP by eight bytes. -/
theorem pop_value (e : Sem.Env) (m : Memory) (flat : Flat r)
    (span : UserSpan permit (r.gpr.get .rsp) 8) (aligned : (r.gpr.get .rsp).toNat % 8 = 0) :
    ReadsAt (Sem.popValue 64 e r) m (r.gpr.get .rsp) 8
      (.ret (readLE m (r.gpr.get .rsp) 8,
        { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8) })) := by
  have loc := locate_aligned e flat (seg := .ss) (.inr rfl) (.inr rfl) span aligned .read
  have load := loc.load e m 64 (.inr rfl) rfl
  let finish : BitVec 64 × Regs → Prog (BitVec 64 × Regs) :=
    fun x => (Sem.moveStack 8 e x.2).bind fun y => .ret (x.1, y.2)
  have full := load.bind finish
  have step (v : Word) : (Prog.ret (v, r)).bind finish =
      .ret (v, { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8) }) := by
    change (Sem.moveStack 8 e r).bind _ = _
    rw [moveStack64 e flat]
    rfl
  rw [step] at full
  rw [program_bind_assoc] at full
  unfold Sem.popValue
  rw [bind_ret _ (stackAddress e flat)]
  exact full

private theorem pop_return (e : Sem.Env) (m : Memory) (flat : Flat r)
    (noShadow : r.shadowActive = false)
    (span : UserSpan permit (r.gpr.get .rsp) 8) (aligned : (r.gpr.get .rsp).toNat % 8 = 0) :
    ReadsAt (popReturn .b64 e r) m (r.gpr.get .rsp) 8
      (.ret (readLE m (r.gpr.get .rsp) 8,
        { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8) })) := by
  unfold popReturn
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), noShadow]
  exact pop_value e m flat span aligned

/-- With an inactive shadow stack, near RET loads the target from
the stack, issues the required fence and advances RSP exactly once. -/
theorem dispatch_ret (e : Sem.Env) (m : Memory) (flat : Flat r)
    (noShadow : r.shadowActive = false)
    (span : UserSpan permit (r.gpr.get .rsp) 8) (aligned : (r.gpr.get .rsp).toNat % 8 = 0)
    (target : (readLE m (r.gpr.get .rsp) 8).toNat < 2 ^ 47) :
    let q := { r with
      rip := readLE m (r.gpr.get .rsp) 8
      gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8) }
    ReadsAt ((Instr.branch (.ret .b64 0)).dispatch e r) m (r.gpr.get .rsp) 8
      (.ask (.fence .discardRewritten) (fun _ => .ret ((), q))) := by
  intro q
  let next : Word × Regs → Prog (Unit × Regs) := fun x =>
    (Sem.jump x.1 e x.2).bind (fun y => Sem.moveStack 0 e y.2)
  have h := (pop_return e m flat noShadow span aligned).bind next
  let t := { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8) }
  let ip := readLE m (r.gpr.get .rsp) 8
  have step : (Prog.ret (ip, t)).bind next =
      .ask (.fence .discardRewritten) (fun _ => .ret ((), q)) := by
    change (Sem.jump ip e t).bind _ = _
    rw [jump_user e t ip flat.1 (canonical_user t ip target)]
    change Prog.ask (.fence .discardRewritten) (fun _ => Sem.moveStack 0 e q) = _
    rw [moveStack_zero e (r := q) flat]
  rw [step] at h
  exact h

#assert_axioms stackBits64
#assert_axioms moveStack64
#assert_axioms program_bind_assoc
#assert_axioms pop_value
#assert_axioms dispatch_ret

end BtcLean.Impl.ISA.X86.Rattle
