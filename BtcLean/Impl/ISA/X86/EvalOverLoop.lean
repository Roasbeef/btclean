import BtcLean.Impl.ISA.X86.EvalNopLoop

/-!
  # Reading the first over-limit OP_NOP on x86-64

  The linked reader consumes all 202 OP_NOPs. Only the first
  201 return through the dispatch table to the stack limit.

  Checked claims:
  * The final reader call leaves the opcode count at 201 and
    returns OP_NOP with the represented singleton intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word}
  {f : Flags} {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {response : State → Option State}
  {holds : Memory → Prop} {s t : State}

namespace Copy

/-- A 202-byte OP_NOP suffix reaches the final reader return with
OP_NOP in the opcode slot and exactly 201 preceding operations. -/
theorem ItemSite.readOverLimit
    (site : ItemSite holds p live r m base low sp fs err ret data stop fresh 0 s)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate 202 97))
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data (op :: List.replicate 202 97).length) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + 533 ∧ t.fsBase = fs ∧
      Live sp (r 6) t.regs ∧ t.regs 0 = 1 ∧
      ItemFrame holds p live r m base low sp fs err ret stop fresh t.mem ∧
      readLE t.mem (sp + 184#64) 8 = stop ∧ readLE t.mem (sp + 180#64) 4 = 97 ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = 201 := by
  have rest (k : Nat) (bound : k ≤ 201) :
      (op :: List.replicate 202 97).drop (k + 1) = 97 :: List.replicate (201 - k) 97 := by
    rw [List.drop_succ_cons, List.drop_replicate,
      show 202 - k = (201 - k) + 1 by omega, List.replicate_succ]
  have prefixRun (k : Nat) (bound : k ≤ 201) : ∃ t, CheckedTrace p s t ∧
      ItemSite holds p live r m base low sp fs err ret data stop fresh k t := by
    induction k with
    | zero => exact ⟨s, .refl, site⟩
    | succ k ih =>
      obtain ⟨t, path, cur⟩ := ih (by omega)
      obtain ⟨_, u, step, next⟩ :=
        cur.next prog reserved env inputs (by simp; omega) (rest k (by omega)) (by omega)
      exact ⟨u, path.trans step, next⟩
  obtain ⟨u, path, cur⟩ := prefixRun 201 le_rfl
  obtain ⟨_, t, read, pc, tls, regs, ok, frame, cursor, opcode, count⟩ :=
    cur.readNop prog reserved env inputs (by simp) (rest 201 le_rfl)
  refine ⟨t, path.trans read, pc, tls, regs, ok, frame, ?_, opcode, count⟩
  have length : (op :: List.replicate 202 97).length = 201 + 2 := by simp
  rw [cursor, ← length, ← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]

end Copy

end BtcLean.Impl.ISA.X86.Eval
