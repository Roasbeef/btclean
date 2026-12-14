import BtcLean.Impl.ISA.RV64.EvalNopPrefix
import BtcLean.Impl.ISA.RV64.EvalSuccess

/-!
  # Completing a legal nonempty OP_NOP script on RV64

  The last operation still checks the combined stack limit. The
  cursor now equals the end pointer so the interpreter tests for
  balanced conditionals and returns success.

  Checked claims:
  * Every nonempty run of at most 201 OP_NOPs returns true for
    an initial main stack with at most 1000 elements.
  * The linked interpreter clears the optional error, restores its
    caller and preserves all reads outside the two frames and
    execution fields.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open Numeric (fieldAfterRead mappedAfterRead)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {base sp guard canary data stop : Word} {count : Nat}

/-- Successful completion without allocating work storage preserves
the two-frame invariant and clears the optional status. -/
def Unchanged (r : Nat → Word) (m : Memory) (sp : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧
  ∃ heap, AfterRead r m heap sp ∧ t.mem = clearError (r 16) heap

/-- The last active OP_NOP checks the count and combined stack depth
then returns true through the saved link. The opcode position may differ
from the count when earlier tokens included pushes. -/
theorem finishNop {t : State} {pos : Nat} {saved : Memory}
    (env : NopInputs p m r base sp)
    (safeCode : DisjointRead sp 1744 base EvalImages.coreRV64EvalScript.size)
    (write : Span p.writable sp 1744)
    (decoded : DecodedAt base sp data stop pos count 97 r t)
    (frame : AfterRead r m t.mem sp)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (limit : count < 201) (endPtr : data + 1 = stop) :
    Returns p t (Unchanged r m sp) := by
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨site, ⟨top, gp, tp, stk, _, err⟩, ok, ver, _, active, last, _,
    depth, old, _, cursor, opcode, vec⟩ := decoded
  dsimp only at site top gp tp stk err ok ver active last depth old cursor opcode vec frame exit
  subst pc
  have small : (readLE heap (sp + 320) 8 - readLE heap (sp + 312) 8).toNat ≤ 520 := by
    have bound := vec.2.1
    rw [BitVec.add_assoc] at bound
    rw [vec.1, show readLE heap (sp + 320) 8 = 0 from bound]
    decide
  have table := mappedAfterRead frame env.tableSafe.2 env.tableSafe.1 env.table
  obtain ⟨⟨pc, regs, mem⟩, path, dest, same, keep⟩ :=
    nopToLimit (r := rs) exit.image exit.exec (top.symm ▸ safeCode)
      table (top.symm ▸ env.tableSafe.1.1) env.read (top.symm ▸ exit.access)
      (top.symm ▸ write) (top.symm ▸ exit.aligned) ok ver active
      (top.symm ▸ small) (top.symm ▸ opcode) (top.symm ▸ old) limit
  dsimp only at dest same keep
  rw [top] at same
  subst pc mem
  have live := exit.charge safeCode count
  have safe := frame.charge count
  have inv := mappedAfterRead safe env.invSafe.2 env.invSafe.1 env.inverse
  have addr : base + 460 + 0x2ab2ac#64 = base + 0x2ab478#64 := by
    rw [BitVec.add_assoc]
    rfl
  have field := fieldAfterRead safe env.stackSafe.2 env.stackSafe.1
  obtain ⟨a, n, size, first, finish⟩ := env.depth
  have stack := (keep 9 (by decide)).trans stk
  apply Returns.prepend path
  obtain ⟨before, t, steps, ret, step, target, back, yes, status⟩ :=
    returns_last (regs := regs) (n := n) (a := a) live
      ((keep 2 (by decide)).trans top) ((keep 3 (by decide)).trans gp)
      ((keep 4 (by decide)).trans tp) ((keep 19 (by decide)).trans err)
      (stack.symm ▸ env.stack) (stack.symm ▸ env.aligned) (addr ▸ inv) (addr ▸ env.invRead)
      (by rw [stack]; exact Eq.trans (by simpa using field 0 8 (by decide)) first)
      (by rw [stack]; exact (field 8 8 (by decide)).trans finish)
      size (by
        rw [charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide), cursor, endPtr,
          keep 27 (by decide), last])
      (by rw [charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide), depth])
  exact ⟨before, t, steps, ret, step, target, back, yes, _, safe, status⟩

/-- A nonempty base script of up to 201 OP_NOPs returns true
through the original link without any external call. -/
theorem returns_nops
    (prog : Program p m base sp guard canary r data stop (List.replicate (count + 1) 97))
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data (count + 1)) (limit : count < 201) :
    Returns p ⟨base, r, m⟩ (Unchanged r m sp) := by
  have endPtr : data + word count + 1 = stop := by
    have distance := prog.view.distance
    rw [List.length_replicate, word, BitVec.ofNat_add] at distance
    rw [BitVec.add_assoc, show word count + 1 = stop - data from distance.symm,
      BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨t, run, decoded, frame, _, exit⟩ :=
    afterNops (count := count) (op := 97) (tail := []) prog env apart
      (by simpa using readable) (by rw [List.length_replicate]; omega)
      (List.replicate_succ' ..) (by omega) (.inr (by decide))
  exact Returns.prepend run (finishNop env prog.ready.safe prog.write decoded frame exit
    limit endPtr)

end BtcLean.Impl.ISA.RV64.Eval
