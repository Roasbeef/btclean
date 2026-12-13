import BtcLean.Impl.ISA.RV64.GetOpOne

/-!
  # The checked RV64 reader return for one-byte tokens

  GetScriptOp can decode OP_0 and all opcodes above OP_PUSHDATA4
  without allocating or copying bytes. A caller can omit the output
  vector or supply an unallocated one.

  Checked claims:
  * The linked reader returns the Lean token result and exactly advances
    the cursor by one for every represented suffix in this class.
  * The guard, all caller saves and the vector survive the read.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base p : Word} {r : Nat → Word} {m : Memory} {tail : List UInt8}
  {perm : Permissions} {op : UInt8}

private theorem oneByte (kind : op = 0 ∨ 78 < op.toNat) :
    ReadResult (op :: tail) p (p + 1) (word op.toNat) 1 := by
  rcases kind with rfl | high
  · have h := (Payload.direct (op := 0) (tail := tail) (by decide)).complete (p := p)
      (by exact Nat.zero_le _)
    rw [show word (0 : UInt8).toNat = 0#64 by rfl, BitVec.add_zero] at h
    exact h
  · exact ReadResult.single high

/-- The opcode, iterator and success word are explicit at the caller.
The result agrees with Token.read and an optional vector stays empty. -/
def SingleResult (r : Nat → Word) (m : Memory) (p : Word) (op : UInt8)
    (tail : List UInt8) (t : State) : Prop :=
  Returned r m p (op :: tail) t ∧ readLE t.mem (r 10) 8 = p + 1 ∧
  readLE t.mem (r 12) 4 = word op.toNat ∧ t.regs 10 = 1 ∧
  (r 13 ≠ 0 → Output.Header t.mem (r 13) 0 0 0)

/-- The linked reader with an absent or unallocated vector checks all
loads, stores and instruction fetches for OP_0 and any non-push opcode.
It returns the exact one-byte token and restores the original caller. -/
theorem returns_one (entry : (area r).Entry 112 base coreRV64GetOp m p (r 11) (op :: tail))
    (kind : op = 0 ∨ 78 < op.toNat) (access : Access perm (area r) (r 13) p)
    (empty : r 13 ≠ 0 → Output.Header m (r 13) 0 0 0)
    (got : DisjointRead (area r).sp 112 (base + 0x6b153e) 8)
    (guard : (area r).Clear 112 (guardAddress base m) 8)
    (cell : DataAccess perm.readable (base + 0x6b153e#64) 8)
    (valid : DataAccess perm.readable (guardAddress base m) 8)
    (read : Span perm.readable (area r).sp 112)
    (write : Span perm.writable (area r).sp 112)
    (aligned : (area r).sp.toNat % 8 = 0) (link : r 1 &&& ~~~1 = r 1)
    (ex : TextAccess perm base coreRV64GetOp.size) :
    Returns perm ⟨base, r, m⟩ (SingleResult r m p op tail) := by
  obtain ⟨⟨pc, rs, heap⟩, start, dest, same, held, stop, marker⟩ :=
    checkedEnter entry got guard cell valid write aligned ex
  dsimp only at dest same held stop marker
  subst pc heap
  have frame := savedFrame base r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  have vac : r 13 ≠ 0 → Output.Header (saved base r m) (r 13) 0 0 0 := by
    intro nonnull
    have apart := (access.header nonnull).2.2.1
    exact (empty nonnull).after (fun i hi => frame _ _ (apart.field i 8 hi))
  obtain ⟨⟨addr, regs, out⟩, body, atGuard, kept, fields, success⟩ :=
    bodyOne layout access vac held cursor stop marker kind ex
  dsimp only at atGuard kept fields success
  subst addr
  have keep := fields.1.preserved (by decide : 24 ≤ 112) frame
  have leave : Returns perm ⟨base + 222, regs, out⟩ (Left r out (regs 10)) :=
    leaveWithAccess (mode := some perm) regs (layout.mapped fields.1) kept
      (keep _ _ guard) link (fun h fit => entry.slot fields.1 h fit)
      (Need.some.mpr ex) (Need.some.mpr valid) (Need.some.mpr ⟨read, aligned⟩)
  obtain ⟨before, after, run, ret, step, pc, restored, mem, value⟩ := leave
  refine ⟨before, after, start.trans (body.trans run), ret, step, ?_⟩
  rw [SingleResult, Returned, mem, value, success]
  refine ⟨⟨pc, restored, keep, ?_⟩, fields.2.1, fields.2.2, rfl, ?_⟩
  · change ReadResult _ _ (readLE out (area r).iter 8) (readLE out (area r).dst 4) _
    rw [fields.2.1, fields.2.2]
    exact oneByte kind
  · intro present
    obtain ⟨a, b, c⟩ := (access.header present).2.2
    exact (empty present).after (fun i hi =>
      keep _ _ ⟨a.field i 8 hi, b.field i 8 hi, c.field i 8 hi⟩)

end BtcLean.Impl.ISA.RV64.GetOp
