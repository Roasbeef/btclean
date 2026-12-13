import BtcLean.Impl.ISA.X86.GetOpOne
import BtcLean.Impl.ISA.X86.VectorFrame

/-!
  # The checked x86-64 reader return for one-byte tokens

  The six callee saves and one TLS copy use slots in the reader's
  88-byte frame. The link is immediately above that frame.

  Checked claims:
  * The reader enters the body with both output arguments intact,
    preserving its caller outside the private frame.
  * A first OP_0 or any non-push opcode returns the Lean token result
    and the exact new cursor, preserving the optional empty vector.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {base p fs : Word} {r : Nat → Word} {m : Memory} {bytes : List UInt8}
  {perm : Permissions} {f : Flags}

/-- The prologue reads the TLS canary and saves all six registers in
writable slots before setting up the first output store. -/
theorem checkedEnter (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) bytes)
    (guard : (area r).Clear 88 (fs + 40) 8)
    (tls : UserSpan perm.readable (fs + 40) 8)
    (write : UserSpan perm.writable (area r).sp 88)
    (ex : UserSpan perm.executable base coreAMD64GetOp.size) :
    CheckedArrives perm ⟨base, r, f, m, fs⟩ (Entered base fs r m) := by
  have hm := entry.2.2.2.2.1
  have text := entry.2.2.2.1.1
  let sp := (area r).sp
  have stack : r 4 = sp + 88 := (BitVec.sub_add_cancel _ _).symm
  have initial : Framed m m sp 88 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block hm
  iterate 6 x86_save hm text stack write
  rename_i after pushes
  x86_frame stack
  refine ⟨tls, ?_⟩
  erw [pushes _ _ guard.1]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply VectorFrame.resume hm text
  · apply Framed.write (by decide)
    exact pushes
  intro current kept
  x86_block current 46
  exact ⟨(ex.2 46 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

variable {op : UInt8} {tail : List UInt8}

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
def SingleResult (r : Nat → Word) (fs : Word) (m : Memory) (p : Word) (op : UInt8)
    (tail : List UInt8) (t : State) : Prop :=
  Returned r fs m p (op :: tail) t ∧ readLE t.mem (r 7) 8 = p + 1 ∧
  readLE t.mem (r 2) 4 = word op.toNat ∧ t.regs 0 = 1 ∧
  (r 1 ≠ 0 → Output.Header t.mem (r 1) 0 0 0)

/-- For a first OP_0 or an opcode above OP_PUSHDATA4, the linked
reader checks every fetch, load, store and return address, advances by
one byte and restores the caller. It accepts a null vector pointer or
a vector with no allocated storage. -/
theorem returns_one (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) (op :: tail))
    (kind : op = 0 ∨ 78 < op.toNat) (access : Access perm (area r) (r 1) p)
    (empty : r 1 ≠ 0 → Output.Header m (r 1) 0 0 0)
    (guard : (area r).Clear 88 (fs + 40) 8) (caller : (area r).Clear 88 (r 4) 8)
    (tls : UserSpan perm.readable (fs + 40) 8)
    (read : UserSpan perm.readable (area r).sp 96)
    (write : UserSpan perm.writable (area r).sp 88)
    (target : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (ex : UserSpan perm.executable base coreAMD64GetOp.size) :
    Returns perm ⟨base, r, f, m, fs⟩ (SingleResult r fs m p op tail) := by
  obtain ⟨_, ⟨pc, rs, flags, heap, seg⟩, start, dest, same, thread, held, stop, arg⟩ :=
    checkedEnter (f := f) entry guard tls write ex
  dsimp only at dest same thread held stop arg
  subst pc heap seg
  have frame := savedFrame fs r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  have vac : r 1 ≠ 0 → Output.Header (saved fs r m) (r 1) 0 0 0 := by
    intro nonnull
    exact VectorFrame.header frame (access.header nonnull).2.1 (empty nonnull)
  obtain ⟨_, ⟨addr, regs, fl, out, seg⟩, body, atGuard, kept, tlsEq, fields, success⟩ :=
    bodyOne (f := flags) (fs := fs) layout access vac held cursor stop arg kind ex
  dsimp only at atGuard kept tlsEq fields success
  subst addr seg
  have keep := fields.1.preserved (by decide : 24 ≤ 88) frame
  have leave : Returns perm ⟨base + 322, regs, fl, out, fs⟩ (Left r fs m out (regs 0)) :=
    leaveWithAccess (mode := some perm) regs fl (layout.mapped fields.1) kept
      (keep _ _ guard) (keep _ _ caller) (fun h fit => entry.slot fields.1 h fit)
      (Need.some.mpr ex) (Need.some.mpr tls) (Need.some.mpr read) (Need.some.mpr target)
  obtain ⟨before, after, run, ret, step, pc, same, restored, mem, value⟩ := leave
  refine ⟨before, after, start.trans (body.trans run), ret, step, ?_⟩
  rw [SingleResult, Returned, mem, value, success]
  refine ⟨⟨pc, same, restored, keep, ?_⟩, fields.2.1, fields.2.2, rfl, ?_⟩
  · change ReadResult _ _ (readLE out (area r).iter 8) (readLE out (area r).dst 4) _
    rw [fields.2.1, fields.2.2]
    exact oneByte kind
  · intro present
    obtain ⟨a, b, c⟩ := (access.header present).2
    exact (empty present).after (fun i hi =>
      keep _ _ ⟨a.field i 8 hi, b.field i 8 hi, c.field i 8 hi⟩)

end BtcLean.Impl.ISA.X86.GetOp
