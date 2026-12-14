import BtcLean.Impl.ISA.X86.VerifySuffix

/-!
  # The x86-64 numeric push from verifier entry

  The verifier sets up the main stack and the execution data. The
  linked serializer and insertion helper share a return word below
  the interpreter frame. Each CALL sets the return word to its own
  continuation address.

  Checked claims:
  * The initialized empty stack provides the three null pointers.
  * The table, code and guard survive the unlocking script.
  * Either call on an empty stack has the concrete resources used by the push.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Stable serializerLive pushLink arguments LiveExit Positive helpersAfter)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {live : Word → Prop} {r : Nat → Word}
  {sp low fs err canary bias a : Word} {n : Nat} {s t : State}

/-- Entry resources for the number serializer and the first stack push.
The verifier itself supplies the empty main vector and caller saves. -/
structure PushInputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (base sp low fs canary : Word) (r : Nat → Word) (n : Nat) : Prop where
  /-- Both allocations preserve the interpreter. -/
  image : Span live base coreAMD64EvalScript.size
  /-- The loaded table contains the 108 signed displacements. -/
  table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m
  /-- The selected entry is readable. -/
  read : UserSpan p.readable
    (base + 1094 + 0x45e312#64 + BitVec.ofNat 64 (4 * (n + 1))) 4
  /-- The caller and the reader leave the table intact. -/
  tableSafe : Outside sp (r 9) (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size ∧
    DisjointRead (sp - 96) 96 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size
  /-- The serializer stack, including the link, occupies the preceding 136 bytes. -/
  depth : sp = low + 136
  /-- Both calls can push their return addresses. -/
  write : UserSpan p.writable (sp - 8) 8
  /-- The first call creates the one-byte payload in a temporary vector. -/
  number : Number.Inputs p (serializerLive live low) (pushLink m low (base + 1094 + 1159))
    (arguments r low (sp + 352#64) (BitVec.ofNat 64 n)) (base + 1094 + -0x726) low fs canary
  /-- The temporary and helper frames avoid the fields needed for the move. -/
  safe : Stable live (base + 1094) low (sp + 352#64) (sp + 1984) fs (sp + 160#64)
  /-- The second call moves that temporary into the main stack. -/
  move : StackMove.Inputs p live (pushLink m low (base + 1094 + 1174))
    (arguments r low (sp + 1984) (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary

/-- Every byte of a disjoint linked data array survives the verifier prefix. -/
theorem Preserved.mapped {code : Array (BitVec 8)} (keep : Preserved sp err m heap)
    (safe : Outside sp err a code.size) (image : Mapped a code m) : Mapped a code heap :=
  fun i hi => (keep.byte safe hi).trans (image i hi)

/-- The three null pointers of the verifier's main stack form an
empty vector header at the address passed to the interpreter. -/
theorem Stacks.empty (vectors : Stacks sp m) :
    Output.Header m (sp + 1984) 0 0 0 := by
  rw [Output.Header, BitVec.add_assoc, BitVec.add_assoc]
  exact ⟨vectors.2.1, vectors.2.2.1, vectors.2.2.2.1⟩

/-- The caller's vector is above the interpreter frame and the optional
error word lies outside both. -/
theorem liveExit {base : Word} (image : Span live base coreAMD64EvalScript.size)
    (frame : Span live sp 2640) (slot : Status p sp err)
    (keep : err ≠ 0 → Span live err 4) : LiveExit live base sp (sp + 1984) err := by
  refine ⟨image, by simpa using frame.field 0 1856 (by decide), ?_,
    fun nz => ⟨keep nz, (slot nz).2.field 1984 24 (by decide)⟩⟩
  apply DisjointRead.flip
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  change 1856 ≤ (1984 + i % 2 ^ 64) % 2 ^ 64
  omega

/-- At either call the interpreter receives the actual empty header, saved guard
and helper inputs from the original verifier entry. -/
theorem PushInputs.forCall {link obj script : Word}
    (h : PushInputs p live s.mem (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (frame : Span live sp 2640) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (path : CheckedTrace p s t) (same : Preserved sp (r 9) s.mem t.mem)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r link script obj t)
    (record : Object obj) (vectors : Stacks sp t.mem) :
    Positive p live t.mem t.regs (bias + coreAMD64EvalScriptBase) sp low fs (r 9) canary n := by
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, data, _⟩ := call
  have table := h.tableSafe.1
  obtain ⟨number, move⟩ :=
    helpersAfter path h.depth h.write h.safe.key.2.1 (same _ _ ctx.away) h.number h.move
  refine ⟨?_, same.mapped table h.table, h.read, ⟨⟨stackPrefix table.1 (by decide), ?_⟩,
    h.tableSafe.2⟩, h.depth, h.write, number, ?_, ?_, ?_, ?_⟩
  · rw [dst]
    exact liveExit h.image frame ctx.status keep
  · rw [data]
    exact outside_outputs table record
  · rw [dst]
    exact h.safe
  · rw [dst]
    exact move
  · rw [dst]
    exact vectors.empty
  · rw [dst, data]
    refine ⟨?_, ?_, fun nz => (ctx.status nz).2.field 1984 24 (by decide)⟩
    all_goals rcases record with rfl | rfl
    all_goals
      rw [BitVec.add_assoc]
      apply DisjointRead.atOffsets
      decide

/-- The interpreter receives the actual empty header, saved guard
and helper inputs from the original verifier entry. -/
theorem PushInputs.positive
    (h : PushInputs p live s.mem (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (frame : Span live sp 2640) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Positive p live t.mem t.regs (bias + coreAMD64EvalScriptBase) sp low fs (r 9) canary n :=
  h.forCall ctx frame keep path start.2.1 start.1 (.inr rfl) start.2.2.2.2.1

end BtcLean.Impl.ISA.X86.Verify
