import BtcLean.Impl.ISA.X86.VerifyUnlockHashInputs

/-!
  # Reaching the x86-64 OP_HASH160 handler with a copied key

  The linked table, script object and three stack payloads outlive
  the incremental reader and the counted dispatch.

  Checked claims:
  * After duplicating the key, the checked loop takes the next
    opcode from the same script and enters OP_HASH160.
  * The protected signature, both keys and the unread script survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary move fresh ptr buf data stop array address : Word}
  {live : Word → Prop} {response : State → Option State} {s t u v : State}
  {src endSig : Word} {program tail signature key : List UInt8}
  {items : StackItems.Items} {count : Nat}

open Eval.Dup StackItems
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

variable {old : Word}

private theorem afterLoop
    (lock : LockStack p live bias sp low fs canary data stop r m program old count items s)
    (stack : MainStack p live t.mem sp array 4 (items ++ [(fresh, key)]))
    (writes : Eval.Copy.NopWrites sp t.mem u.mem) :
    MainStack p live u.mem sp array 4 (items ++ [(fresh, key)]) := by
  have env := lock.inputs
  have below : Span live (sp - 96) 96 := by
    rw [Eval.Numeric.readerBase env.copy.depth]
    have h := env.copy.frame.field 24 96 (by decide)
    rw [BitVec.add_assoc] at h
    exact h
  have caller : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  refine stack.after (stack.header.after ?_) ?_
  · intro i hi
    have obj : s.regs 7 = sp + 1984#64 := lock.call.2.2.2.2.2.1
    rw [← obj]
    have above : DisjointRead sp 1848 (s.regs 7) 24 :=
      fun j hj => le_trans (by decide : 1848 ≤ 1856) (env.reserved.away.flip j hj)
    exact writes.externalRead
      ((Eval.Numeric.childGap env.copy.depth env.copy.output.2.2.2).field i 8 hi)
      (above.field i 8 hi)
  intro a k clear
  exact writes.externalRead (clear _ _ below) (clear _ _ caller)

/-- The same locking call supplies the second width-one read, the
linked hash dispatch and three occupied slots at that handler. -/
def HashEntry (p : Permissions) (live : Word → Prop)
    (bias sp low fs canary data stop : Word) (r : Nat → Word) (m : Memory)
    (tail signature key : List UInt8) (old ptr address array fresh : Word) (v t u : State) : Prop :=
  ∃ s,
    LockStack p live bias sp low fs canary data stop r m (118 :: 169 :: tail) old 2
      [(ptr, signature), (address, key)] s ∧
    CheckedTrace p s v ∧
    Eval.Hash.Entered p (bias + coreAMD64EvalScriptBase) sp fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) (data + 2) stop s.regs t.mem u ∧
    MainStack p live u.mem sp array 4 [(ptr, signature), (address, key), (fresh, key)] ∧
    ScriptRange u.mem (data + 2) stop tail

/-- The interpreter keeps the inherited stack intact and dispatches
OP_HASH160 after the checked OP_DUP, with both operations charged. -/
theorem CopiedKey.hashEntry
    (copy : CopiedKey p live response bias move sp low fs canary data stop r m
      (169 :: tail) signature key old ptr address array fresh v t)
    (obj : Protected live low sp (r 9) (r 6) 32)
    (table : DupTable p live m bias sp low (r 9))
    (read : UserSpan p.readable
      (bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64 + 360#64) 4) :
    CheckedArrives p t (HashEntry p live bias sp low fs canary data stop r m
      tail signature key old ptr address array fresh v t) := by
  obtain ⟨s, lock, run, entry, _, kept, done, _, stack, view⟩ := copy
  have reads := lock.readsAfterDup entry.2.2.2.2.1 kept
  obtain ⟨last, reader⟩ := lock.hashInputs run kept reads obj
  have prog := lock.program
  have fits : 1 + (169 :: tail).length ≤ (118 :: 169 :: tail).length := by simp [Nat.add_comm]
  have gap := prog.script.1.field 1 _ fits
  obtain ⟨ok, x, step, decoded⟩ :=
    done.readNext last prog.object.1 prog.size prog.ptr reader view gap (.inr (by decide))
  obtain ⟨image, safe, child, _⟩ := table.atCall lock.frame.1 lock.call
  have lookup : Mapped (bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch t.mem := by
    intro i hi
    have eq := reads _ _ (table.2.1.field i 1 (by omega))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    refine Eq.trans ?_ (image i hi)
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have depth := lock.inputs.copy.depth
  obtain ⟨_, u, jump, entered⟩ := Eval.Hash.enter done step decoded
    reader.key.2.1 lookup (Eval.Numeric.childGap depth child) safe.1 read
  have endAt : data + 1 + 1 = data + 2 := by rw [BitVec.add_assoc]; rfl
  rw [endAt] at entered
  refine ⟨ok, u, step.trans jump, s, lock, run, entered, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, writes⟩ := entered
  have rest := view.drop (k := 1) (by simp)
  change ScriptRange t.mem (data + 1 + 1) stop tail at rest
  rw [endAt] at rest
  refine ⟨afterLoop lock stack writes, rest.after ?_⟩
  have fit : 2 + tail.length ≤ (118 :: 169 :: tail).length := by simp; omega
  intro i hi
  exact writes.byte ((Eval.Numeric.childGap depth lock.inputs.script.2.1).field 2 _ fit)
    (prog.script.1.field 2 _ fit) hi

end BtcLean.Impl.ISA.X86.Verify
