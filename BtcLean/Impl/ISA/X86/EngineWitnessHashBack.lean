import BtcLean.Impl.ISA.X86.EngineWitnessHashPublished
import BtcLean.Impl.ISA.X86.ExecuteHashExit

/-!
  # The x86-64 HASH160 returns to Step

  Checked claims:
  * The handler returns nil through dispatchOpcode and executeOpcode.
  * Each actual RET consumes its original caller link. The stack and
    the selected payloads remain live at Step's pending depth check.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {ret post t : State}

/-- The three authenticated return instructions take the nil result
to the Step depth check with the published stack unchanged. -/
structure HashBack (post t : State) : Prop where
  /-- The handler, dispatcher and opcode method return in sequence. -/
  path : ∃ a b, Returns permissions post (· = a) ∧
    a.pc = btcdAMD64DispatchOpcodeBase + 2437 ∧
    Returns permissions a (· = b) ∧ b.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧
    Returns permissions b (· = t)
  /-- Step resumes at its depth check. -/
  pc : t.pc = btcdAMD64EngineStepBase + 331
  /-- The restored stack pointer addresses the Step frame. -/
  top : t.regs 4 = child old + 128
  /-- The restored base pointer addresses the saved caller BP. -/
  base : t.regs 5 = child old + 368
  /-- The goroutine and segment base are unchanged. -/
  thread : t.regs 14 = 0x6000 ∧ t.fsBase = 0
  /-- XMM15 remains zero. -/
  zero : t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- Both words of the returned error interface are nil. -/
  nil : t.regs 0 = 0 ∧ t.regs 3 = 0
  /-- All memory equals the handler's post-publication state. -/
  memory : t.mem = post.mem

/-- The three linked epilogues use the original saved slots and
carry the nil error and unchanged stack to Step. -/
theorem PlacedHash.leave (placed : PlacedHash ret post)
    (stack : PublishedStack m post.mem sig signature key)
    (image : Loaded live old m btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size))
    (code : DispatchImages permissions live old m) :
    ∃ t, HashBack post t ∧ PublishedStack m t.mem sig signature key := by
  have dispatch := code.dispatch.after stack.kept
  have execute := code.execute.after stack.kept
  have slots := stack.links
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨x, a, path, op, jump, prev, rsp, _, g, fs, lo, hi, mem, nil, zero⟩ :=
    leaveHashOpcode (r := post.regs) (f := post.flags) (fs := post.fsBase)
      (image.after stack.kept).1 image.2.1 (readable (by decide)) placed.top slots.base slots.link
  rw [← placed.pc] at path
  obtain ⟨y, b, through, disp, out, here, top, _, th, tls, low, high, same, err, val⟩ :=
    leaveHashDispatch (m := a.mem) (r := a.regs) (f := a.flags) (fs := a.fsBase)
      (by rw [mem]; exact dispatch.1) dispatch.2.1 read rsp
      (by rw [mem]; exact slots.caller) (by rw [mem]; exact slots.opcode)
  rw [← prev] at through
  have still := same.trans mem
  obtain ⟨z, t, last, step, done, pc, top', bp, tg, seg, l, u, final, e, v⟩ :=
    leaveOpcode (m := b.mem) (r := b.regs) (f := b.flags) (fs := b.fsBase)
      (by rw [still]; exact execute.1) execute.2.1 read top
      (by rw [still]; exact slots.frame) (by rw [still]; exact slots.step)
  rw [← here] at last
  refine ⟨t, ⟨⟨a, b, ⟨x, a, path, op, jump, rfl⟩, prev, ⟨y, b, through, disp, out, rfl⟩, here,
    ⟨z, t, last, step, done, rfl⟩⟩, pc, top', bp,
    ⟨tg.trans (th.trans (g.trans placed.thread.1)),
      seg.trans (tls.trans (fs.trans placed.thread.2))⟩,
    ⟨l.trans (low.trans (lo.trans placed.zero.1)), u.trans (high.trans (hi.trans placed.zero.2))⟩,
    ⟨e.trans (err.trans nil), v.trans (val.trans zero)⟩, final.trans still⟩, ?_⟩
  rw [final, still]
  exact stack

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
