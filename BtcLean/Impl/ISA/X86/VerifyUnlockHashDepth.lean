import BtcLean.Impl.ISA.X86.VerifyUnlockHashInstalled

/-!
  # The x86-64 HASH160 depth check

  The release returns to a short jump into the common stack-limit
  comparison. The actual stack now contains three items, and the
  saved alternate stack remains empty.

  Checked claims:
  * The linked jump and combined limit check reach +723 before
    incrementing the opcode position, leaving the stack untouched.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

variable {released after : State} {a : Word} {n : Nat}

/-- At the common opcode-completion point the main and alternate
depth test has passed, with the script pointer and frame intact. -/
def DepthChecked (after ended : State) : Prop :=
  CheckedTrace permissions after ended ∧ ended.pc = coreAMD64EvalScriptBase + 723 ∧
  ended.mem = after.mem ∧ ended.fsBase = 0x6000 ∧ Eval.Live sp (after.regs 12) ended.regs

/-- The jump at +3093 and linked comparison see three main entries
and zero alternate entries. Execution may advance the opcode position. -/
theorem Released.depth
    (h : Released signature key ptr address array fresh copied released after)
    (ready : Prepared hash signature key ptr address array call copied) :
    ∃ ended, DepthChecked after ended := by
  obtain ⟨r, _, before⟩ := ready.control
  obtain ⟨head, _, exit, _, _, _, arg, _⟩ :=
    before.after (h.retained ready.stack) h.image
  have image := region_mapped h.image 3032 66
  have ex := region_span exit.exec (by decide +kernel : 3032 + 66 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Hash.stackCode_eq] at image ex
  have resume := Eval.Hash.resume (r := after.regs) (f := after.flags) (fs := after.fsBase)
    image ex (by decide)
  rw [← show after.pc = coreAMD64EvalScriptBase + 3032#64 + 61 from h.link] at resume
  obtain ⟨_, s, path, pc, tls, regs, mem⟩ := resume
  have code := region_mapped h.image 0 2048
  have exec := region_span exit.exec (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code exec
  have both := h.header ready.stack
  have limit := Eval.limit (n := 3) (k := 0) (fs := s.fsBase) (f := s.flags)
    code h.regs.1.2.1 exit.access (readable (by decide)) (arg.trans head)
    both.1 both.2.1 exit.alt exit.last (by decide) (by decide)
    (exit.exec.2 8016 (by decide +kernel)).1 exec
  rw [← show s.pc = coreAMD64EvalScriptBase + 638 from pc, ← regs, ← mem] at limit
  obtain ⟨_, t, test, next, same, segment, reg⟩ := limit
  rw [ite_eq_right (by decide)] at next
  exact ⟨t, path.trans test, next, same.trans mem, segment.trans (tls.trans h.regs.2),
    (reg 4 (by decide)).trans ((congrFun regs 4).trans h.regs.1.1),
    (reg 5 (by decide)).trans ((congrFun regs 5).trans h.regs.1.2.1),
    (reg 12 (by decide)).trans (congrFun regs 12)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
