import BtcLean.Impl.ISA.X86.EvalCheckSigArguments
import BtcLean.Impl.ISA.X86.EvalCheckSigFrame
import BtcLean.Impl.ISA.X86.EvalCheckSigRequest
import BtcLean.Impl.ISA.X86.VerifyStackDirection
import BtcLean.Impl.ISA.X86.VerifyStackHandled

/-!
  # OP_CHECKSIG after a pushed key on x86-64

  The handler of OP_CHECKSIG finds the signature of the unlocking script and
  the key that the locking script pushed. This module follows the handler to
  the entry of EvalChecksig and collects what that function needs.

  Checked claims:
  * The handler passes the locking script, the flags and both operands on.
  * Both operands stay on the verifier's stack.
  * Everything outside the two interpreter frames keeps its value.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (headers Earlier reader)
open VerifyWitness (low)
open KeyHash (flagMemory flagRegisters)
open StackItems (Items)
open Eval (InputSlots)
open Eval.CheckSig (atCall atCallRead)

variable {flags : Script.Flags} {pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {s c z : State} {p q : Word} {array : Word}
  {capacity next room : Nat}

/-- The entry of EvalChecksig, with the operands at `p` and `q`. -/
structure AtCheckSig (flags : Script.Flags) (pk signature key : List UInt8) (p q : Word)
    (next : Nat) (s z t : State) : Prop where
  /-- No service is called between the handler and the helper. -/
  trace : CheckedTrace permissions z t
  /-- The target is the linked helper. -/
  pc : t.pc = coreAMD64EvalCheckSigBase
  /-- The handler's stores determine the memory. -/
  mem : t.mem = atCall z.mem sp (headers next)
  /-- The thread base is unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- The interpreter's frame and script object stay in their registers. -/
  frame : t.regs 5 = sp + 1840 ∧ t.regs 12 = registers 6
  /-- The stack pointer addresses the return link. -/
  top : t.regs 4 = sp - 40
  /-- The first two arguments are the vectors of the signature and the key. -/
  vectors : t.regs 7 = headers next ∧ t.regs 6 = headers next + 24
  /-- The script code is the whole locking script. -/
  script : t.regs 2 = data ∧ t.regs 1 = data + word pk.length
  /-- R8 addresses the execution data. -/
  context : t.regs 8 = sp + 2304
  /-- R9 holds the flag word. -/
  mask : t.regs 9 = (Spend.coreFlagWord flags).zeroExtend 64
  /-- The link points to the instruction after the call. -/
  link : readLE t.mem (sp - 40) 8 = coreAMD64EvalScriptBase + 13704
  /-- The checker is the first argument on the stack. -/
  checker : readLE t.mem (sp - 32) 8 = registers 8
  /-- The signature version is zero. -/
  version : readLE t.mem (sp - 24) 8 = 0
  /-- The status goes to the caller's error word. -/
  status : readLE t.mem (sp - 16) 8 = registers 9
  /-- The decision goes to the interpreter's frame. -/
  out : readLE t.mem (sp - 8) 8 = sp + 178
  /-- The decision starts as success. -/
  one : readLE t.mem (sp + 178) 1 = 1
  /-- The two operands are on the verifier's stack. -/
  stack : MainStack permissions lockLive t.mem sp (headers next) next [(p, signature), (q, key)]
  /-- Memory outside both frames and the stack header is that of the locking
  interpreter's entry. -/
  reads : ∀ a n, Eval.Numeric.Outside lockLive low (sp + 1984) a n → DisjointRead sp 1848 a n →
    DisjointRead (sp - 40) 40 a n → readLE t.mem a n =
      readLE (Eval.pending (registers 9) (sp + 2304) s.mem) a n
  /-- The linked images are intact. -/
  mapped : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code s.mem →
    UserSpan permissions.executable a code.size → Span lockLive a code.size → Mapped a code t.mem

/-- The handler of OP_CHECKSIG passes both operands to EvalChecksig. -/
theorem Lock.checkSig (h : Lock flags pk capacity [(p, signature)] m s)
    (at' : Handled flags pk token capacity [(p, signature)] next s c z) :
    ∃ t, AtCheckSig flags pk signature token.data p (Core.SequencePool.payload 1) next s z t := by
  have start : (⟨coreAMD64EvalScriptBase + 3420, z.regs, z.flags, z.mem, z.fsBase⟩
      : State) = z := by
    rw [← at'.pc]
  have frame := at'.point.frame
  obtain ⟨_, _, _, _, _, dst, obj, bits, checkerReg, _, record, _⟩ := h.call
  obtain ⟨rsp, rbp, twelve⟩ := at'.regs
  have cell (off : Word) (n : Nat) (fit : off.toNat + n ≤ 1856)
      (gap : off.toNat + n ≤ 100 ∨ 104 ≤ off.toNat) :
      readLE z.mem (sp + off) n = readLE c.mem (sp + off) n := by
    rw [at'.mem, Eval.charge]
    refine DisjointRead.read_store (DisjointRead.atOffsets sp ?_) _ _
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    norm_num
    omega
  have main : readLE z.mem (sp + 160#64) 8 = sp + 1984#64 :=
    (cell _ _ (by decide) (by decide)).trans (frame.stack.trans dst)
  have far {a : Word} {n : Nat} (gap : DisjointRead (sp + 100#64) 4 a n) :
      readLE z.mem a n = readLE c.mem a n := by
    rw [at'.mem, Eval.charge, gap.read_store]
  have head : Core.Output.Header z.mem (sp + 1984#64) (headers next) (headers next + 48)
      (headers next + word (24 * next)) := by
    have old := at'.point.head
    rw [dst] at old
    exact old.after fun i hi => far
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (sp + 100#64) 4 (sp + 1984#64) 24).field i 8 hi)
  have code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript c.mem := by
    exact frame.mapped (by simpa using h.program.ready.1)
      (executable (by decide) (by decide +kernel))
      ((held (by decide +kernel)).mono moreLive)
  have run := Eval.CheckSig.request (f := z.flags) (fs := z.fsBase)
    (Eval.preserve at'.dispatch code (executable (by decide) (by decide +kernel)))
    (executable (by decide) (by decide +kernel)) rsp rbp (readable (by decide))
    (writable (by decide) (by decide)) (writable (by decide) (by decide)) main
    (readable (by decide)) head
  rw [start] at run
  obtain ⟨_, t, trace, pc, mem, fs, top, frame', script, first, second, begin, last, context,
    mask⟩ := run
  have step : CheckedTrace permissions z t := trace
  obtain ⟨_, b, _, placed, more⟩ := at'.path
  have clear : t.directionFlag = false := step.direction.trans (at'.dispatch.direction.trans
    (more.direction.trans (placed_direction placed)))
  obtain ⟨checkerAt, recordAt, origin, flagAt⟩ := at'.slots
  obtain ⟨link, checker, version, status, out, one⟩ :=
    Eval.CheckSig.arguments z.mem sp (headers next)
  refine ⟨t, step, pc, mem, fs.trans at'.tls, clear, ⟨frame', script.trans (twelve.trans obj)⟩, top,
    ⟨first, second⟩, ⟨begin.trans origin, last.trans ?_⟩, context.trans (recordAt.trans record),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cell _ _ (by decide) (by decide)).trans frame.last
  · rw [mask, flagAt, h.flagsWord]
  all_goals try rw [mem]
  · exact link
  · exact checker.trans (checkerAt.trans checkerReg)
  · rw [version, Eval.CheckSig.versionWord, cell _ _ (by decide) (by decide), frame.version]
    rfl
  · exact status.trans ((cell _ _ (by decide) (by decide)).trans frame.slot)
  · exact out
  · exact one
  · have stored := at'.point.storage
    have old : MainStack permissions lockLive c.mem sp (headers next) next
        [(p, signature), (Core.SequencePool.payload 1, token.data)] :=
      ⟨by simp, stored.fits, by have := at'.point.head; rwa [dst] at this, stored.stored⟩
    have now : MainStack permissions lockLive z.mem sp (headers next) next
        [(p, signature), (Core.SequencePool.payload 1, token.data)] :=
      old.after head fun a n clear => far (clear _ _ ((held (by decide)).mono moreLive))
    refine now.after (now.header.after fun i hi => ?_) fun a n clear => ?_
    · exact atCallRead _ _
        ((separate (by decide) (by decide) (by decide) :
          DisjointRead (sp - 40) 40 (sp + 1984#64) 24).field i 8 hi)
        ((DisjointRead.atOffsets sp (by decide) :
          DisjointRead (sp + 56) 8 (sp + 1984#64) 24).field i 8 hi)
        ((DisjointRead.atOffsets sp (by decide) :
          DisjointRead (sp + 178) 1 (sp + 1984#64) 24).field i 8 hi)
    exact atCallRead _ _ (clear _ _ ((held (by decide)).mono moreLive))
      (clear _ _ ((held (by decide)).mono moreLive))
      (clear _ _ ((held (by decide)).mono moreLive))
  · intro a n outside inner link
    rw [atCallRead _ _ link (by simpa [word] using inner.storeField 56 8 (by decide))
      (by simpa [word] using inner.storeField 178 1 (by decide)),
      far (by simpa [word] using inner.storeField 100 4 (by decide))]
    rw [← record]
    exact frame.prior a n (by rw [dst]; exact outside) inner
  intro a code old exec span
  have here := frame.mapped old exec span
  rw [← mem]
  exact Eval.preserve step (Eval.preserve at'.dispatch here exec) exec

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
