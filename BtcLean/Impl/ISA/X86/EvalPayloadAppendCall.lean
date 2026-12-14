import BtcLean.Impl.ISA.X86.EvalPayloadDispatchText

/-!
  # Dispatching a second x86-64 push

  The temporary vector may contain fewer bytes than its current capacity.
  The loaded end and limit of the singleton stack coincide, so the
  interpreter calls the growth helper at that end iterator.

  Checked claims:
  * Both storage modes reach the same linked insertion call.
  * The caller passes the full stack, old end and reader vector.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old dest : Word} {cap : Nat}
  {loop invoke : State} {suffix : List UInt8}

/-- The actual arguments, saved script pointer and link written by
the checked CALL to the copy helper on a full stack. -/
def AppendCall (base sp low fs stack script last : Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 1094 + -0x677e6 ∧ t.fsBase = fs ∧ t.regs 4 = low + 128#64 ∧
  t.regs 5 = sp + 1840 ∧ t.regs 3 = stack ∧ t.regs 7 = stack ∧ t.regs 6 = last ∧
  t.regs 2 = sp + 288#64 ∧ t.regs 12 = script ∧
  t.mem = pushLink m low (base + 1094 + 1017)

/-- After a second nonempty read the in-limit push branch requests
an insertion at the end of the original singleton allocation. -/
theorem ReadBack.appendCall
    (state : ReadBack p live base sp low fs err ret cursor stop dest fresh ptr
      cap r bytes (op :: tail) m t)
    (env : Inputs p live t.mem r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript t.mem)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520) :
    CheckedArrives p t (AppendCall base sp low fs (r 7) (r 6) (fresh + 24) t.mem) := by
  obtain ⟨pc, rs, flags, mem, thread⟩ := t
  obtain ⟨site, tls, ⟨top, bp, obj⟩, frame, read, _, vec⟩ := state
  dsimp only at site tls top bp obj frame read vec image env
  subst pc thread
  rw [ReadResult, Scan.read, parse] at read
  rw [Output.payload, Scan.read, parse] at vec
  obtain ⟨_, nextFlags, branch, rsp, saved, script, mapped, fetch, write, target⟩ :=
    dispatch (f := flags) image exec access env.copy top bp read.1 frame.version frame.active
      read.2.1 (push parse pos) vec size
  obtain ⟨_, u, path, addr, seg, cur, fp, stack, dst, it, src, prior, out⟩ :=
    Eval.Copy.callCopyFull (f := nextFlags) (fs := fs) mapped rsp saved env.copy.depth
      access write (frame.policy.trans off) frame.stack frame.refs.2.2 env.copy.output.2.1
      frame.header target fetch
  exact ⟨(exec.2 533 (by decide +kernel)).1, u, branch.trans path, addr, seg, cur, fp,
    stack, dst, it, src, prior.trans (script.trans obj), out⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
