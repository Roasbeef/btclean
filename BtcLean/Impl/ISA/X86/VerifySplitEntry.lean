import BtcLean.Impl.ISA.X86.VerifySplitReady

/-!
  # An x86-64 locking call on one unlocking data push

  Both scripts are present at verifier entry. With verification
  flags clear the verifier passes the original main stack to the
  locking interpreter, even for a false unlocking item.

  Checked claims:
  * A single complete nonempty data push reaches the linked second
    call with the actual stack and untouched locking script.
  * The callee has its own fresh execution record, zero policy
    flags, checked reader inputs and protected return frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

/-- The locking call retains its original scripts, frames and flags
while receiving the separately allocated unlocking payload. -/
structure SplitReady (p : Permissions) (live : Word → Prop)
    (bias sp low fs canary ret data stop : Word) (r : Nat → Word) (m : Memory)
    (fresh ptr : Word) (payload bytes : List UInt8) (u : State) : Prop where
  /-- The main stack is occupied and the backup is empty. -/
  passed : SplitCall p live (bias + coreAMD64VerifyScriptBase) sp low fs canary
    r m fresh ptr payload u
  /-- The original caller has a readable return link. -/
  link : Link p u.mem sp (r 9) ret
  /-- The verifier and interpreter are loaded with initialized guards. -/
  ctx : Context p u.mem bias sp fs (r 9) canary
  /-- The locking script still occupies its original storage. -/
  script : Locking p u.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes
  /-- The next interpreter has the original locking argument and link. -/
  program : Eval.Program p u.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
    (bias + coreAMD64VerifyScriptBase + 523) u.regs data stop bytes
  /-- The reader and insertion helper are available for the next push. -/
  inputs : Eval.Payload.Inputs p live u.mem u.regs (bias + coreAMD64EvalScriptBase)
    sp low fs (r 9) canary data bytes.length
  /-- The execution outputs miss the occupied stack header. -/
  outside : Eval.Outside (r 9) (u.regs 9) (u.regs 7) 24
  /-- The locking script object remains live through the next reader. -/
  object : Eval.Numeric.Outside live low (u.regs 7) (u.regs 6) 32
  /-- Minimal push policy is disabled. -/
  policy : (u.regs 2).truncate 32 &&& 64 = 0
  /-- The next instruction is at the pinned interpreter entry. -/
  state : (⟨bias + coreAMD64EvalScriptBase, u.regs, u.flags, u.mem, fs⟩ : State) = u

/-- With flags clear a nonempty scriptSig push reaches the actual
second EvalScript call with the copied payload, original locking
script, initialized interpreter and verifier's outer frame intact. -/
theorem reachSplitPush {src endSig ret : Word}
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 = 0)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      src endSig (op :: tail))
    (sigSpan : Span live src (op :: tail).length)
    (sigGap : DisjointRead low 136 src (op :: tail).length)
    (sigRead : UserSpan p.readable src (op :: tail).length)
    (pk : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (obj : Span live (r 6) 32) (objGap : DisjointRead low 136 (r 6) 32)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (read : UserSpan p.readable data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (res : Zero p live remaining m bias sp low fs canary r)
    (guards : SavedGuards live bias low)
    (lib : PushLibrary p live response bias move sp low (r 9) m token.data.length)
    (heap : UnlockPushHeap p live response bias move sp low fs r f m token.data.length) :
    ∃ fresh ptr u,
      SplitPath p live response bias move sp low fs canary r f m fresh ptr token.data u ∧
      SplitReady p live bias sp low fs canary ret data stop r m fresh ptr token.data bytes u := by
  obtain ⟨s, t, buf, fresh, ptr, path, start, push⟩ :=
    unlock_payload parse pos bound ctx warm stack off unlock sigSpan sigGap sigRead reader
      res lib heap
  obtain ⟨_, u, later, passed⟩ := push.pass ctx off res path start
  have h : SplitPath p live response bias move sp low fs canary r f m fresh ptr token.data u :=
    ⟨s, t, buf, path, start, push, later, passed⟩
  have now := h.context ctx res guards
  have locking := h.locking res.copy.write pk obj objGap span gap reader
  obtain ⟨prog, policy, atCall⟩ := passed.program now off locking
  refine ⟨fresh, ptr, u, h, passed, passed.link link res.frame res.copy.depth, now, locking,
    prog, h.inputs ctx res pk span gap read reader, passed.outside ctx.status, ?_, policy, atCall⟩
  rw [passed.call.2.2.2.2.2.1, passed.call.2.2.2.2.2.2.1]
  exact ⟨obj, objGap, pk.object.1.storeField 1984 24 (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify
