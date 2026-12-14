import BtcLean.Impl.ISA.X86.VerifyZero

/-!
  # OP_0 at the linked x86-64 VerifyScript entry

  The main stack starts empty. The first interpreter call and optional
  P2SH copy leave it empty. The second call pushes one empty vector.
  VerifyScript rejects that item before testing any witness program.

  Checked claims:
  * The locking interpreter call checks the actual byte from the
    selected coin's script, with SIGPUSHONLY and MINIMALDATA off.
  * The heap responses cover one allocation and its sized release.
  * The same cleanup applies to any locking call returning one
    empty item through this allocation.
  * The verifier returns the selected input's scriptCheck verdict,
    restores its caller and reports code two when requested.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Eval.Copy (Resources Via Success)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop fresh : Word} {s t : State}
  {live remaining : Word → Prop} {response : State → Option State}

/-- The verifier, interpreter and allocator share the same load bias.
The live set shrinks when the interpreter returns. -/
structure Zero (p : Permissions) (live remaining : Word → Prop) (m : Memory)
    (bias sp low fs canary : Word) (r : Nat → Word) : Prop where
  /-- The main stack header and allocation helper share the caller's space. -/
  copy : Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low (sp + 1984) fs canary
  /-- The interpreter remains live throughout the allocation. -/
  image : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The Boolean test and return code stay executable. -/
  text : Mapped (bias + coreAMD64VerifyScriptBase) truthCode m ∧
    UserSpan p.executable (bias + coreAMD64VerifyScriptBase) truthCode.size ∧
    Span remaining (bias + coreAMD64VerifyScriptBase) truthCode.size
  /-- The allocator preserves all bytes that the deallocator preserves. -/
  subset : ∀ a, remaining a → live a
  /-- The mapped sized delete remains available at the linked address. -/
  release : Mapped (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete m ∧
    UserSpan p.executable (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size ∧
    Span remaining (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size
  /-- During allocation the verifier frame and its incoming link remain live. -/
  frame : Span live sp 2640
  /-- The deallocator preserves the active portion of the caller frame. -/
  active : Span remaining (sp + 1872#64) 768
  /-- The thread guard survives the release. -/
  key : Span remaining (fs + 40) 8
  /-- The caller's optional status survives the release. -/
  status : r 9 ≠ 0 → Span remaining (r 9) 4

/-- The verifier prefix initializes the register saves, link, guard
and live frame needed to release the single stack element. -/
theorem Zero.cleanup (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Cleanup p remaining (bias + coreAMD64VerifyScriptBase) sp fs canary ret r t.mem := by
  have now := ctx.after path start.2.1
  have release := h.release
  rw [← releaseLocation bias] at release
  have align : (sp + 1864#64).toNat % 16 = 8 := by
    have := ctx.aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have code : Span remaining (bias + coreAMD64VerifyScriptBase) part.size := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      h.text.2.2.field 0 part.size (by decide +kernel)
  exact ⟨⟨now.text, now.exec, code⟩, ⟨Eval.preserve path release.1 release.2.1, release.2⟩,
    ctx.read, ctx.write, h.active, align, stack, link.after start.2.1,
    start.2.2.1, ctx.tls, ctx.away, h.key, now.value⟩

/-- When MINIMALDATA is off, the locking call has the flags, frame
and empty stack required by the stack copy path. -/
theorem Zero.copyArguments {bytes : List UInt8}
    (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Eval.Program p t.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) t.regs data stop bytes ∧
    (t.regs 2).truncate 32 &&& 64 = 0 ∧
    Eval.Numeric.LiveExit live (bias + coreAMD64EvalScriptBase) sp (t.regs 7) (r 9) ∧
    Resources p live t.mem (bias + coreAMD64EvalScriptBase + 1094) sp low (t.regs 7) fs canary ∧
    Core.Output.Header t.mem (t.regs 7) 0 0 0 ∧
    Eval.Outside (r 9) (t.regs 9) (t.regs 7) 24 ∧
    (⟨bias + coreAMD64EvalScriptBase, t.regs, t.flags, t.mem, fs⟩ : State) = t := by
  have prog := locking.program ctx path start
  obtain ⟨⟨pc, tls, _, _, _, dst, _, flag, _, _, output, _⟩, keep, _, _, vectors, _⟩ := start
  have reserved := liveExit h.image h.frame ctx.status (fun nz => (h.status nz).mono h.subset)
  have copy := h.copy.after path (keep _ _ ctx.away)
  rw [eval_location] at pc
  have entry : (⟨bias + coreAMD64EvalScriptBase, t.regs, t.flags, t.mem, fs⟩ : State) = t := by
    rw [← pc, ← tls]
  have separate : Eval.Outside (r 9) (t.regs 9) (t.regs 7) 24 := by
    rw [dst, output]
    refine ⟨?_, ?_, fun nz => (ctx.status nz).2.field 1984 24 (by decide)⟩
    all_goals
      rw [BitVec.add_assoc]
      apply DisjointRead.atOffsets
      decide
  exact ⟨prog, by rw [flag, minimal], by rw [dst]; exact reserved,
    by rw [dst]; exact copy, by rw [dst]; exact vectors.empty, separate, entry⟩

/-- When MINIMALDATA is off, the locking call has the flags, frame
and empty stack required by the OP_0 copy path. -/
theorem Zero.arguments {bytes : List UInt8}
    (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (alloc : StackCopy.Runtime p live response (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)
      (low + 16) t) :
    Eval.Program p t.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) t.regs data stop bytes ∧
    (t.regs 2).truncate 32 &&& 64 = 0 ∧
    Eval.Numeric.LiveExit live (bias + coreAMD64EvalScriptBase) sp (t.regs 7) (r 9) ∧
    Resources p live t.mem (bias + coreAMD64EvalScriptBase + 1094) sp low (t.regs 7) fs canary ∧
    Core.Output.Header t.mem (t.regs 7) 0 0 0 ∧
    Eval.Outside (r 9) (t.regs 9) (t.regs 7) 24 ∧
    StackCopy.Runtime p live response (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)
      (low + 16) ⟨bias + coreAMD64EvalScriptBase, t.regs, t.flags, t.mem, fs⟩ ∧
    (⟨bias + coreAMD64EvalScriptBase, t.regs, t.flags, t.mem, fs⟩ : State) = t := by
  obtain ⟨prog, off, reserved, copy, header, separate, entry⟩ :=
    h.copyArguments ctx minimal locking path start
  exact ⟨prog, off, reserved, copy, header, separate, by rw [entry]; exact alloc, entry⟩

/-- The caller's actual arguments supply the interpreter flags and
empty main stack. OP_0 returns one empty item through the second link. -/
theorem Zero.evaluate (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop [0])
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (alloc : StackCopy.Runtime p live response (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)
      (low + 16) t) :
    ∃ u fresh, Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh t u ∧
      Success p live t.regs t.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
        fresh u := by
  obtain ⟨prog, off, reserved, copy, empty, separate, runtime, entry⟩ :=
    h.arguments ctx minimal locking path start alloc
  have result := Eval.Copy.returns_zero prog off reserved copy empty separate runtime
  rw [entry] at result
  obtain ⟨before, u, ptr, via, _, step, done⟩ := result
  exact ⟨u, ptr, via.append (.tail .refl step), done⟩

/-- The runtime supplies one fresh stack allocation and releases it
on a reached call with that pointer and size. No payload exists. -/
def ZeroHeap (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias sp low fs : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ s, CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s →
    EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s →
    StackCopy.Runtime p live response (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)
      (low + 16) s ∧
    ∀ fresh mid, Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh s mid →
      StackMove.Allocation live p fresh → mid.pc = bias + coreAMD64VerifyScriptBase + 798 →
      ∀ call, Request p (bias + coreAMD64VerifyScriptBase) sp 836 fresh 24 mid call →
        ∃ back, response call = some back ∧ GetOp.Resumes remaining call back

/-- The caller reaches the locking interpreter, allocates one stack
slot, releases it, and returns with false and status two. -/
def ZeroResult (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias sp low fs ret : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (verdict : Bool) : Prop :=
    ∃ s t mid back fresh,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
        fresh t ∧
      CheckedTrace p t mid ∧
      ViaDelete p remaining response (bias + coreAMD64VerifyScriptBase) sp 836 fresh 24 mid back ∧
      Returns p back (fun out => out.regs 0 = 0 ∧
        Returned r remaining m sp low fs ret verdict 2 out)

/-- A successful locking call with one empty item triggers the
false-result test, one sized release and the verifier return. -/
theorem Zero.finish (zero : Zero p live remaining m bias sp low fs canary r)
    (ctx : Context p m bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret)
    (heap : ZeroHeap p live remaining response bias sp low fs r f m)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s)
    (via : Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh s t)
    (done : Success p live s.regs s.mem low sp fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) fresh t) :
    ZeroResult p live remaining response bias sp low fs ret r f m false := by
  have release := (heap s path start.1).2
  have old := zero.cleanup (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
    ctx stack link path start
  have ⟨_, _, _, _, element, _, _, effects⟩ := done
  have same := lockingFixed start.1 effects ctx.status zero.copy.depth zero.frame
  have clean := Cleanup.locking start.1 effects old zero.subset zero.frame zero.copy.key.2.2.2.1
    zero.copy.depth same (fun code ex span => via.mapped code ex span)
  have backup : Backup s.mem sp := start.2.2.2.2.1.2.2.2.2
  have away : Outside sp (r 9) fresh 24 :=
    ⟨by simpa using (element.apart (zero.frame.field 0 2632 (by decide))).flip,
      fun nz => (element.apart ((zero.status nz).mono zero.subset)).flip⟩
  obtain ⟨text, ex, image⟩ := zero.text
  have mapped := via.mapped (Eval.preserve path text ex) ex (image.mono zero.subset)
  have runtime : ∀ u, CheckedTrace p t u → u.pc = bias + coreAMD64VerifyScriptBase + 750 →
      Releases p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh 0 0 u := by
    intro u run _
    constructor
    · intro call request
      exact absurd rfl request.2.2.2.2.2
    · intro mid payload addr
      rw [Payload, ite_eq_left rfl] at payload
      exact release fresh mid (via.append (run.trans payload)) element addr
  obtain ⟨_, mid, back, trace, _, payload, free, before, out, tail, stop, step, pc, thread,
      restored, value, status, kept⟩ :=
    finishZero start.1 done mapped ex clean ctx.status zero.status (same.backup backup) away runtime
  rw [Payload, ite_eq_left rfl] at payload
  refine ⟨s, t, mid, back, fresh, path, via, done, trace.trans payload, free, before, out, tail,
    stop, step, value, pc, thread, restored, value, status, ?_⟩
  intro a k safe
  have prior := lockingRead start.1 effects (a := a) (j := k)
    ⟨safe.1.mono zero.subset, safe.2⟩
  exact (kept a k safe.1 safe.2.2).trans (prior.trans (start.2.1 a k safe.2.2))

/-- The linked verifier rejects an empty scriptSig followed by OP_0
for any witness. It agrees with scriptCheck on that input and returns
to the caller with code two when an error slot is present. -/
theorem returns_zero {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0])
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop [0])
    (zero : Zero p live remaining m bias sp low fs canary r)
    (heap : ZeroHeap p live remaining response bias sp low fs r f m) :
    ∃ s t mid back fresh,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
        fresh t ∧
      CheckedTrace p t mid ∧
      ViaDelete p remaining response (bias + coreAMD64VerifyScriptBase) sp 836 fresh 24 mid back ∧
      Returns p back (fun out => out.regs 0 = 0 ∧
        Returned r remaining m sp low fs ret (BtcLean.Script.scriptCheck flags coins i tx) 2
          out) := by
  rw [Spend.scriptCheck_zero flags ordered selected spent sig pk]
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  have alloc := (heap s path start.1).1
  obtain ⟨t, fresh, via, done⟩ :=
    zero.evaluate (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
      ctx minimal locking path start alloc
  exact zero.finish ctx stack link heap path start via done

end BtcLean.Impl.ISA.X86.Verify
