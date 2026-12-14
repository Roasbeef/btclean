import BtcLean.Impl.ISA.X86.EvalDupOwnership

/-!
  # The reached x86-64 OP_DUP temporary delete

  The original array has already been released. This call frees
  the temporary that supplied the last slot. The link
  returns directly to the final jump in the handler.

  Checked claims:
  * Sized delete receives the temporary and its allocated size.
  * The checked return site rejoins the depth test with the caller
    registers and all live reads outside helper scratch preserved.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

/-- The interpreter calls sized delete on the non-null temporary,
with its actual code, stack permissions, arguments and return link. -/
def DeleteAt (p : Permissions) (bias sp ptr : Word) (n : Nat) (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = bias + coreAMD64SizedDeleteBase ∧
    Mapped t.pc coreAMD64SizedDelete t.mem ∧ UserSpan p.executable t.pc coreAMD64SizedDelete.size ∧
    t.regs 4 = sp - 8 ∧ (sp - 8).toNat % 16 = 8 ∧ UserSpan p.readable (sp - 8) 8 ∧
    readLE t.mem (sp - 8) 8 = site bias + 253 ∧ (site bias + 253).toNat < 2 ^ 47 ∧
    t.regs 7 = ptr ∧ ptr ≠ 0 ∧ t.regs 6 = word n

/-- The external response is needed only for a reached sized delete. -/
def Releases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp ptr : Word) (n : Nat) (s : State) : Prop :=
  ∀ call, DeleteAt p bias sp ptr n s call →
    ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- The delete response separates the two checked segments around the call. -/
def ViaDelete (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ call back, DeleteAt p bias sp ptr n s call ∧ response call = some back ∧
    GetOp.Resumes live call back ∧ CheckedTrace p back t

private theorem deletePC (bias : Word) :
    site bias + 2960192 = bias + coreAMD64SizedDeleteBase := by
  rw [site, BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- After the temporary release, the interpreter reaches the
combined stack depth check. The link and scratch area are dead. -/
theorem retire (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (pc : s.pc = site bias + 219) (tls : s.fsBase = fs) (regs : Live sp script s.regs)
    (kept : Effects live low sp stack m s.mem)
    (head : Output.Header s.mem (sp + 736#64) ptr (ptr + word n) (ptr + word n))
    (nz : ptr ≠ 0)
    (runtime : Releases p (protectedAfter live low array fresh n count) response bias sp ptr n s) :
    ∃ t, ViaDelete p (protectedAfter live low array fresh n count) response bias sp ptr n s t ∧
      t.pc = bias + coreAMD64EvalScriptBase + 638 ∧ t.fsBase = fs ∧ Live sp script t.regs ∧
      Heap.Preserved (afterMove live array fresh count n) (low + 16) 120 s.mem t.mem := by
  obtain ⟨addr, rs, fl, heap, seg⟩ := s
  obtain ⟨top, bp, obj⟩ := regs
  dsimp only at pc tls top bp obj kept head
  subst addr seg
  have text : Span live (site bias) handler.size := by
    rw [handler_eq]
    exact region_span env.text (show 6656 + 258 ≤ coreAMD64EvalScript.size by decide +kernel)
  have image := env.imageAfter kept env.code.1 env.code.2.1 text
  obtain ⟨span, del, ex⟩ := env.release
  have target : (site bias + 2960192).toNat < 2 ^ 47 := by
    rw [deletePC, ← BitVec.add_zero (bias + coreAMD64SizedDeleteBase)]
    exact (ex.2 0 (by decide +kernel)).1
  obtain ⟨_, call, path, dest, thread, rsp, fp, saved, arg, len, state⟩ :=
    release (f := fl) (fs := fs) image top bp env.frame.1 env.link.2.1 head nz target env.code.2.1
  rw [deletePC] at dest
  have link : readLE call.mem (sp - 8) 8 = site bias + 253 := by rw [state, Scan.read_eight]
  have ask : DeleteAt p bias sp ptr n ⟨site bias + 219, rs, fl, heap, fs⟩ call :=
    ⟨path, dest, by rw [dest]; exact preserve path (env.imageAfter kept del ex span) ex,
      by rw [dest]; exact ex, rsp, env.link.2.2.2, env.link.1, link,
      (env.code.2.1.2 253 (by decide +kernel)).1, arg, nz, len⟩
  obtain ⟨⟨back, rt, flags, out, tls⟩, reply, returned⟩ := runtime call ask
  obtain ⟨entry, cur, baseAt, held, keep⟩ := id returned
  dsimp only at entry cur baseAt held keep
  rw [rsp, link] at entry
  rw [rsp, BitVec.sub_add_cancel] at cur
  rw [thread] at baseAt
  subst back tls
  have stable : Heap.Preserved (afterMove live array fresh count n) (low + 16) 120 heap out := by
    intro a k region free
    rw [keep.read (afterSpan region (Output.narrow free (by decide))), state,
      (linkGap env.caller.depth free).read_store]
  have after := stable.mapped (StackCopy.afterMove_prior text)
    (textAway env.caller.write env.code.2.1) image
  have offset : site bias + -6018 = bias + coreAMD64EvalScriptBase + 638 := by
    rw [site, BitVec.add_assoc]
    rfl
  obtain ⟨_, t, run, done, thread, same, mem⟩ :=
    resume (r := rt) (f := flags) (fs := fs) after
      (by rw [offset]; exact (env.exec.2 638 (by decide +kernel)).1) env.code.2.1
  refine ⟨t, ⟨_, _, ask, reply, returned, run⟩, done.trans offset, thread, ?_, mem.symm ▸ stable⟩
  rw [same]
  exact ⟨cur, (held 5 (by decide)).trans fp, (held 12 (by decide)).trans (saved.trans obj)⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
