import BtcLean.Impl.ISA.X86.VerifySavedCall

/-!
  # Live x86-64 inputs at the second interpreter entry

  The four external allocation calls preserve the interpreter's
  static guards, TLS canary and the original locking script object.
  Each new allocation also avoids every live executable image.

  Checked claims:
  * The interpreter and verifier text and initialized guards are
    still mapped at the second interpreter entry.
  * The linked callee receives the original empty script in either
    inline or external storage.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp low fs canary buf src dst ptr a : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u v : State}

/-- The four initialized guard bytes remain live outside the helper
stack. Their separation from the verifier frame and error output
is part of the initial verifier context. -/
def SavedGuards (live : Word → Prop) (bias low : Word) : Prop :=
  ∀ a, a = bias + coreAMD64ZeroGuard ∨ a = bias + coreAMD64OneGuard ∨
    a = bias + coreAMD64FalseGuard ∨ a = bias + coreAMD64TrueGuard →
    Span live a 1 ∧ DisjointRead low 136 a 1

/-- A live executable symbol outside the verifier frame remains mapped
through the numeric push, deep copy and locking call setup. -/
theorem savedImage {code : Array (BitVec 8)}
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t)
    (copy : Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u)
    (setup : CheckedTrace p u v) (mapped : Mapped a code m)
    (ex : UserSpan p.executable a code.size) (safe : DisjointRead sp 2632 a code.size)
    (span : Span live a code.size) : Mapped a code v.mem :=
  Eval.preserve setup
    (copy.preserved.mapped span safe (run.mapped (Eval.preserve path mapped ex) ex span)) ex

/-- The two calls and the copy leave the verifier context ready for
the actual linked locking interpreter entry. -/
theorem SavedCall.context (call : SavedCall live (bias + coreAMD64VerifyScriptBase) sp low fs
      canary r m buf src dst ptr n v)
    (ctx : Context p m bias sp fs (r 9) canary)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (body : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size)
    (guards : SavedGuards live bias low)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t)
    (copy : Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u)
    (setup : CheckedTrace p u v) : Context p v.mem bias sp fs (r 9) canary := by
  obtain ⟨_, _, _, _, _, _, keep⟩ := call
  have guard (a : Word) (old : Guard p m sp (r 9) a)
      (key : a = bias + coreAMD64ZeroGuard ∨ a = bias + coreAMD64OneGuard ∨
        a = bias + coreAMD64FalseGuard ∨ a = bias + coreAMD64TrueGuard) :
      Guard p v.mem sp (r 9) a := by
    have pair := guards a key
    refine ⟨old.1, old.2.1, ?_⟩
    rw [keep a 1 ⟨pair.1, pair.2, old.2.1⟩]
    exact old.2.2
  exact { ctx with
    text := savedImage path run copy setup ctx.text ctx.exec ctx.safe (livePrefix body)
    value := (keep _ _ ⟨num.safe.key.1, num.safe.key.2.1, ctx.away⟩).trans ctx.value
    interp := savedImage path run copy setup ctx.interp ctx.fetch ctx.apart num.image
    zero := guard _ ctx.zero (.inl rfl)
    one := guard _ ctx.one (.inr (.inl rfl))
    no := guard _ ctx.no (.inr (.inr (.inl rfl)))
    yes := guard _ ctx.yes (.inr (.inr (.inr rfl))) }

/-- The locking script's size field remains zero or the external
empty marker when its prevector object is protected. -/
theorem SavedCall.empty (call : SavedCall live (bias + coreAMD64VerifyScriptBase) sp low fs
      canary r m buf src dst ptr n v)
    (pk : EmptyScript p m sp (r 9) (r 6))
    (obj : Span live (r 6) 32 ∧ DisjointRead low 136 (r 6) 32) :
    EmptyScript p v.mem sp (r 9) (r 6) := by
  obtain ⟨_, _, _, _, _, _, keep⟩ := call
  refine ⟨⟨pk.1.1, pk.1.2.1, ?_⟩, pk.2⟩
  rw [keep (r 6 + 28) 4 ⟨obj.1.field 28 4 (by decide), obj.2.field 28 4 (by decide), pk.2⟩]
  exact pk.1.2.2

end BtcLean.Impl.ISA.X86.Verify
