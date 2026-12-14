import BtcLean.Impl.ISA.X86.VerifySplitPath
import BtcLean.Impl.ISA.X86.VerifySavedContext

/-!
  # The original x86-64 caller and locking interpreter frame

  The second EvalScript call starts after services that can modify
  private memory. The verifier protects its status and return slots,
  thread guard, interpreter guards and both executable images.

  Checked claims:
  * The locking call retains the original context and incoming link.
  * The second call starts a fresh base evaluation at the represented
    script and passes the occupied stack with policy flags clear.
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

variable {payload : List UInt8}

/-- The original readable and canonical verifier return address
survives the first call and setup of the second. -/
theorem SplitCall.link {ret : Word}
    (h : SplitCall p live base sp low fs canary r m fresh ptr payload u)
    (incoming : Link p m sp (r 9) ret)
    (frame : Span live sp 2640) (depth : sp = low + 136) :
    Link p u.mem sp (r 9) ret := by
  have safe : DisjointRead low 136 (sp + 2632#64) 8 := by
    rw [depth, BitVec.add_assoc]
    simpa using DisjointRead.atOffsets low (dst := 0#64) (src := 2768)
      (width := 136) (count := 8) (by decide)
  exact ⟨incoming.1, incoming.2.1,
    (h.reads _ _ ⟨frame.field 2632 8 (by decide), safe, incoming.2.1⟩).trans incoming.2.2.1,
    incoming.2.2.2⟩

/-- The initialized guards, thread canary and executable images
are still valid at the linked locking entry. -/
theorem LockFrame.context
    (h : LockFrame p live low sp (r 9) m u.mem)
    (ctx : Context p m bias sp fs (r 9) canary)
    (resources : Zero p live remaining m bias sp low fs canary r)
    (guards : SavedGuards live bias low) :
    Context p u.mem bias sp fs (r 9) canary := by
  have guard (a : Word) (old : Guard p m sp (r 9) a)
      (key : a = bias + coreAMD64ZeroGuard ∨ a = bias + coreAMD64OneGuard ∨
        a = bias + coreAMD64FalseGuard ∨ a = bias + coreAMD64TrueGuard) :
      Guard p u.mem sp (r 9) a := by
    have pair := guards a key
    refine ⟨old.1, old.2.1, ?_⟩
    rw [h.1 a 1 ⟨pair.1, pair.2, old.2.1⟩]
    exact old.2.2
  have prefixLive : Span live (bias + coreAMD64VerifyScriptBase) part.size := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (resources.text.2.2.mono resources.subset).field 0 part.size (by decide +kernel)
  have key := resources.copy.key
  exact { ctx with
    text := h.2 ctx.text ctx.exec prefixLive
    value := (h.1 _ _ ⟨key.1, key.2.2.2.1, ctx.away⟩).trans ctx.value
    interp := h.2 ctx.interp ctx.fetch resources.image
    zero := guard _ ctx.zero (.inl rfl)
    one := guard _ ctx.one (.inr (.inl rfl))
    no := guard _ ctx.no (.inr (.inr (.inl rfl)))
    yes := guard _ ctx.yes (.inr (.inr (.inr rfl))) }

/-- After the single unlocking push, the locking call retains
the interpreter and verifier guards. -/
theorem SplitPath.context
    (h : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload u)
    (ctx : Context p m bias sp fs (r 9) canary)
    (resources : Zero p live remaining m bias sp low fs canary r)
    (guards : SavedGuards live bias low) :
    Context p u.mem bias sp fs (r 9) canary :=
  (h.frame resources.copy.write).context ctx resources guards

/-- With flags clear the represented locking call has the linked
program's base-version entry, zero MINIMALDATA bit and actual PC. -/
theorem SplitCall.program
    (h : SplitCall p live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m fresh ptr payload u)
    (ctx : Context p u.mem bias sp fs (r 9) canary) (off : r 1 = 0)
    (pk : Locking p u.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes) :
    Eval.Program p u.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) u.regs data stop bytes ∧
    (u.regs 2).truncate 32 &&& 64 = 0 ∧
    (⟨bias + coreAMD64EvalScriptBase, u.regs, u.flags, u.mem, fs⟩ : State) = u := by
  have prog := pk.forCall (s := u) ctx .refl (fun _ _ _ => rfl) h.call (.inr rfl)
    (ctx.exec.2 523 (by decide +kernel)).1
  obtain ⟨pc, tls, _, _, _, _, _, bits, _⟩ := h.call
  rw [eval_location] at pc
  exact ⟨prog, by rw [bits, off]; rfl, by rw [← pc, ← tls]⟩

end BtcLean.Impl.ISA.X86.Verify
