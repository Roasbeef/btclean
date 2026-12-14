import BtcLean.Impl.ISA.RV64.EvalDupExit
import BtcLean.Impl.ISA.LiveError

/-!
  # The RV64 depth check and interpreter return after OP_DUP

  Checked claims:
  * The linked depth check sees the two slots installed by growth.
  * The epilogue clears the optional error, restores the original
    caller and returns both equal items in independent buffers.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

open Payload.Sequence (retainedSpan)
open StackCopy (beforeMove bothArrays afterMove)

variable {dest addr : Word} {heap : Memory}

open Payload.Sequence (Store installed retained retainedCaller)
variable {v : State}

/-- With the temporary released and the script exhausted, the
interpreter returns success and the two occupied slots. -/
theorem Call.finish
    (ctx : Context p live m r bias fn sp guard canary data stop [0x76])
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t)
    (store : Store p live u.mem (r 10) [(buf, bytes), (addr, bytes)] dest 2 ptr bytes.length)
    (keep : Eval.Copy.Kept live sp (r 10) t.mem u.mem)
    (pc : v.pc = bias + coreRV64EvalScriptBase + 460)
    (held : Held t.regs v.regs)
    (intact : Keeps (retained live sp [(buf, bytes), (addr, bytes)] dest 2) u.mem v.mem)
    (image : Text.Mapped (bias + coreRV64EvalScriptBase) coreRV64EvalScript v.mem) :
    Returns p v (Payload.Sequence.Success p live r sp dest 2
      [(buf, bytes), (addr, bytes)] m) := by
  have stay : Eval.Copy.Kept live sp (r 10) t.mem v.mem :=
    fun a k span low away => (intact.read (retainedCaller _ _ _ span low)).trans
      (keep a k span low away)
  obtain ⟨⟨_, exit⟩, mapped, read⟩ := h.exitReady ctx image stay
  have field := Eval.Copy.slot stay ctx.copy.reserved
  obtain ⟨top, gp, tp, stack, _, err⟩ := h.regs
  have active := (held 9 (by decide)).trans stack
  have final := ((field _ (by decide)).trans h.cursor).trans
    ((held 27 (by decide)).trans h.last).symm
  have access := ctx.copy.copy.stackVec
  have before : Span live (r 10) 24 := access.1
  have header := store.header.after (out := v.mem)
    (fun i hi => intact.read ((retainedCaller _ _ _ before access.2.2.2.2).field i 8 hi))
  have start : Output.Header v.mem (v.regs 9) dest (dest + word 48) (dest + word 48) := by
    rw [active]
    exact header
  obtain ⟨beforeRet, after, trace, ret, step, back, abi, ok, result⟩ :=
    returns_last (n := 2) exit ((held _ (by decide)).trans top) ((held _ (by decide)).trans gp)
      ((held _ (by decide)).trans tp) ((held _ (by decide)).trans err)
      (active.symm ▸ access.2.1) (active.symm ▸ access.2.2.2.1)
      mapped read start.1 start.2.1 (by decide) final ((field _ (by decide)).trans h.balanced)
  rw [← pc] at trace
  refine ⟨beforeRet, after, trace, ret, step, store.success ?_ ctx.copy back abi ok ?_⟩
  · intro a k span low high away
    exact (keep a k span low away).trans (h.prior a k span low high away)
  rw [result]
  unfold clearError
  split
  · exact intact
  exact intact.store 4 (r 16) 0

end BtcLean.Impl.ISA.RV64.Eval.Dup
