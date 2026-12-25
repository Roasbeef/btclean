import BtcLean.Impl.ISA.RV64.CoreEvalServices
import BtcLean.Impl.ISA.RV64.CoreEvalTop
import BtcLean.Impl.ISA.RV64.CoreRipemdLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # Calls to the hash functions from EvalScript on RV64

  HASH160 keeps both hash contexts and the inner digest in slots of the
  frame. The functions follow their contracts.

  Checked claims:
  * Each reached call satisfies the entry conditions of its contract.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out back pc a : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The stack of a called function starts below the body. -/
theorem lowest (top : u.regs 2 = E.sp) : u.regs 2 - 4096 = E.sp + 18446744073709547520#64 := by
  rw [top]
  exact callStack_eq E.sp

/-- A slot of the body is not on the stack of a called function. -/
theorem belowSlot (top : u.regs 2 = E.sp) {o : Word}
    (gap : SlotsApart (18446744073709547520#64, 4096) (o, j)) :
    CoreSha.Below u (E.sp + o) j := by
  rw [CoreSha.Below, lowest top]
  exact gap.spots.reads

/-- Neither is a range away from the shared stack. -/
theorem belowBlock (top : u.regs 2 = E.sp) (fixed : EvalFixed p H lib S base start cell E)
    (away : Apart S (a, j)) : CoreSha.Below u a j := by
  rw [CoreSha.Below, lowest top]
  exact (away.mono (fixed.frame.slot 18446744073709547520#64 4096 (by decide))).reads

/-- The called function can use the stack below the body. -/
private theorem scratch (top : u.regs 2 = E.sp) (fixed : EvalFixed p H lib S base start cell E) :
    Span p.readable (u.regs 2 - 4096) 4096 ∧ Span p.writable (u.regs 2 - 4096) 4096 := by
  have room' := fixed.frame.room fixed.ses
  rw [lowest top]
  exact ⟨room'.span _ _ (by decide), room'.own _ _ (by decide)⟩

/-- The SHA-256 functions belong to the code of the signature check. -/
private theorem shaText (h : CoreSpend.Linked p m) (s : CoreSha.Service) :
    Mapped s.base s.code m ∧ TextAccess p s.base s.code.size := by
  cases s
  · exact h .shaConstruct
  · exact h .shaWrite
  · exact h .shaFinalize
  · exact h .shaReset
  · exact h .count
  · exact h .output
  · exact h .copy
  · exact h .fill

/-- The RIPEMD-160 functions belong to the code of the interpreter. -/
private theorem ripemdText (h : Linked p m) (s : CoreRipemd.Service) :
    Mapped s.base s.code m ∧ TextAccess p s.base s.code.size := by
  cases s
  · exact h .ripemdConstruct
  · exact h .ripemdWrite
  · exact h .ripemdFinalize

/-- The context of SHA-256 in the frame can be used. -/
theorem shaReceiver (top : u.regs 2 = E.sp) (fixed : EvalFixed p H lib S base start cell E)
    (obj : u.regs 10 = E.sp + 1352#64) : CoreSha.Receiver p u := by
  have room' := fixed.frame.room fixed.ses
  rw [CoreSha.Receiver, obj]
  exact ⟨room'.even _ 8 (by decide), room'.span _ _ (by decide), room'.own _ _ (by decide),
    belowSlot top (by decide)⟩

/-- A call to a SHA-256 function or to memset. -/
theorem Stage.sha {s : CoreSha.Service} (sha : lib.Covers (CoreSha.library p))
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m s.base back u) (even : back.toNat % 2 = 0) (needs : s.needs p u)
    (next : ∀ v, CallSite E.sp g back v → Changes (s.writes u) u.mem v.mem →
      s.effect u v → Served p lib post v) : Served p lib post u := by
  have full : CoreSha.Entry p u s :=
    ⟨call.pc, shaText (fixed.ses.code h.work) s, by rw [call.top]; exact fixed.frame.aligned,
      by rwa [call.link], scratch call.top fixed⟩
  exact .cover sha ⟨s, full, needs⟩ fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s call.pc
    exact next v (call.returned reply.1) keep effect

/-- A call to a RIPEMD-160 function with the context in the frame. -/
theorem Stage.ripemd {s : CoreRipemd.Service} (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m s.base back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + 1152#64) (needs : s.needs p u)
    (next : ∀ v, CallSite E.sp g back v → Changes (s.writes u) u.mem v.mem →
      s.effect u v → Served p lib post v) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have below : CoreSha.Below u (u.regs 10) 96 := obj ▸ belowSlot call.top (by decide)
  have ready : (CoreRipemd.library p).ready u :=
    ⟨s, call.pc, ripemdText (fixed.linked.work fixed.ses h.work) s,
      ⟨by rw [call.top]; exact fixed.frame.aligned, by rwa [call.link], scratch call.top fixed⟩,
      obj ▸ room'.even _ 8 (by decide), ⟨obj ▸ room'.span _ _ (by decide), below⟩,
      ⟨obj ▸ room'.own _ _ (by decide), below⟩, needs⟩
  exact .cover cover ready fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s call.pc
    exact next v (call.returned reply.1) keep effect

end BtcLean.Impl.ISA.RV64.CoreEval
