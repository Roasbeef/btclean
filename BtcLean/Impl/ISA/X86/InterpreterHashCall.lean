import BtcLean.Impl.ISA.X86.CoreRipemdLibrary
import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # Calls to the hash functions from EvalScript on x86-64

  HASH160 keeps both hash contexts and the inner digest in slots of the
  frame. The functions follow their contracts.

  Checked claims:
  * Each reached call satisfies the entry conditions of its contract.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out back pc a : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The stack of a called function starts below the body. -/
theorem Calling.lowest (call : Calling E.sp fs g m pc back u) :
    u.regs 4 - 4096 = E.sp + 18446744073709547512#64 := by
  rw [call.top]
  exact callStack_eq E.sp

/-- A slot of the body is not on the stack of a called function. -/
theorem Calling.belowSlot (call : Calling E.sp fs g m pc back u) {o : Word}
    (gap : SlotsApart (18446744073709547512#64, 4104) (o, j)) :
    DisjointRead (u.regs 4 - 4096) 4104 (E.sp + o) j := by
  rw [Calling.lowest call]
  exact gap.spots.reads

/-- Neither is a range away from the shared stack. -/
theorem Calling.belowBlock (call : Calling E.sp fs g m pc back u)
    (fixed : EvalFixed p H lib S base start fs E) (away : Apart S (a, j)) :
    DisjointRead (u.regs 4 - 4096) 4104 a j := by
  rw [Calling.lowest call]
  exact (away.mono (fixed.frame.slot 18446744073709547512#64 4104 (by decide))).reads

/-- The stack at the entry has room for the called function. -/
theorem Calling.enter (call : Calling E.sp fs g m pc back u)
    (fixed : EvalFixed p H lib S base start fs E) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) : SysVEntry p 4096 u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  refine call.entry df room'.aligned user ?_ ?_
  · rw [callStack_eq]
    exact room'.load _ _ (by decide)
  · rw [callStack_eq]
    exact room'.store _ _ (by decide)

/-- The SHA-256 functions belong to the code of the signature check. -/
private theorem shaText (h : CheckSig.Linked p m) (s : CoreSha.Service) :
    Mapped s.base s.code m ∧ UserSpan p.executable s.base s.code.size := by
  cases s
  · exact h .shaConstruct
  · exact h .shaWrite
  · exact h .shaFinalize
  · exact h .shaReset
  · exact h .count
  · exact h .output

/-- The RIPEMD-160 functions belong to the code of the interpreter. -/
private theorem ripemdText (h : Linked p m) (s : CoreRipemd.Service) :
    Mapped s.base s.code m ∧ UserSpan p.executable s.base s.code.size := by
  cases s
  · exact h .ripemdConstruct
  · exact h .ripemdWrite
  · exact h .ripemdFinalize

/-- A call to a SHA-256 function with the context in the frame. -/
theorem Stage.sha {s : CoreSha.Service} (sha : lib.Covers (CoreSha.library p))
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m s.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + 1488#64) (needs : s.needs p u)
    (next : ∀ v, CallSite E.sp fs g back v → Changes (s.writes u) u.mem v.mem →
      s.effect u v → Served p lib post v) : Served p lib post u := by
  have entry := Calling.enter call fixed df user
  have room' := fixed.frame.room fixed.ses (by decide)
  have full : CoreSha.Entry p u s := by
    refine ⟨call.pc, shaText (fixed.ses.code h.work) s, entry.aligned, entry.link, df,
      entry.scratch, ?_⟩
    rw [obj]
    exact ⟨room'.load _ _ (by decide), room'.store _ _ (by decide),
      obj ▸ Calling.belowSlot call (by decide)⟩
  exact .cover sha ⟨s, full, needs⟩ fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s call.pc
    exact next v (call.returned reply.1) keep effect

/-- A call to a RIPEMD-160 function with the context in the frame. -/
theorem Stage.ripemd {s : CoreRipemd.Service} (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m s.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + 1280#64) (needs : s.needs p u)
    (next : ∀ v, CallSite E.sp fs g back v → Changes (s.writes u) u.mem v.mem →
      s.effect u v → Served p lib post v) : Served p lib post u := by
  have entry := Calling.enter call fixed df user
  have room' := fixed.frame.room fixed.ses (by decide)
  have below : DisjointRead (u.regs 4 - 4096) 4104 (u.regs 7) 96 :=
    obj ▸ Calling.belowSlot call (by decide)
  have ready : (CoreRipemd.library p).ready u :=
    ⟨s, call.pc, entry, ripemdText (fixed.linked.work fixed.ses h.work) s,
      ⟨obj ▸ room'.load _ _ (by decide), below⟩, ⟨obj ▸ room'.store _ _ (by decide), below⟩, needs⟩
  exact .cover cover ready fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s call.pc
    exact next v (call.returned reply.1) keep effect

end BtcLean.Impl.ISA.X86.Interpreter
