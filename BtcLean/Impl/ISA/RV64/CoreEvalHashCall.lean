import BtcLean.Impl.ISA.Core.Hasher
import BtcLean.Impl.ISA.RV64.CoreEvalServices
import BtcLean.Impl.ISA.RV64.CoreEvalTop
import BtcLean.Impl.ISA.RV64.CoreShaLibrary
import BtcLean.Impl.ISA.RV64.CoreShortHashLibrary

/-!
  # Calls to the hash functions from EvalScript on RV64

  The hash opcodes keep their contexts and the inner digests in slots of
  the frame. The functions follow their contracts.

  Checked claims:
  * Each reached call satisfies the entry conditions of its contract.
  * The three calls of a hash class compute the digest of one message.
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
  {base start m heap : Memory} {cell old out back pc a o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n j room cap : Nat} {last msg : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {c : Hasher}

/-- The linked entry of the constructor. -/
def constructEntry : Hasher → Word
  | .sha256 => CoreSha.Service.construct.base
  | .short h => CoreShortHash.Service.construct.base h

/-- The linked entry of Write. -/
def writeEntry : Hasher → Word
  | .sha256 => CoreSha.Service.write.base
  | .short h => CoreShortHash.Service.write.base h

/-- The linked entry of Finalize. -/
def finalizeEntry : Hasher → Word
  | .sha256 => CoreSha.Service.finalize.base
  | .short h => CoreShortHash.Service.finalize.base h

/-- The slots of the contexts and of the inner digests. -/
def hashSlots : List (Word × Nat) :=
  [(960#64, 96), (1056#64, 96), (1152#64, 96), (1248#64, 104), (1352#64, 104), (1456#64, 104),
    (1560#64, 32), (1592#64, 32)]

/-- They are aligned, lie in the frame and are not on the stack of a called
function. -/
theorem hashSlots_place : ∀ z ∈ hashSlots, (z.1 + 65776#64).toNat + z.2 ≤ 67520 ∧
    SlotsApart (18446744073709547520#64, 4096) z ∧ z.1.toNat % 8 = 0 := by decide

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

/-- The RIPEMD-160 and SHA-1 functions belong to the code of the
interpreter. -/
private theorem shortText (h : Linked p m) (s : CoreShortHash.Service) (c : ShortHash) :
    Mapped (s.base c) (s.code c) m ∧ TextAccess p (s.base c) (s.code c).size := by
  cases c <;> cases s
  · exact h .ripemdConstruct
  · exact h .ripemdWrite
  · exact h .ripemdFinalize
  · exact h .sha1Construct
  · exact h .sha1Write
  · exact h .sha1Finalize

/-- A context of SHA-256 in the frame can be used. -/
private theorem shaReceiver (top : u.regs 2 = E.sp) (fixed : EvalFixed p H lib S base start cell E)
    (obj : u.regs 10 = E.sp + o) (slot : (o, 104) ∈ hashSlots) : CoreSha.Receiver p u := by
  have room' := fixed.frame.room fixed.ses
  obtain ⟨fit, gap, even⟩ := hashSlots_place _ slot
  rw [CoreSha.Receiver, obj]
  exact ⟨room'.even _ 8 ⟨by decide, even⟩, room'.span _ _ fit, room'.own _ _ fit,
    belowSlot top gap⟩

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

/-- A call to a RIPEMD-160 or SHA-1 function with the context in the frame. -/
private theorem Stage.shortCall {s : CoreShortHash.Service} {c : ShortHash}
    (cover : lib.Covers (CoreShortHash.library p)) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (s.base c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, 96) ∈ hashSlots) (needs : s.needs p u c)
    (next : ∀ v, CallSite E.sp g back v → Changes (s.writes u) u.mem v.mem →
      s.effect u v c → Served p lib post v) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  obtain ⟨fit, gap, part⟩ := hashSlots_place _ slot
  have below : CoreSha.Below u (u.regs 10) 96 := obj ▸ belowSlot call.top gap
  have ready : (CoreShortHash.library p).ready u :=
    ⟨s, c, call.pc, shortText (fixed.linked.work fixed.ses h.work) s c,
      ⟨by rw [call.top]; exact fixed.frame.aligned, by rwa [call.link], scratch call.top fixed⟩,
      obj ▸ room'.even _ 8 ⟨by decide, part⟩, ⟨obj ▸ room'.span _ _ fit, below⟩,
      ⟨obj ▸ room'.own _ _ fit, below⟩, needs⟩
  exact .cover cover ready fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s c call.pc
    exact next v (call.returned reply.1) keep effect

/-- The contracts of the three hash classes. -/
structure HashCode (p : Permissions) (lib : Library) : Prop where
  /-- The SHA-256 functions. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The RIPEMD-160 and SHA-1 functions. -/
  short : lib.Covers (CoreShortHash.library p)

/-- The constructor starts an empty message. -/
theorem Stage.hashConstruct (code : HashCode p lib)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (constructEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (next : ∀ v, CallSite E.sp g back v →
      Changes (spots E.sp [(18446744073709547520#64, 4096), (o, c.size)]) u.mem v.mem →
      c.Holds v.mem (E.sp + o) [] → Served p lib post v) : Served p lib post u := by
  cases c with
  | sha256 =>
    refine h.sha (s := .construct) code.sha fixed call even (shaReceiver call.top fixed obj slot)
      fun v site keep held => ?_
    simp only [CoreSha.Service.writes, lowest call.top, obj] at keep
    exact next v site keep (obj ▸ held)
  | short c =>
    refine h.shortCall (s := .construct) code.short fixed call even obj slot trivial
      fun v site keep held => ?_
    simp only [CoreShortHash.Service.writes, lowest call.top, obj] at keep
    exact next v site keep (obj ▸ held)

/-- Reset starts again. -/
theorem Stage.hashReset (code : HashCode p lib) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m CoreSha.Service.reset.base back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, 104) ∈ hashSlots)
    (next : ∀ v, CallSite E.sp g back v →
      Changes (spots E.sp [(18446744073709547520#64, 4096), (o, 104)]) u.mem v.mem →
      Hasher.sha256.Holds v.mem (E.sp + o) [] → v.regs 10 = E.sp + o → Served p lib post v) :
    Served p lib post u := by
  refine h.sha (s := .reset) code.sha fixed call even (shaReceiver call.top fixed obj slot)
    fun v site keep held => ?_
  simp only [CoreSha.Service.writes, lowest call.top, obj] at keep
  exact next v site keep (obj ▸ held.1) (held.2.trans obj)

/-- Write takes the whole message. -/
theorem Stage.hashWrite (code : HashCode p lib) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (writeEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (src : u.regs 11 = a) (count : u.regs 12 = word j) (small : j < 2 ^ 47)
    (read : Span p.readable a j) (below : CoreSha.Below u a j)
    (gap : DisjointRead (E.sp + o) c.size a j) (init : c.Holds u.mem (E.sp + o) [])
    (data : ShaReply.argument u.mem a (word j) = msg)
    (next : ∀ v, CallSite E.sp g back v →
      Changes (spots E.sp [(18446744073709547520#64, 4096), (o, c.size)]) u.mem v.mem →
      c.Holds v.mem (E.sp + o) msg → v.regs 10 = E.sp + o → Served p lib post v) :
    Served p lib post u := by
  have size : (word j).toNat = j := X86.Counts.value (by omega)
  cases c with
  | sha256 =>
    refine h.sha (s := .write) code.sha fixed call even
      ⟨shaReceiver call.top fixed obj slot, ?_, ?_, ?_⟩ fun v site keep effect => ?_
    · rwa [src, count, size]
    · rwa [src, count, size, obj]
    · rwa [src, count, size]
    · obtain ⟨full, r10⟩ := effect
      rw [obj, src, count, data] at full
      have len : msg.length = j := by rw [← data, ShaReply.argument, List.length_ofFn, size]
      have held := full [] init (by simp; omega)
      simp only [CoreSha.Service.writes, lowest call.top, obj] at keep
      exact next v site keep held (r10.trans obj)
  | short c =>
    refine h.shortCall (s := .write) code.short fixed call even obj slot
      ⟨obj.symm ▸ init, ⟨?_, ?_⟩, ?_⟩ fun v site keep effect => ?_
    · rwa [src, count, size]
    · rwa [src, count, size]
    · rwa [src, count, size, obj]
    · obtain ⟨held, r10⟩ := effect
      rw [obj, src, count, data] at held
      simp only [CoreShortHash.Service.writes, lowest call.top, obj] at keep
      exact next v site keep held (r10.trans obj)

/-- Finalize stores the digest. -/
theorem Stage.hashFinalize (code : HashCode p lib) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (finalizeEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (dst : u.regs 11 = a) (write : Span p.writable a c.width) (below : CoreSha.Below u a c.width)
    (gap : DisjointRead (E.sp + o) c.size a c.width) (held : c.Holds u.mem (E.sp + o) msg)
    (next : ∀ v, CallSite E.sp g back v →
      Changes ((a, c.width) :: spots E.sp [(18446744073709547520#64, 4096), (o, c.size)])
        u.mem v.mem →
      ShaReply.argument v.mem a (word c.width) = c.digest msg → Served p lib post v) :
    Served p lib post u := by
  have order {x y z : Word × Nat} {heap : Memory} (keep : Changes [x, y, z] u.mem heap) :
      Changes [z, x, y] u.mem heap := keep.mono (by simp)
  cases c with
  | sha256 =>
    refine h.sha (s := .finalize) code.sha fixed call even
      ⟨shaReceiver call.top fixed obj slot, ?_, ?_, ?_⟩ fun v site keep effect => ?_
    · rwa [dst]
    · rwa [dst, obj]
    · rwa [dst]
    · have hash := effect msg (obj.symm ▸ held)
      rw [dst] at hash
      simp only [CoreSha.Service.writes, lowest call.top, obj, dst] at keep
      exact next v site (order keep) hash
  | short c =>
    refine h.shortCall (s := .finalize) code.short fixed call even obj slot
      ⟨⟨?_, ?_⟩, ?_⟩ fun v site keep effect => ?_
    · rwa [dst]
    · rwa [dst]
    · rwa [dst, obj]
    · have hash := effect msg (obj.symm ▸ held)
      rw [dst] at hash
      simp only [CoreShortHash.Service.writes, lowest call.top, obj, dst] at keep
      exact next v site (order keep) hash

end BtcLean.Impl.ISA.RV64.CoreEval
