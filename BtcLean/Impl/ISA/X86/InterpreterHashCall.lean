import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.InterpreterHashKind
import BtcLean.Impl.ISA.X86.InterpreterHasher
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # Calls to the hash functions from EvalScript on x86-64

  The hash opcodes keep their contexts and the inner digests in slots of
  the frame. The functions follow their contracts.

  Checked claims:
  * Each reached call satisfies the entry conditions of its contract.
  * The three calls of a hash class compute the digest of one message.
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
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {o ctx src : Word}
  {c : Hasher} {msg : List UInt8}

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

/-- The slots of the contexts and of the inner digests. -/
def hashSlots : List (Word × Nat) :=
  [(1088#64, 96), (1184#64, 96), (1280#64, 96), (1376#64, 104), (1488#64, 104), (1600#64, 104),
    (1712#64, 32), (1744#64, 32)]

/-- They lie in the frame and are not on the stack of a called function. -/
theorem hashSlots_place : ∀ z ∈ hashSlots, (z.1 + 65760#64).toNat + z.2 ≤ 67616 ∧
    SlotsApart (18446744073709547512#64, 4104) z := by decide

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

/-- The RIPEMD-160 functions belong to the code of the interpreter. The
SHA-1 functions are among the helpers of the opcodes. -/
private theorem shortText (h : Linked p m) (more : StackHelpers p m) (s : CoreShortHash.Service)
    (c : ShortHash) :
    Mapped (s.base c) (s.code c) m ∧ UserSpan p.executable (s.base c) (s.code c).size := by
  cases c <;> cases s
  · exact h .ripemdConstruct
  · exact h .ripemdWrite
  · exact h .ripemdFinalize
  · exact more .sha1Construct
  · exact more .sha1Write
  · exact more .sha1Finalize

/-- A call to a SHA-256 function with the context in the frame. -/
theorem Stage.sha {s : CoreSha.Service} (sha : lib.Covers (CoreSha.library p))
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m s.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, 104) ∈ hashSlots)
    (needs : s.needs p u)
    (next : ∀ v, CallSite E.sp fs g back v → Changes (s.writes u) u.mem v.mem →
      s.effect u v → Served p lib post v) : Served p lib post u := by
  have entry := Calling.enter call fixed df user
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨fit, gap⟩ := hashSlots_place _ slot
  have full : CoreSha.Entry p u s := by
    refine ⟨call.pc, shaText (fixed.ses.code h.work) s, entry.aligned, entry.link, df,
      entry.scratch, ?_⟩
    rw [obj]
    exact ⟨room'.load _ _ fit, room'.store _ _ fit, Calling.belowSlot call gap⟩
  exact .cover sha ⟨s, full, needs⟩ fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s call.pc
    exact next v (call.returned reply.1) keep effect

/-- A call to a RIPEMD-160 or SHA-1 function with the context in the frame. -/
private theorem Stage.shortCall {s : CoreShortHash.Service} {c : ShortHash}
    (cover : lib.Covers (CoreShortHash.library p)) (more : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m (s.base c) back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, 96) ∈ hashSlots)
    (needs : s.needs p u c)
    (next : ∀ v, CallSite E.sp fs g back v → Changes (s.writes u) u.mem v.mem →
      s.effect u v c → Served p lib post v) : Served p lib post u := by
  have entry := Calling.enter call fixed df user
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨fit, gap⟩ := hashSlots_place _ slot
  have below : DisjointRead (u.regs 4 - 4096) 4104 (u.regs 7) 96 :=
    obj ▸ Calling.belowSlot call gap
  have ready : (CoreShortHash.library p).ready u :=
    ⟨s, c, call.pc, entry,
      shortText (fixed.linked.work fixed.ses h.work) (more.work fixed.ses h.work) s c,
      ⟨obj ▸ room'.load _ _ fit, below⟩, ⟨obj ▸ room'.store _ _ fit, below⟩, needs⟩
  exact .cover cover ready fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s c call.pc
    exact next v (call.returned reply.1) keep effect

/-- What the calls to the hash classes need. -/
structure HashCode (p : Permissions) (lib : Library) (base : Memory) : Prop where
  /-- The SHA-256 functions. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The RIPEMD-160 and SHA-1 functions. -/
  short : lib.Covers (CoreShortHash.library p)
  /-- The code of SHA-1 is linked with the helpers. -/
  helpers : StackHelpers p base

/-- The constructor starts an empty message. -/
theorem Stage.hashConstruct (code : HashCode p lib base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m c.construct back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (next : ∀ v, CallSite E.sp fs g back v →
      Changes (spots E.sp [(18446744073709547512#64, 4096), (o, c.size)]) u.mem v.mem →
      c.Holds v.mem (E.sp + o) [] → Served p lib post v) : Served p lib post u := by
  cases c with
  | sha256 =>
    refine h.sha (s := .construct) code.sha fixed call df user obj slot trivial
      fun v site keep held => ?_
    simp only [CoreSha.Service.writes, Calling.lowest call, obj] at keep
    exact next v site keep (obj ▸ held)
  | short c =>
    refine h.shortCall (s := .construct) code.short code.helpers fixed call df user obj slot trivial
      fun v site keep held => ?_
    simp only [CoreShortHash.Service.writes, Calling.lowest call, obj] at keep
    exact next v site keep (obj ▸ held)

/-- Write takes the whole message. -/
theorem Stage.hashWrite (code : HashCode p lib base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m c.write back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (src : u.regs 6 = a) (count : u.regs 2 = word j) (small : j < 2 ^ 47)
    (read : UserSpan p.readable a j) (below : DisjointRead (u.regs 4 - 4096) 4104 a j)
    (gap : DisjointRead (E.sp + o) c.size a j) (init : c.Holds u.mem (E.sp + o) [])
    (data : ShaReply.argument u.mem a (word j) = msg)
    (next : ∀ v, CallSite E.sp fs g back v →
      Changes (spots E.sp [(18446744073709547512#64, 4096), (o, c.size)]) u.mem v.mem →
      c.Holds v.mem (E.sp + o) msg → v.regs 0 = E.sp + o → Served p lib post v) :
    Served p lib post u := by
  have size : (word j).toNat = j := Counts.value (by omega)
  cases c with
  | sha256 =>
    refine h.sha (s := .write) code.sha fixed call df user obj slot ⟨?_, ?_, ?_⟩
      fun v site keep effect => ?_
    · rwa [src, count, size]
    · rwa [src, count, size, obj]
    · rwa [src, count, size]
    · obtain ⟨full, r0⟩ := effect
      rw [obj, src, count, data] at full
      have len : msg.length = j := by rw [← data, ShaReply.argument, List.length_ofFn, size]
      have held := full [] init (by simp; omega)
      simp only [CoreSha.Service.writes, Calling.lowest call, obj] at keep
      exact next v site keep held (r0.trans obj)
  | short c =>
    refine h.shortCall (s := .write) code.short code.helpers fixed call df user obj slot
      ⟨obj.symm ▸ init, ⟨?_, ?_⟩, ?_⟩ fun v site keep effect => ?_
    · rwa [src, count, size]
    · rwa [src, count, size]
    · rwa [src, count, size, obj]
    · obtain ⟨held, r0⟩ := effect
      rw [obj, src, count, data] at held
      simp only [CoreShortHash.Service.writes, Calling.lowest call, obj] at keep
      exact next v site keep held (r0.trans obj)

/-- Finalize stores the digest. -/
theorem Stage.hashFinalize (code : HashCode p lib base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m c.finalize back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (dst : u.regs 6 = a) (write : UserSpan p.writable a c.width)
    (below : DisjointRead (u.regs 4 - 4096) 4104 a c.width)
    (gap : DisjointRead (E.sp + o) c.size a c.width) (held : c.Holds u.mem (E.sp + o) msg)
    (next : ∀ v, CallSite E.sp fs g back v →
      Changes ((a, c.width) :: spots E.sp [(18446744073709547512#64, 4096), (o, c.size)])
        u.mem v.mem →
      ShaReply.argument v.mem a (word c.width) = c.digest msg → Served p lib post v) :
    Served p lib post u := by
  have order {x y z : Word × Nat} {heap : Memory} (keep : Changes [x, y, z] u.mem heap) :
      Changes [z, x, y] u.mem heap := keep.mono (by simp)
  cases c with
  | sha256 =>
    refine h.sha (s := .finalize) code.sha fixed call df user obj slot ⟨?_, ?_, ?_⟩
      fun v site keep effect => ?_
    · rwa [dst]
    · rwa [dst, obj]
    · rwa [dst]
    · have hash := effect msg (obj.symm ▸ held)
      rw [dst] at hash
      simp only [CoreSha.Service.writes, Calling.lowest call, obj, dst] at keep
      exact next v site (order keep) hash
  | short c =>
    refine h.shortCall (s := .finalize) code.short code.helpers fixed call df user obj slot
      ⟨⟨?_, ?_⟩, ?_⟩ fun v site keep effect => ?_
    · rwa [dst]
    · rwa [dst]
    · rwa [dst, obj]
    · have hash := effect msg (obj.symm ▸ held)
      rw [dst] at hash
      simp only [CoreShortHash.Service.writes, Calling.lowest call, obj, dst] at keep
      exact next v site (order keep) hash

end BtcLean.Impl.ISA.X86.Interpreter
