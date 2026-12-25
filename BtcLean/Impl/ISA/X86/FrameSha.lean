import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.FrameState

/-!
  # A SHA-256 call from the frame of a routine on x86-64

  The hash context is a local variable of the routine.

  Checked claims:
  * Each reached call satisfies the entry conditions of its contract.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs back sp o : Word} {A : FrameShape}
  {rest mine blocks : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop}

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

/-- The slots that a SHA-256 function may use below the frame. -/
def shaSlots : Word × Nat := (18446744073709547512#64, 4104)

/-- What a SHA-256 function uses below the frame. -/
theorem sha_below {pc : Word} (call : Calling sp fs g m pc back u) :
    u.regs 4 - 4096 = sp + 18446744073709547512#64 := by
  rw [call.top]
  exact callStack_eq sp

/-- A call to a SHA-256 function with its context at `o`. -/
theorem FrameState.sha {s : CoreSha.Service} (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start A sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp rest)
    (call : Calling sp fs g m s.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = sp + o) (fit : A.Fits [(o, 104)])
    (gap : SlotsApart shaSlots (o, 104)) (needs : s.needs p u)
    (next : ∀ v, CallSite sp fs g back v → Changes (s.writes u) u.mem v.mem → s.effect u v →
      Served p lib post v) : Served p lib post u := by
  have low := fixed.usable.low
  have room : ∀ {o : Word} {n : Nat}, A.Fits [(o, n)] →
      UserSpan p.readable (sp + o) n ∧ UserSpan p.writable (sp + o) n := fun {o n} fit =>
    ⟨fixed.room.load _ _ (fit _ (List.mem_singleton_self _)),
      fixed.room.store _ _ (fit _ (List.mem_singleton_self _))⟩
  have entry : SysVEntry p 4096 u := by
    refine call.entry df fixed.room.aligned user ?_ ?_
    · rw [callStack_eq]
      exact (room low).1
    · rw [callStack_eq]
      exact (room low).2
  have full : CoreSha.Entry p u s := by
    refine ⟨call.pc, shaText (fixed.ses.code h.work) s, entry.aligned, entry.link, df,
      entry.scratch, ?_⟩
    rw [obj]
    refine ⟨(room fit).1, (room fit).2, ?_⟩
    rw [CoreSha.Below, sha_below call]
    exact (SlotsApart.spots (sp := sp) gap).reads
  exact .cover cover ⟨s, full, needs⟩ fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s call.pc
    exact next v (call.returned reply.1) keep effect

end BtcLean.Impl.ISA.X86
