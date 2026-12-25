import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreFrameState
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # Library calls from the frame of a routine on RV64

  A routine calls the SHA-256 functions, memset and memcmp. They use 4 KiB
  below its stack pointer.

  Checked claims:
  * Each reached call satisfies the entry conditions of its contract.
  * memcmp returns zero exactly for equal ranges.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages (coreRV64MemcmpPLTBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell back sp a b : Word} {A : FrameShape}
  {rest mine blocks : List (Word × Nat)} {j k : Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The SHA-256 functions and memset belong to the code of the signature
check. -/
private theorem shaText (h : Linked p m) (s : CoreSha.Service) :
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

/-- What a called function uses below the frame. -/
theorem call_below (top : u.regs 2 = sp) :
    u.regs 2 - 4096 = sp + 18446744073709547520#64 := by
  rw [top]
  exact callStack_eq sp

/-- The called function can use the stack below the frame. -/
private theorem scratch (fixed : FrameFixed p H lib S base cell A sp rest) (top : u.regs 2 = sp) :
    Span p.readable (u.regs 2 - 4096) 4096 ∧ Span p.writable (u.regs 2 - 4096) 4096 := by
  have fit := fixed.calls _ (List.mem_singleton_self _)
  rw [call_below top]
  exact ⟨fixed.room.span _ _ fit, fixed.room.own _ _ fit⟩

/-- A call to a SHA-256 function or to memset. -/
theorem FrameState.sha {s : CoreSha.Service} (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start A sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest)
    (call : Calling sp g m s.base back u) (even : back.toNat % 2 = 0) (needs : s.needs p u)
    (next : ∀ v, CallSite sp g back v → Changes (s.writes u) u.mem v.mem → s.effect u v →
      Served p lib post v) : Served p lib post u := by
  have full : CoreSha.Entry p u s :=
    ⟨call.pc, shaText (fixed.ses.code h.work) s, by rw [call.top]; exact fixed.frame.aligned,
      by rwa [call.link], scratch fixed call.top⟩
  exact .cover cover ⟨s, full, needs⟩ fun v reply => by
    obtain ⟨keep, effect⟩ := reply.2 s call.pc
    exact next v (call.returned reply.1) keep effect

/-- memcmp compares two ranges. -/
theorem FrameState.compare (cover : lib.Covers (compareLibrary p))
    (h : FrameState H S base start A sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m coreRV64MemcmpPLTBase back u)
    (even : back.toNat % 2 = 0) (short : j < 2 ^ 64) (left : u.regs 10 = a) (right : u.regs 11 = b)
    (count : u.regs 12 = word j)
    (read : Span p.readable a j ∧ Apart (sp + 18446744073709547520#64, 4096) (a, j))
    (read' : Span p.readable b j ∧ Apart (sp + 18446744073709547520#64, 4096) (b, j))
    (next : ∀ v, CallSite sp g back v →
      (v.regs 10 = 0 ↔
        ShaReply.argument u.mem a (word j) = ShaReply.argument u.mem b (word j)) →
      Changes (spots sp callSlots) u.mem v.mem →
      FrameState H S base start A sp rest mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  have value : (word j).toNat = j := X86.Counts.value short
  have low := call_below call.top
  have ready : (compareLibrary p).ready u := by
    refine ⟨call.pc, ⟨by rw [call.top]; exact fixed.frame.aligned, by rwa [call.link],
      scratch fixed call.top⟩, ?_, ?_, ?_, ?_⟩
    · rw [left, count, value]
      exact read.1
    · rw [right, count, value]
      exact read'.1
    · rw [CoreSha.Below, low, left, count, value]
      exact read.2.reads
    · rw [CoreSha.Below, low, right, count, value]
      exact read'.2.reads
  refine .cover cover ready fun v reply => ?_
  obtain ⟨back', keep, answer, wide⟩ := reply
  rw [low] at keep
  have keep : Changes (spots sp callSlots) u.mem v.mem := keep
  refine next v (call.returned back') ?_ keep
    (h.store (rs := []) (os := callSlots) fixed keep (by simp) fixed.calls above.gap above.fits)
  have zero := Core.Memcmp.Result.zero answer
  rw [left, right, count] at zero
  refine Iff.trans ?_ zero
  constructor
  · intro eq
    rw [eq]
    rfl
  · intro eq
    rw [← wide, eq]
    rfl

end BtcLean.Impl.ISA.RV64.CoreSpend
