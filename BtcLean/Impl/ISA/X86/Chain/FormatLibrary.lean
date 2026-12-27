import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The printed version number in Core on x86-64

  A rejection for an old version prints the version into the reason and into the
  message with `tinyformat::format<int>`. The function uses the streams of the
  C++ library, so it stays outside the proof. The contract covers the two
  formats of `ContextualCheckBlockHeader`. It promises a string and says
  nothing about its text, because validation never reads it.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `answer_back`: a state that a reply may have.
  * `leads_format`: a call builds a string.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (StringAt Since Unused empty_string)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m : Memory}
  {r : Nat → Word} {f : Flags} {fs : Word}

/-- The arguments of a call. RDI is the place of the new string, RSI the format and
RDX the number. -/
structure FormatSite (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The place of the string. -/
  object : Owned (reads p) (writes p) 8 (r 7, 32)
  /-- It is in use. -/
  taken : H.Owned m (r 7) 32
  /-- The stack of the function is in use. -/
  stackTaken : H.Owned m (r 4 - 16384#64) 16384
  /-- The place is not on this stack. -/
  gap : Apart (r 4 - 16384#64, 16384) (r 7, 32)
  /-- The two formats. -/
  format : r 6 = 0xc12d78#64 ∨ r 6 = 0xc16c0a#64
  /-- The read-only data with the first format. -/
  texts : Literals p coreAMD64ContextTextsBase coreAMD64ContextTexts m
  /-- The read-only data with the second format. -/
  reasons : Literals p coreAMD64ContextReasonsBase coreAMD64ContextReasons m
  /-- The number. -/
  number : Shown (reads p) 4 (r 2, 4)
  /-- The function may request blocks. -/
  room : ∃ k, H.room m (k + 4)

/-- The contract of `tinyformat::format<int>`. The function may use 16 KiB of the
stack. -/
def formatLibrary (H : Heap (UserData p)) : Library where
  ready s := s.pc = 1655296#64 ∧ SysVEntry p 16384 s ∧ FormatSite p H s.regs s.mem
  reply s t := CoreSha.Back s t ∧
    Since H [] [(s.regs 7, 32), (s.regs 4 - 16384#64, 16384)] 4 s.mem t.mem ∧
    ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (s.regs 7) n bs t.mem ∧
      ∀ q ∈ bs, Unused H s.mem q

/-- A state behind the call that was entered in `s`. The result is `v`. -/
def answer (s : State) (v : Word) (heap : Memory) : State :=
  { s with
    pc := readLE s.mem (s.regs 4) 8
    mem := heap
    regs := fun j =>
      if j = 4 then s.regs 4 + 8 else if j = dfSlot then 0 else if j = 0 then v else s.regs j }

/-- This state keeps what a function has to keep. -/
theorem answer_back (s : State) (v : Word) (heap : Memory) :
    CoreSha.Back s (answer s v heap) := by
  refine ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [answer, State.directionFlag, dfSlot]

/-- The entry of a function that may use 16 KiB of the stack. -/
theorem wide_entry (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16392#64, 16392))
    (top : Shown (reads p) 8 (r 4, 8)) (pc : Word) : SysVEntry p 16384 ⟨pc, r, f, m, fs⟩ := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 16384#64, 16384) := by region
  refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- Every admitted call has a reply. The empty string is one. -/
theorem formatLibrary_live (H : Heap (UserData p)) (s : State) (h : (formatLibrary H).ready s) :
    ∃ t, (formatLibrary H).reply s t := by
  obtain ⟨heap, step, string⟩ := empty_string h.2.2.taken
  exact ⟨answer s 0#64 heap, answer_back .., (step.parts (by simpa using .inl .refl)).less
    (by decide), 0, [], by decide, string, by simp⟩

/-- A call of `tinyformat::format<int>`. -/
theorem leads_format (cover : lib.Covers (formatLibrary H))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16392#64, 16392))
    (top : Shown (reads p) 8 (r 4, 8)) (site : FormatSite p H r m) :
    Leads p lib ⟨1655296#64, r, f, m, fs⟩
      (Handed H ⟨1655296#64, r, f, m, fs⟩ [(r 7, 32), (r 4 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 7, 32), (r 4 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (r 7) n bs heap ∧
            ∀ q ∈ bs, Unused H m q) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨1655296#64, r, f, m, fs⟩
    ⟨rfl, wide_entry link df stack top _, site⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, step, built⟩ := allowed t reply
  exact ⟨back, step.keeps, step, built⟩

end BtcLean.Impl.ISA.X86.Chain
