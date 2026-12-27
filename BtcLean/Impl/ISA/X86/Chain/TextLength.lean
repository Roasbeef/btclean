import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The length of a text constant in Core on x86-64

  The constructor of `std::string` asks `strlen` for the length of a text
  constant. The code of `strlen` stays outside the proof.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_length`: a call of `strlen` returns the length.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TextAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {n : Nat}

/-- The contract of `strlen`. RDI is the text, and RAX is the length. -/
def textLibrary (p : Permissions) : Library where
  ready s := s.pc = 365616#64 ∧ SysVEntry p 4096 s ∧ ∃ n, TextAt (user p) (s.regs 7) n s.mem ∧
    Apart (s.regs 4 - 4096#64, 4104) (s.regs 7, n + 1)
  reply s t := CoreSha.Back s t ∧ Changes [scratch s] s.mem t.mem ∧
    ∀ n, TextAt (user p) (s.regs 7) n s.mem → t.regs 0 = BitVec.ofNat 64 n

/-- Every admitted call has a reply. -/
theorem textLibrary_live (p : Permissions) (s : State) (h : (textLibrary p).ready s) :
    ∃ t, (textLibrary p).reply s t := by
  obtain ⟨_, _, n, text, _⟩ := h
  refine ⟨{ s with
    pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then BitVec.ofNat 64 n
      else if j = dfSlot then 0 else s.regs j }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, .refl,
    fun k other => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]
  · rw [text.unique other]
    rfl

/-- A call of `strlen`. -/
theorem leads_length (cover : lib.Covers (textLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (text : TextAt (user p) (r 7) n m)
    (gap : Apart (r 4 - 4096#64, 4104) (r 7, n + 1)) :
    Leads p lib ⟨365616#64, r, f, m, fs⟩ (Returned saved ⟨365616#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)] fun q _ => q 0 = BitVec.ofNat 64 n) := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  obtain ⟨ready, live, allowed⟩ := cover ⟨365616#64, r, f, m, fs⟩
    ⟨rfl, ⟨by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
      omega, ⟨top.read, link⟩, df, low.read, low.write⟩, n, text, gap⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, length⟩ := allowed t reply
  exact .of back changes (length n text)

end BtcLean.Impl.ISA.X86.Chain
