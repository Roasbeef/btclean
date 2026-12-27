import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.StringAt
import BtcLean.Impl.ISA.RV64.Chain.TextLength

/-!
  # The printed version number in Core on RV64

  A rejection for an old version prints the version into the reason and into the
  message with `tinyformat::format<int>`. The function uses the streams of the
  C++ library, so it stays outside the proof. The contract covers the two
  formats of `ContextualCheckBlockHeader`. It promises a string and says
  nothing about its text, because validation never reads it.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_format`: a call builds a string.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}

/-- Linked address of `tinyformat::format<int>`. -/
def coreRV64FormatBase : Word := 0xb988c

/-- The arguments of a call. A0 is the place of the new string, A1 the format and
A2 the number. -/
structure FormatSite (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The place of the string. -/
  object : Owned p.readable p.writable 8 (r 10, 32)
  /-- It is in use. -/
  taken : H.Owned m (r 10) 32
  /-- The stack of the function is in use. -/
  stackTaken : H.Owned m (r 2 - 16384#64) 16384
  /-- The place is not on this stack. -/
  gap : Apart (r 2 - 16384#64, 16384) (r 10, 32)
  /-- The two formats. -/
  format : r 11 = 0x937de0#64 ∨ r 11 = 0x937df8#64
  /-- The read-only data with the formats. -/
  texts : Constant p coreRV64HeaderContextTextsBase coreRV64HeaderContextTexts m
  /-- The number. -/
  number : Shown p.readable 4 (r 12, 4)
  /-- The function may request blocks. -/
  room : ∃ k, H.room m (k + 4)

/-- The contract of `tinyformat::format<int>`. The function may use 16 KiB of the
stack. -/
def formatLibrary (H : Heap (Data p)) : Library where
  ready s := s.pc = coreRV64FormatBase ∧ AbiEntry p 16384 s ∧ FormatSite p H s.regs s.mem
  reply s t := Back s t ∧
    Since H [] [(s.regs 10, 32), (s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧
    ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (s.regs 10) n bs t.mem ∧ ∀ q ∈ bs, Unused H s.mem q

/-- An empty string at `a`. -/
theorem empty_string {a : Word} (taken : H.Owned m a 32) :
    ∃ heap, Since H [] [(a, 32)] 0 m heap ∧ StringAt p H a 0 [] heap := by
  refine ⟨storeLE 8 (storeLE 8 m a (a + 16#64)) (a + 8#64) 0#64,
    .changes (by region) (by simpa using taken), ⟨?_, _, ?_, .inl ⟨rfl, by decide, rfl⟩⟩⟩ <;>
  rv_fact

/-- Every admitted call has a reply. The empty string is one. -/
theorem formatLibrary_live (H : Heap (Data p)) (s : State) (h : (formatLibrary H).ready s) :
    ∃ t, (formatLibrary H).reply s t := by
  obtain ⟨heap, step, string⟩ := empty_string h.2.2.taken
  exact ⟨⟨s.regs 1, s.regs, heap⟩, ⟨rfl, rfl, fun _ _ => rfl⟩,
    (step.parts (by simpa using .inl .refl)).less (by decide), 0, [], by decide, string, by simp⟩

/-- A call of `tinyformat::format<int>`. -/
theorem leads_format (cover : lib.Covers (formatLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384)) (site : FormatSite p H r m) :
    Leads p lib ⟨759948#64, r, m⟩
      (Handed H ⟨759948#64, r, m⟩ [(r 10, 32), (r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (r 10) n bs heap ∧ ∀ q ∈ bs, Unused H m q) := by
  have entry : AbiEntry p 16384 ⟨759948#64, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨759948#64, r, m⟩ ⟨rfl, entry, site⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, step, built⟩ := allowed t reply
  exact ⟨back, step.keeps, step, built⟩

end BtcLean.Impl.ISA.RV64.Chain
