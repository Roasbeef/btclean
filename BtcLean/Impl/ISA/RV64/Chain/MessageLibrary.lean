import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The messages that Core prints on RV64

  If a transaction fails, `CheckBlock` prints its hash and the reason of the transaction into
  the message. It calls `uint256::ToString` and `tinyformat::format` for two strings.
  `CheckWitnessMalleation` prints its own name with `tinyformat::format` for one array.
  These functions use the hex printer and the streams of the C++ library, so they stay
  outside the proof. The contracts promise a string and say nothing about its text,
  because validation never reads it.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_maker`: a call builds a string.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}

/-- The three functions. -/
inductive Maker where
  /-- `uint256::ToString`. -/
  | hash
  /-- `tinyformat::format<std::string, std::string>`. -/
  | pair
  /-- `tinyformat::format<char[23]>`. -/
  | named

/-- The linked address. -/
abbrev Maker.base : Maker → Word
  | .hash => 0x654fa0#64
  | .pair => 0xb9b44#64
  | .named => 0x2fafde#64

/-- The arguments behind the place of the result. The first function takes the address of a
hash. The second one takes the format of `CheckBlock` and two strings. The third one takes one of
the three formats of `CheckWitnessMalleation` and the name of this function. -/
def Maker.Arguments (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (m : Memory) :
    Maker → Prop
  | .hash => Shown p.readable 1 (r 11, 32)
  | .pair => (r 11 = 0x93adc8#64 ∧ Constant p coreRV64BlockTextsBase coreRV64BlockTexts m) ∧
      (Shown p.readable 8 (r 12, 32) ∧ ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (r 12) n bs m) ∧
      Shown p.readable 8 (r 13, 32) ∧ ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (r 13) n bs m
  | .named => (r 11 = 0x937808#64 ∨ r 11 = 0x937858#64 ∨ r 11 = 0x937898#64) ∧
      r 12 = 0x9377f0#64 ∧ Constant p coreRV64CommitmentTextsBase coreRV64CommitmentTexts m

/-- A call. A0 is the place of the new string. -/
structure MakerSite (p : Permissions) (H : Heap (Data p)) (c : Maker) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The place of the string. -/
  object : Owned p.readable p.writable 8 (r 10, 32)
  /-- It is in use. -/
  taken : H.Owned m (r 10) 32
  /-- The stack of the function is in use. -/
  stackTaken : H.Owned m (r 2 - 16384#64) 16384
  /-- The place is not on this stack. -/
  gap : Apart (r 2 - 16384#64, 16384) (r 10, 32)
  /-- The arguments. -/
  arguments : c.Arguments p H r m
  /-- The function may request blocks. -/
  room : ∃ k, H.room m (k + 4)

/-- The contract. Each function may use 16 KiB of the stack. -/
def makerLibrary (H : Heap (Data p)) : Library where
  ready s := ∃ c : Maker, s.pc = c.base ∧ AbiEntry p 16384 s ∧ MakerSite p H c s.regs s.mem
  reply s t := Back s t ∧
    Since H [] [(s.regs 10, 32), (s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧
    ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (s.regs 10) n bs t.mem ∧ ∀ q ∈ bs, Unused H s.mem q

/-- Every admitted call has a reply. The empty string is one. -/
theorem makerLibrary_live (H : Heap (Data p)) (s : State) (h : (makerLibrary H).ready s) :
    ∃ t, (makerLibrary H).reply s t := by
  obtain ⟨_, _, _, site⟩ := h
  obtain ⟨heap, step, string⟩ := empty_string site.taken
  exact ⟨⟨s.regs 1, s.regs, heap⟩, ⟨rfl, rfl, fun _ _ => rfl⟩,
    (step.parts (by simpa using .inl .refl)).less (by decide), 0, [], by decide, string, by simp⟩

/-- A call of one of the functions. -/
theorem leads_maker (c : Maker) (cover : lib.Covers (makerLibrary H))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (site : MakerSite p H c r m) :
    Leads p lib ⟨c.base, r, m⟩
      (Handed H ⟨c.base, r, m⟩ [(r 10, 32), (r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (r 10) n bs heap ∧ ∀ q ∈ bs, Unused H m q) := by
  have entry : AbiEntry p 16384 ⟨c.base, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨c.base, r, m⟩ ⟨c, rfl, entry, site⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, step, built⟩ := allowed t reply
  exact ⟨back, step.keeps, step, built⟩

end BtcLean.Impl.ISA.RV64.Chain
