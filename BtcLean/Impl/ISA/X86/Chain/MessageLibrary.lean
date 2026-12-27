import BtcLean.Impl.ISA.RV64.Chain.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.FormatLibrary

/-!
  # The messages that Core prints on x86-64

  If a transaction fails, `CheckBlock` prints its hash and the reason of the transaction into
  the message. It calls `uint256::ToString` and `tinyformat::format` for two strings.
  `CheckWitnessMalleation` prints its own name with `tinyformat::format` for one array.
  These functions stay outside the proof, as on RV64. The contracts promise a string and
  say nothing about its text, because validation never reads it.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_maker`: a call builds a string.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Maker StringAt Since Unused empty_string)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m : Memory}
  {r : Nat → Word} {f : Flags} {fs : Word}

/-- The linked address. -/
abbrev makerBase : Maker → Word
  | .hash => 0x838a50#64
  | .pair => 0x194bf0#64
  | .named => 0x42ce80#64

/-- The arguments behind the place of the result. The first function takes the address of a
hash. The second one takes the format of `CheckBlock` and two strings. The third one takes one of
the three formats of `CheckWitnessMalleation` and the name of this function. -/
def MakerArguments (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory) :
    Maker → Prop
  | .hash => Shown (reads p) 1 (r 6, 32)
  | .pair => (r 6 = coreAMD64TransactionFormatBase ∧
        Literals p coreAMD64TransactionFormatBase coreAMD64TransactionFormat m) ∧
      (Shown (reads p) 8 (r 2, 32) ∧
        ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (r 2) n bs m) ∧
      Shown (reads p) 8 (r 1, 32) ∧ ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (r 1) n bs m
  | .named => (r 6 = 0xc12530#64 ∨ r 6 = 0xc12560#64 ∨ r 6 = 0xc12588#64) ∧
      Literals p coreAMD64CommitmentFormatsBase coreAMD64CommitmentFormats m ∧
      r 2 = coreAMD64CommitmentTextsBase ∧
      Literals p coreAMD64CommitmentTextsBase coreAMD64CommitmentTexts m

/-- A call. RDI is the place of the new string. -/
structure MakerSite (p : Permissions) (H : Heap (UserData p)) (c : Maker) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The place of the string. -/
  object : Owned (reads p) (writes p) 8 (r 7, 32)
  /-- It is in use. -/
  taken : H.Owned m (r 7) 32
  /-- The stack of the function is in use. -/
  stackTaken : H.Owned m (r 4 - 16384#64) 16384
  /-- The place is not on this stack. -/
  gap : Apart (r 4 - 16384#64, 16384) (r 7, 32)
  /-- The arguments. -/
  arguments : MakerArguments p H r m c
  /-- The function may request blocks. -/
  room : ∃ k, H.room m (k + 4)

/-- The contract. Each function may use 16 KiB of the stack. -/
def makerLibrary (H : Heap (UserData p)) : Library where
  ready s := ∃ c : Maker, s.pc = makerBase c ∧ SysVEntry p 16384 s ∧ MakerSite p H c s.regs s.mem
  reply s t := CoreSha.Back s t ∧
    Since H [] [(s.regs 7, 32), (s.regs 4 - 16384#64, 16384)] 4 s.mem t.mem ∧
    ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (s.regs 7) n bs t.mem ∧
      ∀ q ∈ bs, Unused H s.mem q

/-- Every admitted call has a reply. The empty string is one. -/
theorem makerLibrary_live (H : Heap (UserData p)) (s : State) (h : (makerLibrary H).ready s) :
    ∃ t, (makerLibrary H).reply s t := by
  obtain ⟨_, _, _, site⟩ := h
  obtain ⟨heap, step, string⟩ := empty_string site.taken
  exact ⟨answer s 0#64 heap, answer_back .., (step.parts (by simpa using .inl .refl)).less
    (by decide), 0, [], by decide, string, by simp⟩

/-- A call of one of the functions. -/
theorem leads_maker (c : Maker) (cover : lib.Covers (makerLibrary H))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16392#64, 16392))
    (top : Shown (reads p) 8 (r 4, 8)) (site : MakerSite p H c r m) :
    Leads p lib ⟨makerBase c, r, f, m, fs⟩
      (Handed H ⟨makerBase c, r, f, m, fs⟩ [(r 7, 32), (r 4 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 7, 32), (r 4 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (r 7) n bs heap ∧
            ∀ q ∈ bs, Unused H m q) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨makerBase c, r, f, m, fs⟩
    ⟨c, rfl, wide_entry link df stack top _, site⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, step, built⟩ := allowed t reply
  exact ⟨back, step.keeps, step, built⟩

end BtcLean.Impl.ISA.X86.Chain
