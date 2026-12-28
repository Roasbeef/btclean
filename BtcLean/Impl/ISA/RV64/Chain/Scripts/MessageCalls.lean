import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary

/-!
# The two functions that write the text of a failed script

For a script that fails, `CheckInputScripts` asks `ScriptErrorString` for the name of the error
and puts it into the reason with `tinyformat::format`. Both return a new string. The proof does
not cover their code. It assumes a contract for them: the call returns a string that the state
object can take, and it changes only the place of the result, its stack and new blocks.

Checked claims:

* `messageLibrary_live`: every admitted call has a reply.
* `leads_message`: a call writes a new string.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}

/-- The linked address of `ScriptErrorString`. -/
abbrev scriptErrorBase : Word := 0x654132#64

/-- The linked address of `tinyformat::format<std::string>`. -/
abbrev scriptFormatBase : Word := 0x92522#64

/-- The address of the format of the reason, "mandatory-script-verify-flag-failed (%s)". -/
abbrev scriptFormatText : Word := 0x9381d8#64

/-- A call of one of the two functions. A0 is the place of the new string. -/
structure MessageCall (p : Permissions) (H : Heap (Data p)) (s : State) : Prop where
  /-- The place of the string. -/
  object : Owned p.readable p.writable 8 (s.regs 10, 32)
  /-- It is in use. -/
  taken : H.Owned s.mem (s.regs 10) 32
  /-- The stack of the function is in use. -/
  stackTaken : H.Owned s.mem (s.regs 2 - 16384#64) 16384
  /-- The place is not on this stack. -/
  gap : Apart (s.regs 2 - 16384#64, 16384) (s.regs 10, 32)
  /-- The function is `ScriptErrorString`, or it is the formatter with the format of the reason
  and a string. -/
  arguments : s.pc = scriptErrorBase ∨ s.pc = scriptFormatBase ∧ s.regs 11 = scriptFormatText ∧
    Shown p.readable 8 (s.regs 12, 32) ∧
      ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (s.regs 12) n bs s.mem
  /-- The function may request blocks. -/
  room : ∃ k, H.room s.mem (k + 4)

/-- The contract. Each function may use 16 KiB of the stack. -/
def messageLibrary (H : Heap (Data p)) : Library where
  ready s := AbiEntry p 16384 s ∧ MessageCall p H s
  reply s t := Back s t ∧
    Since H [] [(s.regs 10, 32), (s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧
    ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (s.regs 10) n bs t.mem ∧ ∀ q ∈ bs, Unused H s.mem q

/-- Every admitted call has a reply. The empty string is one. -/
theorem messageLibrary_live (H : Heap (Data p)) (s : State) (h : (messageLibrary H).ready s) :
    ∃ t, (messageLibrary H).reply s t := by
  obtain ⟨_, call⟩ := h
  obtain ⟨heap, step, string⟩ := empty_string call.taken
  exact ⟨⟨s.regs 1, s.regs, heap⟩, ⟨rfl, rfl, fun _ _ => rfl⟩,
    (step.parts (by simpa using .inl .refl)).less (by decide), 0, [], by decide, string, by simp⟩

/-- A call of one of the two functions writes a new string at A0. -/
theorem leads_message {pc : Word} (cover : lib.Covers (messageLibrary H))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (call : MessageCall p H ⟨pc, r, m⟩) :
    Leads p lib ⟨pc, r, m⟩
      (Handed H ⟨pc, r, m⟩ [(r 10, 32), (r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (r 10) n bs heap ∧ ∀ q ∈ bs, Unused H m q) := by
  have entry : AbiEntry p 16384 ⟨pc, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨pc, r, m⟩ ⟨entry, call⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, step, built⟩ := allowed t reply
  exact ⟨back, step.keeps, step, built⟩

end BtcLean.Impl.ISA.RV64.Chain
