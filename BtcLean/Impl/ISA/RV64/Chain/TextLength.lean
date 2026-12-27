import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # Text constants in Core on RV64

  Core gives the reason of a rejection as a text constant that ends with a
  zero byte. The constructor of `std::string` asks `strlen` for its length.
  The code of `strlen` stays outside the proof.

  Checked claims:
  * `Constant.text`: a text inside the read-only data of the binary.
  * The contract has a reply for every admitted call.
  * `leads_length`: a call of `strlen` returns the length.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State Text.Mapped)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (AbiEntry heapScratch)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word} {a : Word}
  {n k : Nat} {code : Array (BitVec 8)}

/-- A read-only text of `n` bytes in front of a zero byte. -/
structure TextAt (p : Permissions) (a : Word) (n : Nat) (m : Memory) : Prop where
  /-- The bytes. -/
  given : Given p 1 (a, n + 1)
  /-- The text is not at address zero. -/
  nonzero : a ≠ 0#64
  /-- It does not wrap around the address space. -/
  wrap : a.toNat + n + 1 < 2 ^ 64
  /-- No byte of the text is zero. -/
  some : ∀ i < n, m (a + BitVec.ofNat 64 i) ≠ 0#8
  /-- The byte behind the text is zero. -/
  stop : m (a + BitVec.ofNat 64 n) = 0#8

/-- A text survives changes of writable bytes. -/
theorem TextAt.frozen (h : TextAt p a n m) (keep : Frozen p m heap) : TextAt p a n heap :=
  { h with
    some := fun i lt => by
      have := h.given.byte keep (i := i) (by omega)
      rw [word] at this
      rw [this]
      exact h.some i lt
    stop := by
      have := h.given.byte keep (i := n) (by omega)
      rw [word] at this
      rw [this]
      exact h.stop }

/-- The length of a text is unique. -/
theorem TextAt.unique (h : TextAt p a n m) (other : TextAt p a k m) : n = k := by
  rcases Nat.lt_trichotomy n k with lt | eq | lt
  · exact absurd h.stop (other.some n lt)
  · exact eq
  · exact absurd other.stop (h.some k lt)

/-- The bytes from `o` on are a text of `n` bytes. -/
def textCheck (code : Array (BitVec 8)) (o n : Nat) : Bool :=
  o + n < code.size && (List.range n).all (fun i => code.getD (o + i) 0 != 0#8) &&
    code.getD (o + n) 1 == 0#8

/-- A text inside the read-only data. -/
theorem Constant.text (h : Constant p a code m) (o n : Nat) (check : textCheck code o n = true)
    {b : Word} (at_ : b = a + BitVec.ofNat 64 o) (nonzero : b ≠ 0#64)
    (wrap : b.toNat + n + 1 < 2 ^ 64) : TextAt p b n m := by
  subst at_
  simp only [textCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, beq_iff_eq] at check
  obtain ⟨⟨fit, nonzeros⟩, stop⟩ := check
  have byte (i : Nat) (le : i ≤ n) : m (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      code[o + i]! := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.bytes (o + i) (by omega)
  refine ⟨⟨shown_slice h.given.shown (by omega), h.given.fixed.part (part_slice (by omega))⟩,
    nonzero, wrap, fun i lt => ?_, ?_⟩
  · rw [byte i (by omega), getElem!_pos code (o + i) (by omega)]
    have := nonzeros i lt
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at this
  · rw [byte n le_rfl, getElem!_pos code (o + n) fit]
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at stop

/-- Linked address of strlen@plt. -/
def coreRV64TextLengthBase : Word := 0x604f0

/-- The contract of `strlen`. A0 is the text and then the length. -/
def textLibrary (p : Permissions) : Library where
  ready s := s.pc = coreRV64TextLengthBase ∧ AbiEntry p 4096 s ∧
    ∃ n, TextAt p (s.regs 10) n s.mem ∧ Apart (s.regs 2 - 4096#64, 4096) (s.regs 10, n + 1)
  reply s t := Back s t ∧ Changes (heapScratch s) s.mem t.mem ∧
    ∀ n, TextAt p (s.regs 10) n s.mem → t.regs 10 = BitVec.ofNat 64 n

/-- Every admitted call has a reply. -/
theorem textLibrary_live (p : Permissions) (s : State) (h : (textLibrary p).ready s) :
    ∃ t, (textLibrary p).reply s t := by
  obtain ⟨_, _, n, text, _⟩ := h
  refine ⟨⟨s.regs 1, fun j => if j = 10 then BitVec.ofNat 64 n else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ite_eq_right fun eq => ?_⟩, .refl, fun k other => ?_⟩
  · subst eq
    revert mem
    decide
  · rw [text.unique other]
    rfl

/-- A call of `strlen`. -/
theorem leads_length (cover : lib.Covers (textLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (text : TextAt p (r 10) n m)
    (gap : Apart (r 2 - 4096#64, 4096) (r 10, n + 1)) :
    Leads p lib ⟨394480#64, r, m⟩ (Returned ⟨394480#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q _ => q 10 = BitVec.ofNat 64 n) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨394480#64, r, m⟩
    ⟨rfl, abi_entry link stack _, n, text, gap⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, length⟩ := allowed t reply
  exact ⟨back, changes, length n text⟩

end BtcLean.Impl.ISA.RV64.Chain
