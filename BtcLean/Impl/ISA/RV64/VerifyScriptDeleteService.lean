import BtcLean.Impl.ISA.RV64.VerifyScriptCodeCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteMove

/-!
  # Allocator replies inside FindAndDelete

  The scan of a long script code moves its result to the heap. It asks
  for the first buffer with malloc, for a larger one with realloc, and
  releases the script that it no longer needs. This service answers
  those requests at their exact return links and leaves every earlier
  reply unchanged. The realloc request is answered at the linked PLT
  entry, because the memory image does not contain that stub.

  Checked claims:
  * The first buffer, its header copy, each growth and both releases have a reply.
  * No earlier reply of the CHECKSIG service changes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions respond move)
open VerifyWitness (allocate)
open Tokenizer (word)
open KeyHash (respondCode codeBuffer deleteFrame)

set_option maxRecDepth 65536

variable {s t u : State}

/-- The local result starts 72 bytes into the deletion frame. -/
def resultObject : Word := deleteFrame + 72

/-- The scan result has its own region, apart from both input buffers. -/
def resultBuffer : Word := 0x4800000

/-- The linked PLT entry of realloc. -/
def reallocEntry : Word := 0x60cd0

/-- Replies to the requests that only a long script code makes. -/
def respondDelete (s : State) : Option State :=
  if s.pc = 0x5500 ∧ (s.regs 1 = coreRV64FindAndDeleteBase + 490 ∨
      s.regs 1 = coreRV64FindAndDeleteBase + 1010) ∧
      28 < (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 15000 then
    some (allocate s resultBuffer)
  else if s.pc = 0x5700 ∧ (s.regs 1 = coreRV64FindAndDeleteBase + 518 ∨
      s.regs 1 = coreRV64FindAndDeleteBase + 1034) ∧
      s.regs 10 = resultBuffer ∧ s.regs 11 = resultObject ∧ (s.regs 12).toNat ≤ 28 then
    some (move s)
  else if s.pc = reallocEntry ∧ (s.regs 1 = coreRV64FindAndDeleteBase + 432 ∨
      s.regs 1 = coreRV64FindAndDeleteBase + 874) ∧ s.regs 10 = resultBuffer ∧
      28 < (s.regs 11).toNat ∧ (s.regs 11).toNat ≤ 15000 then
    some (allocate s resultBuffer)
  else if s.pc = 0x5600 ∧
      (s.regs 1 = coreRV64FindAndDeleteBase + 840 ∧ s.regs 10 = resultBuffer ∨
        s.regs 1 = coreRV64FindAndDeleteBase + 900 ∧ s.regs 10 = codeBuffer ∨
        s.regs 1 = coreRV64EvalCheckSigBase + 634 ∧ s.regs 10 = resultBuffer) then
    some ⟨s.regs 1, s.regs, s.mem⟩
  else respondCode s

/-- A zero-length move is answered by the original service. -/
theorem respondDelete_move (pc : s.pc = 0x5300) : respondDelete s = respond s := by
  rw [respondDelete, respondCode, pc]
  simp (config := { decide := true })

/-- The free of the signature push is answered by the original service. -/
theorem respondDelete_release (pc : s.pc = 0x5600)
    (link : s.regs 1 = coreRV64EvalCheckSigBase + 604) : respondDelete s = respond s := by
  rw [respondDelete, respondCode, pc, link]
  simp (config := { decide := true })

/-- One checked run, or one answered request. -/
def Leg (s t : State) : Prop :=
  CheckedTrace permissions s t ∨ respondDelete s = some t

/-- The scan alternates checked runs and answered requests. -/
def Steps (s t : State) : Prop := Relation.ReflTransGen Leg s t

theorem Steps.checked (path : CheckedTrace permissions s t) : Steps s t :=
  .single (.inl path)

theorem Steps.reply (answer : respondDelete s = some t) : Steps s t :=
  .single (.inr answer)

theorem Steps.trans (h : Steps s t) (tail : Steps t u) : Steps s u :=
  Relation.ReflTransGen.trans h tail

theorem Steps.append (h : Steps s t) (tail : CheckedTrace permissions t u) : Steps s u :=
  h.trans (.checked tail)

/-- The insertion helper's zero-length move is one request and its reply. -/
theorem Steps.shift {link top src dst : Word} (h : KeyHash.ZeroMove link top src dst s t) :
    Steps s t := by
  obtain ⟨a, path, pc, _, _, _, _, _, _, _, _, _, answer, _⟩ := h
  exact (Steps.checked path).trans (.reply ((respondDelete_move pc).trans answer))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
