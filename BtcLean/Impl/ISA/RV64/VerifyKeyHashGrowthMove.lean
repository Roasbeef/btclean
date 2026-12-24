import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthShift

/-!
  # Resuming the builder in the allocated buffer

  Use the spare capacity given by the measured allocation to justify
  even the one-past-payload destination of a zero-length move.

  Checked claims:
  * The return reaches the common count update with the exact allocated cursor.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {cap total : Nat} {keep : Word → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller observes all three stored fields at the return. -/
theorem Grew.fields (h : Grew keep width cap s w) (few : width ≤ 3) (bound : cap ≤ 784) :
    readLE w.mem (pushObject + 28) 4 = word (width + 29) ∧
    readLE w.mem pushObject 8 = signatureBuffer ∧
    readLE w.mem (pushObject + 8) 4 = word cap := by
  obtain ⟨_, _, _, _, _, mem⟩ := h.path
  rw [mem]
  exact growthObject_fields _ few bound

/-- The growth call restores all the payload registers and both copies
of the header length for the second representation test. -/
theorem GrowthArgs.restored (args : GrowthArgs r ptr n width total s)
    (h : Grew keep width cap s w) :
    PayloadRegs r ptr n w.regs ∧ w.regs 8 = word width ∧ w.regs 20 = word width := by
  obtain ⟨_, _, _, _, a, b, regs⟩ := args
  obtain ⟨_, top, gp, tp, f, g, j, k, l, o, p, q, u, v, x, y⟩ := h.regs
  refine ⟨regs.after ?_, f.trans a, l.trans b⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> assumption

/-- Both addresses passed to the move lie inside the new allocation.
The width plus the payload length is strictly below its capacity. -/
theorem Grew.move (h : Grew keep width cap s w)
    (args : GrowthArgs r ptr n width total s) (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000) (few : width ≤ 3) (bound : cap ≤ 784)
    (fresh : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0
      signatureBuffer cap) (room : width + n < cap) :
    ∃ back, PayloadReady r ptr (signatureBuffer + word width) n w back := by
  have loaded := h.mapped script image
  obtain ⟨count, base, _⟩ := h.fields few bound
  obtain ⟨regs, cursor, old⟩ := args.restored h
  obtain ⟨a, path, shift⟩ := growthShift
    (loaded.mapped size (imageIndex coreRV64BuildSignatureScriptBase) rfl (by decide +kernel))
    (executable .buildSignature (by decide +kernel)) regs cursor old count base few
  rw [← h.pc] at path
  apply movePayload loaded size path shift
  · exact ⟨Nat.mod_one _, fresh.1.2.1.field width 1 (by omega)⟩
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact ⟨Nat.mod_one _, fresh.2.1.field (width + n) 1 (by omega)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
