import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.Spend.BodyAlignedKept
import BtcLean.Impl.ISA.X86.GoNested

/-!
  # The engine of btcd for a version-zero witness program on x86-64

  For such a program a signature check also reads the amount of the spent
  output and the three cached hashes of the transaction.

  Checked claims:
  * These inputs lie outside the frame of a routine, and its steps keep them.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend.TxRead (Aligned Spans)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The engine at `vm` runs the script of a witness program and spends the
output of `ctx`. -/
structure WitnessInputs (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (vm : Word)
    (ctx : SpendContext) : Prop where
  /-- There is a witness program. -/
  program : Source p H a m (vm + 392) 8 ∧ readLE m (vm + 392) 8 ≠ 0
  /-- Its version is zero. -/
  version : Source p H a m (vm + 384) 8 ∧ readLE m (vm + 384) 8 = 0
  /-- The amount of the spent output. -/
  amount : Source p H a m (vm + 416) 8 ∧ UInt64.ofBitVec (readLE m (vm + 416) 8) = ctx.amount
  /-- The engine has cached hashes. -/
  cache : Source p H a m (vm + 96) 8 ∧ readLE m (vm + 96) 8 ≠ 0
  /-- They belong to the transaction. -/
  hashes : CachedHashes (Reads p H a m) m (readLE m (vm + 96) 8) ctx.tx.body
  /-- The parts of the transaction are aligned. -/
  lined : Aligned m (vm + 8)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m heap start : Memory} {vm sp g : Word}
  {ctx : SpendContext} {I : Word → Prop} {k d top depth cost : Nat} {L : Layout}
  {l : Segwit.Fields}

/-- The inputs of a routine are inputs below its frame. -/
theorem WitnessInputs.within (h : WitnessInputs p H a m vm ctx) (f : GoFrame p H a g I start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    WitnessInputs p H (a.callee k d top) m vm ctx where
  program := ⟨h.program.1.callee f.held deep fits, h.program.2⟩
  version := ⟨h.version.1.callee f.held deep fits, h.version.2⟩
  amount := ⟨h.amount.1.callee f.held deep fits, h.amount.2⟩
  cache := ⟨h.cache.1.callee f.held deep fits, h.cache.2⟩
  hashes := h.hashes.now (fun _ r => r.callee f.held deep fits) fun _ _ => rfl
  lined := h.lined

/-- The steps of a routine keep its inputs. -/
theorem WitnessInputs.after (h : WitnessInputs p H ⟨sp, depth, L.top⟩ m vm ctx)
    (tx : Spans (Reads p H ⟨sp, depth, L.top⟩ m) m (vm + 8))
    (k : Kept p H L sp g depth I start m l cost heap) :
    WitnessInputs p H ⟨sp, depth, L.top⟩ heap vm ctx := by
  have load {b : Word} (h : Source p H ⟨sp, depth, L.top⟩ m b 8) :
      readLE heap b 8 = readLE m b 8 := by
    have same := k.load h 0 8 (by decide)
    rwa [BitVec.add_zero] at same
  exact {
    program := ⟨k.source h.program.1, by rw [load h.program.1]; exact h.program.2⟩
    version := ⟨k.source h.version.1, (load h.version.1).trans h.version.2⟩
    amount := ⟨k.source h.amount.1, by rw [load h.amount.1]; exact h.amount.2⟩
    cache := ⟨k.source h.cache.1, by rw [load h.cache.1]; exact h.cache.2⟩
    hashes := by
      rw [load h.cache.1]
      exact h.hashes.now (fun _ r => r.grown k.effect.grown) fun _ => k.byte
    lined := h.lined.kept (fun _ => k.byte) tx }

end BtcLean.Impl.ISA.X86
