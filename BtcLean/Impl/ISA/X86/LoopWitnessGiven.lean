import BtcLean.Impl.ISA.X86.LoopSpend
import BtcLean.Impl.ISA.X86.LoopWitnessImage

/-!
  # The amount and the cached hashes in btcd's engine on x86-64

  The BIP143 signature hash covers the amount of the spent output. NewEngine
  stores this amount in the engine. It also stores a pointer to three hashes of
  the transaction that its caller has computed. No opcode changes them.

  Checked claims:
  * These facts depend only on the inputs, and more inputs do no harm.
  * They supply what the signature opcodes need in a witness program.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Script (SpendContext)

/-- The engine at `vm` holds the amount of the spent output and the hashes of
the transaction. -/
structure WitnessGiven (p : Permissions) (ctx : SpendContext) (vm : Word) (I : Word → Prop)
    (m : Memory) : Prop where
  /-- The amount and the pointer to the hashes are inputs. -/
  own : Span (Seen p I) (vm + 416) 8 ∧ Span (Seen p I) (vm + 96) 8
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (readLE m (vm + 416) 8) = ctx.amount
  /-- The engine has cached hashes. -/
  present : readLE m (vm + 96) 8 ≠ 0
  /-- They belong to the transaction. -/
  hashes : CachedHashes (Seen p I) m (readLE m (vm + 96) 8) ctx.tx.body

variable {p : Permissions} {ctx : SpendContext} {vm mark sc : Word} {I J : Word → Prop}
  {m heap : Memory} {lib : Library} {H : GoHeap} {f : Fees}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem WitnessGiven.steady (h : WitnessGiven p ctx vm I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : WitnessGiven p ctx vm J heap := by
  have amount := read_steady h.own.1 same
  have hashes := read_steady h.own.2 same
  exact {
    own := ⟨span_steady h.own.1 same, span_steady h.own.2 same⟩
    amount := amount.symm ▸ h.amount
    present := hashes.symm ▸ h.present
    hashes := hashes.symm ▸ h.hashes.now (fun x s => ⟨s.1, (same x s.2).1⟩)
      fun x s => (same x s.2).2 }

/-- What the signature opcodes need in a witness program. -/
theorem WitnessGiven.segwit (h : WitnessGiven p ctx vm I m) (code : WitnessImage p I m)
    (spend : SpendGiven p ctx vm I m mark sc) (r : Runtime p lib H f) (user : Canonical p)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire) :
    SegwitGiven p lib H f.stack f.wire I ctx vm m where
  tools := {
    user := user
    texts := fun t mem => code.codes t (by simp [witnessCodes, mem])
    driver := fun t mem => code.codes t (by simp [witnessCodes, mem])
    tables := code.tables
    types := code.types
    makes := (r.signing I m).makes
    sha := sums
    wire := wires.runs }
  verifier t mem := code.codes t (by simp [witnessCodes, mem])
  lined := spend.lined
  amount := h.amount
  present := h.present
  hashes := h.hashes

end BtcLean.Impl.ISA.X86.Loop
