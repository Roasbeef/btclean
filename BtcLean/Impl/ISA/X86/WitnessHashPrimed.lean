import BtcLean.Impl.ISA.X86.WitnessHashSlots

/-!
  # The three BIP143 hashes in place

  All paths through the selection meet in front of the main hash
  context. By then each slot holds the hash for the caller's hash type.

  Checked claims:
  * A bound on changed ranges carries over to enclosing ranges.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m heap : Memory}

/-- A bound on the changed ranges carries over to ranges that enclose them. -/
theorem spots_cover {os qs : List (Word × Nat)} (h : Changes (spots sp os) m heap)
    (inside : ∀ q ∈ os, ∃ r ∈ qs, (q.1 - r.1).toNat + q.2 ≤ r.2) :
    Changes (spots sp qs) m heap := by
  intro y gap
  refine h y fun q mem => ?_
  obtain ⟨o, listed, rfl⟩ := List.mem_map.mp mem
  obtain ⟨r, own, fits⟩ := inside o listed
  have outside := gap (sp + r.1, r.2) (List.mem_map.mpr ⟨r, own, rfl⟩)
  have apart : DisjointRead (sp + r.1) r.2 y 1 := by
    intro j lt
    obtain rfl : j = 0 := by omega
    simpa using outside
  have := apart.storeField (o.1 - r.1).toNat o.2 fits 0 (by decide)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm r.1,
    BitVec.sub_add_cancel] at this
  simpa using this

/-- The ranges changed on the way to the main constructor. -/
def selecting : List (Word × Nat) := [below, hashes, (368#64, 32), (400#64, 104)]

/-- The state in front of the main constructor with all three hashes. -/
structure Primed (sp fs : Word) (m : Memory) (G : Nat → Word) (body : TxBody) (i : Nat)
    (x : UInt32) (t : State) : Prop where
  /-- The program counter in SignatureHash. -/
  pc : t.pc = here + 1493#64
  /-- The stack pointer is at the bottom of the frame. -/
  top : t.regs 4 = sp
  /-- The script, amount, index and transaction are still in place. -/
  live : ∀ j ∈ [3, 13, 14, 15], t.regs j = G j
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- Only listed ranges have changed. -/
  mem : Changes (spots sp selecting) m t.mem
  /-- The slots hold the three BIP143 hashes. -/
  slots : Slots t.mem sp (hashPrevouts (inputCommitments body) x)
    (hashSequence (inputCommitments body) x) (hashOutputs body.outputs.val i x)

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
