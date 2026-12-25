import BtcLean.Impl.ISA.X86.DoubleHashNeeds
import BtcLean.Impl.ISA.X86.LegacyHashes
import BtcLean.Impl.ISA.X86.WireClosure

/-!
  # The double hash of a signing copy on x86-64

  calcSignatureHash calls DoubleHashRaw with a closure. The closure writes the
  edited transaction and the hash type to a SHA-256 digest. This joins the
  proofs of the two routines and shows that they meet the interface that the
  signature hash relies on.

  Checked claims:
  * The machine code of DoubleHashRaw, of the closure and of the transaction
    serializer returns the double SHA-256 of the signing preimage. Only the
    runtime calls and the SHA-256 methods remain library calls.
-/

namespace BtcLean.Impl.ISA.X86.DoubleHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee : Nat} {I : Word → Prop}
  {start : Memory}

/-- What the double hash takes from the heap: the digest, the two sums and the
two buffers. -/
def cost (H : GoHeap) (fee : Nat) : Nat := H.charge 120 + fee + (H.charge 8 + H.charge 4) + fee

/-- DoubleHashRaw and the signing closure compute the hash that the signature
hash relies on. -/
theorem hashes_run (needs : Needs p lib H d fee I start) (deep : 688 + d ≤ depth) :
    Legacy.Hashes p lib H depth (cost H fee) I start := by
  intro mode work s enter cached source func object kind spans full short room
  have low := enter.frame.held.deep
  dsimp only at low
  let J : Word → Prop := fun x => I x ∨ Reads p H ⟨s.regs 4, depth, 48⟩ s.mem x
  have needs : Needs p lib H d fee J s.mem := needs.now enter.frame fun _ => .inl
  have own : GoFrame p H ⟨s.regs 4, depth, 48⟩ (s.regs 14) J s.mem s.mem :=
    enter.frame.rebase.protect (fun _ r => r.2.2) fun _ r => r.2.1
  have frame : GoFrame p H ⟨s.regs 4 - word 104, depth - 104, 152⟩ (s.regs 14) J s.mem s.mem :=
    own.callee (k := 104) (d := depth - 104) (top := 152) (by dsimp only; omega) le_rfl
      (by decide)
  have base : (s.regs 4 - word 104).toNat = (s.regs 4).toNat - 104 :=
    StackArea.below_nat (by omega)
  have up : s.regs 4 - word 104 + 104 = s.regs 4 := BitVec.sub_add_cancel _ _
  have record : Span (fun x => p.readable x ∧ J x) (s.regs 0) 20 :=
    source.reads.mono fun _ r => ⟨r.1, .inr r⟩
  have serial := Wire.closure_serializes (depth := 576 + d) (mode := mode) needs.lends needs.tags
    le_rfl ⟨spans.mono fun _ r => ⟨r.1, .inr r⟩, full, short⟩ record
    ⟨object, by rw [kind]; simp⟩
  have first : Span (fun x => p.readable x ∧ J x) (s.regs 0) 8 := by
    simpa using record.field 0 8 (by decide)
  have link : s.regs 4 - word 104 + word 104 = s.regs 4 := BitVec.sub_add_cancel _ _
  have size : (Codec.encode mode).length = 4 := rfl
  refine (HashDriver.run (fun t mem => needs.code t mem) needs.lends.user needs.data frame
    (by rw [up]; exact enter.run) (by rw [up, base]; omega) (by rw [link]; exact enter.canonical)
    cached needs.makes needs.lends.calls.toShaCalls (by omega) (by omega)
    ⟨first.mono fun _ h => h.1, first.mono fun _ h => h.2⟩ func (by decide) serial
    (by rw [List.length_append, size]; omega) room).mono fun u ⟨run, _, value, effect⟩ => ?_
  have slot : s.regs 4 - word 104 + 112 = s.regs 4 + 8 := by
    rw [show (112 : Word) = word 104 + 8 by decide, ← BitVec.add_assoc, link]
  rw [slot] at run value
  rw [link] at run
  refine ⟨run, value, own.lift (k := 104) (by dsimp only; omega) effect fun r mem => ?_⟩
  simp only [HashDriver.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  exact .inr ⟨_, .head _, by rw [slot]; exact .refl _⟩

end BtcLean.Impl.ISA.X86.DoubleHash
