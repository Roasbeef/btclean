import BtcLean.Impl.ISA.X86.EngineWitnessVerifyBit

/-!
  # Live fields at the x86-64 verification decision

  Checked claims:
  * The Boolean test leaves the first two items and protected
    data intact and the stack depth equal to two.
  * The original opcode, error code, saved frame pointers and
    both return links remain in the reached memory.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {bit : Bool} {u : State}

/-- The original frame pointers, linked addresses and opcode operands
are all read from this invocation of the wrapper and its helper. -/
def VerifySaved (heap : Memory) : Prop :=
  readLE heap (equalFrame + 400) 8 = equalFrame + 456 ∧
  readLE heap (equalFrame + 408) 8 = btcdAMD64OpcodeEqualVerifyBase + 62 ∧
  readLE heap (equalFrame + 416) 8 = record btcdAMD64OpcodesBase 136 ∧
  readLE heap (equalFrame + 432) 8 = 21 ∧
  readLE heap (equalFrame + 456) 8 = child old + 32 ∧
  readLE heap (equalFrame + 464) 8 = btcdAMD64DispatchOpcodeBase + 1541

/-- The checked pop preserves the real caller fields. -/
theorem CheckedBit.saved (run : CheckedBit bit v u) (links : VerifyLinks v.mem) :
    VerifySaved u.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := run
  obtain ⟨_, _, bp, ra⟩ := links
  rw [mem]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [VerifySaved, verifiedMemory, nippedAt, verifyNipMemory, verifyMemory, verifyStores,
      DisjointRead.read_store, readLE_store64, bp, ra, and_self]

/-- PopBool leaves a depth-two engine header and the actual
signature and key in the two remaining slots. -/
theorem CheckedBit.stack (run : CheckedBit bit v u)
    (stack : EqualStack m v.mem sig signature key bit)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    Core.Heap.Preserved live old 296 m u.mem ∧
    SliceAt u.mem (window 0 + 288) (window 2) 2 1003 ∧
    PushItem permissions u.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
    PushItem permissions u.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1
      key := by
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := run
  rw [mem]
  have kept : Core.Heap.Preserved live old 296 m (verifiedMemory v.mem) := by
    intro a n held gap
    have engine : Allocated permissions live old (window 0) 440 :=
      EngineWitness.allocate initial (by decide) (by decide)
    exact (verifiedMemory_read _ (outside (by decide) (by decide) held gap)
      ((engine.apart held).storeField 296 8 (by decide))).trans (stack.kept _ _ held gap)
  have raw : (word sig.length).toNat = sig.length := by
    have bound := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have preserve {j pos : Nat} {token : Script.Token} (bound : j < 2)
      (item : PushItem permissions v.mem (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions (verifiedMemory v.mem) (window 2) 0xc000 sig.length pos sig.length j
        token := by
    have depth : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have frame : DisjointRead equalFrame 512 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have extend := fun h => PushItem.keep (token := token) (pos := pos) (d := j) h src
      stack.kept kept (fun off n _ => verifiedMemory_read _ (frame.field off n (by omega))
        (depth.field off n (by omega)))
    rw [raw] at extend
    exact extend item
  refine ⟨kept, ⟨?_, ?_, ?_⟩, preserve (by decide) stack.first, preserve (by decide) stack.second⟩
  · exact (verifiedMemory_read _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans stack.main.1
  · exact readLE_store64 ..
  exact (verifiedMemory_read _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans stack.main.2.2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
