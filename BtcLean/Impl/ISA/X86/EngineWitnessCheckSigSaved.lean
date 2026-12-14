import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigBoth

/-!
  # The x86-64 CHECKSIG input bytes after two calls

  Checked claims:
  * Both scriptSig slices remain intact, including their precise bounds.
  * The three spilled key words and original receiver survive both
    returns, and the main stack is empty.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The linked handler executed the two stack calls and their
returns in order, including both actual RET instructions. -/
theorem CheckTaken.trace (taken : CheckTaken sig signature key s t) :
    CheckedTrace permissions s t := by
  obtain ⟨_, _, ⟨_, start, _, _, _, _, _, keyPop⟩, next, _, _, _, _, _, sigPop⟩ := taken
  exact ((start.trans keyPop.trace).trans next).trans sigPop.trace

/-- During the two pops only the CHECKSIG frame and the stack
depth may change. This includes the observed argument spills. -/
theorem CheckTaken.keep {a : Word} {n : Nat}
    (taken : CheckTaken sig signature key s t)
    (frame : DisjointRead checkFrame 1400 a n) (depth : DisjointRead (window 0 + 296) 8 a n) :
    readLE t.mem a n = readLE s.mem a n := by
  obtain ⟨_, _, _, _, _, saved, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := taken
  erw [mem, saved, nippedWith, depth.read_store, (frame.storeField 280 8 (by decide)).read_store,
    beforeSignature_keep _ frame depth]

/-- The selected script slices still have their original backing
bytes. The original headers remain in memory. -/
theorem CheckTaken.items (taken : CheckTaken sig signature key s t)
    (call : CheckSigCall m sig h signature key z s)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    Core.Heap.Preserved live old 296 m t.mem ∧
    PushItem permissions t.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
    PushItem permissions t.mem (window 2) 0xc000 sig.length signature.byteSize
      sig.length 1 key := by
  obtain ⟨⟨_, _, _, _, _, _, c⟩, _, _, _, _, _, _, _, first, second⟩ := call
  have obj : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  have kept : Core.Heap.Preserved live old 296 m t.mem := fun a n held gap =>
    (taken.keep (outside (by decide) (by decide) held gap)
      ((obj.apart held).storeField 296 8 (by decide))).trans (c.kept a n held gap)
  have length : (word sig.length).toNat = sig.length := by
    have limit := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have stack : DisjointRead checkFrame 1400 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have depth : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have keep {pos j : Nat} {token : Script.Token} (small : j < 2)
      (item : PushItem permissions s.mem (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions t.mem (window 2) 0xc000 sig.length pos sig.length j token := by
    have copy := fun h => PushItem.keep (token := token) (pos := pos) (main := window 2)
      (d := j) h src c.kept kept
    rw [length] at copy
    exact copy item fun off k fits =>
      taken.keep (stack.field off k (by omega)) (depth.field off k (by omega))
  exact ⟨kept, keep (by decide) first, keep (by decide) second⟩

/-- The key is in the observed three spill words, and the selected
engine is still at the input argument slot. -/
theorem CheckTaken.saved (taken : CheckTaken sig signature key s t) :
    readLE t.mem (checkFrame + 712) 8 =
      sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    readLE t.mem (checkFrame + 656) 8 = word key.data.length ∧
    readLE t.mem (checkFrame + 688) 8 = sliceCapacity signature.byteSize sig.length key.opcode ∧
    readLE t.mem (checkFrame + 1392) 8 = window 0 ∧
    readLE t.mem (window 0 + 296) 8 = 0 := by
  obtain ⟨_, _, _, _, _, saved, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := taken
  rw [mem, saved]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [nippedWith, beforeSignature, savePublicKey, checkSaved, DisjointRead.read_store,
      readLE_store64, and_self, show word 0 = 0 from rfl]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
