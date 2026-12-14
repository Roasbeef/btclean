import BtcLean.Impl.ISA.X86.EngineWitnessEqualReturn

/-!
  # Reading back the two x86-64 comparison buffers

  Checked claims:
  * The comparison preserves the actual buffers and the two
    original stack entries even as it reduces the depth to two.
  * The low result byte is one exactly for a matching commitment.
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


variable {s t : State}

/-- All three nested returns give one checked trace. -/
theorem Compared.trace (run : Compared s t) : CheckedTrace permissions s t := by
  obtain ⟨⟨_, _, _, ⟨_, _, ⟨_, _, a, _, b, _, _, _, _, _, left⟩, c, _, _, _, _, _, right⟩,
    d, _, _, _, _, _, body, _, step⟩, _⟩ := run
  exact (a.trans (b.trans left.trace)).trans
    ((c.trans right.trace).trans (d.trans (body.tail step)))

/-- After both removals the updates are confined to the active
comparison frames and the main depth word. -/
theorem Compared.keep {a : Word} {n : Nat} (run : Compared s t)
    (frame : DisjointRead equalFrame 512 a n) (depth : DisjointRead (window 0 + 296) 8 a n) :
    readLE t.mem a n = readLE s.mem a n := by
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := run
  erw [mem, comparedMemory, (frame.storeField 288 8 (by decide)).read_store, nippedWith,
    depth.read_store, (frame.storeField 280 8 (by decide)).read_store,
    beforeSecond_keep s frame depth]

/-- The call preserves protected code, scripts and thread storage. -/
theorem Compared.kept (run : Compared s t) (prior : Core.Heap.Preserved live old 296 m s.mem) :
    Core.Heap.Preserved live old 296 m t.mem := by
  have engine : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  intro a n held gap
  exact (run.keep (outside (by decide) (by decide) held gap)
    ((engine.apart held).storeField 296 8 (by decide))).trans (prior a n held gap)

/-- The active stack uses its original array and capacity, and
only the signature and key are still occupied. -/
theorem Compared.main (run : Compared s t)
    (head : SliceAt s.mem (window 0 + 288) (window 2) 4 1003) :
    SliceAt t.mem (window 0 + 288) (window 2) 2 1003 := by
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := id run
  have depth : readLE t.mem (window 0 + 296) 8 = 2 := by
    rw [mem]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [comparedMemory, nippedWith, DisjointRead.read_store, readLE_store64]
    rfl
  refine ⟨(run.keep ?_ ?_).trans head.1, depth, (run.keep ?_ ?_).trans head.2.2⟩
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The surviving array, key and script retain all four headers
and payloads. The boolean in AL tests these same bytes. -/
theorem Compared.readback (run : Compared s t)
    (call : EqualCall m sig h signature key v s)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (size : h.length = 20) :
    HashOperands t.mem sig h signature key ∧
      ((t.regs 0).truncate 8 = 1 ↔ Hash160.hash160 key.data = h) := by
  obtain ⟨⟨_, _, _, _, _, _, c⟩, _, _, _, _, _, items, _⟩ := call
  have after : HashOperands t.mem sig h signature key := by
    apply items.transfer src ctx c.kept (run.kept c.kept) _ _ size
    · intro off n fit
      have saved : DisjointRead equalFrame 512 (window 2) 96 :=
        separate (by decide) (by decide) (by decide)
      have depth : DisjointRead (window 0 + 296) 8 (window 2) 96 :=
        separate (by decide) (by decide) (by decide)
      exact run.keep (saved.field off n fit) (depth.field off n fit)
    intro j hj
    have saved : DisjointRead equalFrame 512 (window 4) 20 :=
      separate (by decide) (by decide) (by decide)
    have depth : DisjointRead (window 0 + 296) 8 (window 4) 20 :=
      separate (by decide) (by decide) (by decide)
    have same := run.keep (saved.field j 1 hj) (depth.field j 1 hj)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  obtain ⟨_, _, _, _, _, _, _, _, _, result, _⟩ := run
  refine ⟨after, result.trans (Iff.trans ?_ after.2.2.2)⟩
  exact ⟨fun eq j hj => (eq j hj).symm, fun eq j hj => (eq j hj).symm⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
