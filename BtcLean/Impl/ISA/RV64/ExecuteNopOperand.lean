import BtcLean.Impl.ISA.RV64.ExecuteNopAdvance

/-!
  # Singleton operands across the RV64 NOP memory updates

  Each existing NOP postcondition records the heap before the index
  write. The same write advances the index on a continuation or just
  before the final DropN call. These are statements about the memory
  expressions alone and make no claim that a given path runs.

  Checked claims:
  * The singleton slice, saved callers, plain engine state and other
    protected reads survive any number of these updates.
  * Each disjoint payload read is preserved even if the payload was
    allocated after the original live set was chosen.
  * The original nil operand is the zero-length specialization.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory}
  {old vm main ra buf len capacity a : Word} {size : Nat}

/-- The memory updates for a NOP at position k + 1 leave every
read outside the engine and suspended frames unchanged. -/
theorem afterNopAt_payload (k : Nat) (heap : Memory)
    (stack : DisjointRead (dispatchBase old) 472 a size)
    (object : DisjointRead vm 440 a size) :
    readLE (afterNopAt k heap old vm) a size = readLE heap a size := by
  have step : dispatchBase old + 176 = base old := by
    unfold dispatchBase base
    rw [BitVec.add_assoc]
    rfl
  have slot : dispatchBase old + 72 = Next.frame (base old) := by
    rw [Next.frame, ← step, BitVec.add_assoc]
    rfl
  have front : DisjointRead (dispatchBase old) 136 a size :=
    fun i hi => Nat.le_trans (by decide : 136 ≤ 472) (stack i hi)
  have opcode : DisjointRead (opcodeBase old) 104 a size := by
    rw [← dispatch_top]
    exact stack.storeField 104 104 (by decide)
  have link : Apart (Next.frame (base old)) a size := by
    rw [← slot]
    exact stack.storeField 72 8 (by decide)
  have caller : DisjointRead (base old) 296 a size := by
    rw [← step]
    exact stack.storeField 176 296 (by decide)
  exact (dispatchStores_framed _ _ _ _ _ _ front).trans
    (((object.storeField 376 8 (by decide)).read_store _ _).trans
      ((opcodeStores_framed _ _ _ _ _ _ opcode).trans
        ((tokenStores_read link (object.storeField 176 88 (by decide)) _ _ _ _).trans
          (stepStores_framed _ _ _ _ _ caller))))

/-- Starting after k NOPs, compose the next count NOP memory
updates, including the opcode index write after each one. -/
def nopUpdates (old vm : Word) : Nat → Nat → Memory → Memory
  | _, 0, heap => heap
  | k, count + 1, heap =>
    nopUpdates old vm (k + 1) count
      (storeLE 8 (afterNopAt k heap old vm) (vm + 160) (word (k + 2)))

/-- The complete singleton header, callers, plain engine state and
protected reads survive every finite composition of NOP updates. -/
theorem SingletonData.throughNops (k count : Nat)
    (data : SingletonData live m old vm main ra buf len capacity heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (item : Clear old main 24) (apart : DisjointRead main 24 vm 440)
    (frame : DispatchStack p live old vm main) (free : StackClear live old) :
    SingletonData live m old vm main ra buf len capacity (nopUpdates old vm k count heap) := by
  induction count generalizing k heap with
  | zero => exact data
  | succ count ih =>
    have current := data.throughNopAt k engine clear item apart frame free
    exact ih (k + 1) (current.index engine clear apart (word (k + 2)))

/-- A payload outside the engine and suspended frames keeps the same
bytes across the NOP updates, regardless of the slice header values. -/
theorem nopUpdates_read (k count : Nat) (heap : Memory)
    (stack : DisjointRead (dispatchBase old) 472 a size)
    (object : DisjointRead vm 440 a size) :
    readLE (nopUpdates old vm k count heap) a size = readLE heap a size := by
  induction count generalizing k heap with
  | zero => rfl
  | succ count ih =>
    have sep : DisjointRead (vm + 160) 8 a size := object.storeField 160 8 (by decide)
    rw [nopUpdates, ih, sep.read_store, afterNopAt_payload k heap stack object]

/-- When its payload misses the update regions, the sole item keeps
its original slice header and each byte of its contents. -/
theorem SingletonData.operand (k count : Nat)
    (data : SingletonData live m old vm main ra buf len capacity heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (item : Clear old main 24) (apart : DisjointRead main 24 vm 440)
    (frame : DispatchStack p live old vm main) (free : StackClear live old)
    (stack : DisjointRead (dispatchBase old) 472 buf len.toNat)
    (object : DisjointRead vm 440 buf len.toNat) :
    let out := nopUpdates old vm k count heap
    SingletonData live m old vm main ra buf len capacity out ∧
      ∀ i, i < len.toNat → readLE out (buf + word i) 1 = readLE heap (buf + word i) 1 := by
  refine ⟨data.throughNops k count engine clear item apart frame free, ?_⟩
  intro i hi
  exact nopUpdates_read k count heap (stack.field i 1 hi) (object.field i 1 hi)

/-- For the original OP_0 case the first item remains the nil slice
through any number of NOP memory updates. -/
theorem StepData.throughNops (k count : Nat)
    (data : StepData live m old vm main ra heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (item : Clear old main 24) (apart : DisjointRead main 24 vm 440)
    (frame : DispatchStack p live old vm main) (free : StackClear live old) :
    StepData live m old vm main ra (nopUpdates old vm k count heap) :=
  SingletonData.throughNops k count data engine clear item apart frame free

end BtcLean.Impl.ISA.RV64.Execute
