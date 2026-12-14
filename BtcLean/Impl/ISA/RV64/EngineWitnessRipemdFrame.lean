import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdEntry

/-!
  # Caller-visible stack effects for RV64 RIPEMD-160 methods

  Both method contracts allow arbitrary changes from the stack
  guard to the caller's stack pointer, plus three argument spills.
  Write spills at +8, +16 and +24. Sum uses +16, +24 and +32.
  The saved link at +0 belongs to neither range.

  Checked claims:
  * The three slots retain the actual incoming words.
  * Outside the private stack and these slots the memory is unchanged.
  * A synthetic return preserves SP and the goroutine pointer and
    poisons volatile registers other than the three result registers.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

variable {heap next : Memory} {addr a b c : Word} {n : Nat}

/-- Private stack bytes extend from the guard up to the caller's SP. -/
def methodScratch : Nat := methodBase.toNat - 0x7000

/-- Three actual incoming arguments spill into the caller's frame.
All lower stack bytes may change independently. -/
def methodHeap (scratch heap : Memory) (addr a b c : Word) : Memory :=
  let args := storeLE 8 (storeLE 8 (storeLE 8 heap (addr + 0) a) (addr + 8) b) (addr + 16) c
  fun x => if (x - 0x7000).toNat < methodScratch then scratch x else args x

private theorem methodLower (scratch heap : Memory) (addr a b c : Word) :
    Framed (storeLE 8 (storeLE 8 (storeLE 8 heap (addr + 0) a) (addr + 8) b) (addr + 16) c)
      (methodHeap scratch heap addr a b c) 0x7000 methodScratch := by
  intro x n away
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => away j (by omega))]
    simp only [methodHeap, ite_eq_right (Nat.not_lt.mpr (away n (by omega)))]

/-- The reached call leaves its three incoming words in the caller's slots. -/
theorem methodHeap_spills (scratch heap : Memory) (a b c : Word)
    (apart : DisjointRead 0x7000 methodScratch addr 24) :
    SliceAt (methodHeap scratch heap addr a b c) addr a b c := by
  have same := methodLower scratch heap addr a b c
  have args : SliceAt (storeLE 8 (storeLE 8 (storeLE 8 heap (addr + 0) a)
      (addr + 8) b) (addr + 16) c) addr a b c := by
    simp (disch := decide) only [SliceAt, DisjointRead.read_field, Scan.read_eight, and_self]
  exact ⟨(same _ _ (apart.field 0 8 (by decide))).trans args.1,
    (same _ _ (apart.field 8 8 (by decide))).trans args.2.1,
    (same _ _ (apart.field 16 8 (by decide))).trans args.2.2⟩

/-- Every read outside the scratch and three argument slots is unchanged. -/
theorem methodHeap_keep (scratch heap : Memory) (a b c : Word) {x : Word}
    (low : DisjointRead 0x7000 methodScratch x n) (high : DisjointRead addr 24 x n) :
    readLE (methodHeap scratch heap addr a b c) x n = readLE heap x n := by
  rw [methodLower scratch heap addr a b c x n low]
  exact ((high.storeField 16 8 (by decide)).read_store _ _).trans
    (((high.storeField 8 8 (by decide)).read_store _ _).trans
      ((high.storeField 0 8 (by decide)).read_store _ _))

/-- For either method, the lower scratch and three spills end at or before SP +40. -/
theorem methodHeap_frame (scratch heap : Memory) (a b c : Word)
    (slot : addr = methodBase + 8 ∨ addr = methodBase + 16) :
    Framed heap (methodHeap scratch heap addr a b c) 0x7000 (methodScratch + 40) := by
  intro x n away
  apply methodHeap_keep _ _ _ _ _ (fun j hj => (Nat.le_add_right _ 40).trans (away j hj))
  rcases slot with rfl | rfl
  · exact away.storeField (methodScratch + 8) 24 (by omega)
  exact away.storeField (methodScratch + 16) 24 (by omega)

/-- The synthetic response uses the received link and returns three words. -/
def methodReturn (s : State) (heap : Memory) (x y z : Word) : State :=
  let r := resume s x heap
  { r with regs := put (put r.regs 11 y) 12 z }

/-- The method caller observes the actual link, stack and goroutine
and all protected reads outside the given stack frame. -/
theorem methodReturn_abi (x y z : Word) (frame : Framed w.mem heap 0x7000 n) :
    Next.Resumes (fun addr => n ≤ (addr - 0x7000).toNat) w (methodReturn w heap x y z) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro addr held
  have away : DisjointRead 0x7000 n addr 1 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero]
    exact held
  simpa [word, methodReturn, resume] using frame.byte away (show 0 < 1 by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
