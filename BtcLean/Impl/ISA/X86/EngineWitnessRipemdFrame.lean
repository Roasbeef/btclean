import BtcLean.Impl.ISA.X86.EngineWitnessRipemdEntry

/-!
  # The x86-64 RIPEMD-160 method frames

  Checked claims:
  * Each method spills three arguments to its own caller-provided
    words and can change arbitrary private stack bytes below RSP.
  * The return uses the caller's link and restores the Go ABI state.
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

open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.Btcd.RiscV (storeLE)

variable {before heap scratch : Memory} {s : State} {sp off a b c : Word}

/-- Three argument words occupy the slot range starting at offset
8 for Write and 16 for Sum. Private stack bytes are arbitrary. -/
def methodHeap (scratch heap : Memory) (sp off a b c : Word) : Memory :=
  let first := storeLE 8 heap (sp + off) a
  let second := storeLE 8 first (sp + off + 8) b
  clobber (storeLE 8 second (sp + off + 16) c) scratch sp

private theorem threeWords (heap : Memory) (p a b c : Word) :
    SliceAt (storeLE 8 (storeLE 8 (storeLE 8 heap p a) (p + 8) b) (p + 16) c) p a b c := by
  simp (disch := decide) only [SliceAt, DisjointRead.read_field]
  rw [show p + (0 : Word) = p from BitVec.add_zero p]
  exact ⟨Scan.read_eight _ _ _, Scan.read_eight _ _ _, Scan.read_eight _ _ _⟩

private theorem protectedWords {addr : Word} (same : Framed before heap 0x7000
    (shaScratch methodBase)) (away : DisjointRead 0x7000 (shaScratch methodBase) addr 24)
    (data : SliceAt before addr a b c) : SliceAt heap addr a b c :=
  ⟨(same _ _ (away.field 0 8 (by decide))).trans data.1,
    (same _ _ (away.field 8 8 (by decide))).trans data.2.1,
    (same _ _ (away.field 16 8 (by decide))).trans data.2.2⟩

/-- The actual spills occupy the three caller slots, even if the
entire lower callee stack is overwritten. -/
theorem methodHeap_spills (scratch heap : Memory) (a b c : Word)
    (slot : off = 8 ∨ off = 16) :
    SliceAt (methodHeap scratch heap methodBase off a b c) (methodBase + off) a b c := by
  have away : DisjointRead 0x7000 (shaScratch methodBase) (methodBase + off) 24 := by
    rcases slot with rfl | rfl <;> exact separate (by decide) (by decide) (by decide)
  unfold methodHeap
  exact protectedWords (clobber_frame _ _ _) away (threeWords _ _ _ _ _)

/-- Neither the lower stack nor the three spills overwrite the
method's own return link. -/
theorem methodHeap_link (scratch heap : Memory) (a b c : Word)
    (slot : off = 8 ∨ off = 16) :
    readLE (methodHeap scratch heap methodBase off a b c) methodBase 8 =
      readLE heap methodBase 8 := by
  have lower : DisjointRead 0x7000 (shaScratch methodBase) methodBase 8 :=
    separate (by decide) (by decide) (by decide)
  rw [methodHeap, clobber_frame _ _ _ _ _ lower]
  have clear : DisjointRead (methodBase + off) 24 methodBase 8 := by
    rcases slot with rfl | rfl <;> exact separate (by decide) (by decide) (by decide)
  generalize methodBase = p at clear ⊢
  have left := clear.storeField 0 8 (by decide)
  rw [BitVec.add_zero] at left
  have x := clear.storeField 8 8 (by decide)
  have y := clear.storeField 16 8 (by decide)
  exact (y.read_store _ _).trans ((x.read_store _ _).trans (left.read_store _ _))

/-- Spills and private scratch change no byte above the argument
slots or below the guard. -/
theorem methodHeap_frame (scratch heap : Memory) (a b c : Word)
    (slot : off = 8 ∨ off = 16) :
    Framed heap (methodHeap scratch heap methodBase off a b c) 0x7000
      (shaScratch methodBase + 40) := by
  intro x n away
  have low : DisjointRead 0x7000 (shaScratch methodBase) x n :=
    fun j hj => (Nat.le_add_right _ 40).trans (away j hj)
  have args : DisjointRead (methodBase + off) 24 x n := by
    rcases slot with rfl | rfl
    · exact away.storeField (shaScratch methodBase + 8) 24 (by omega)
    exact away.storeField (shaScratch methodBase + 16) 24 (by omega)
  have left := args.storeField 0 8 (by decide)
  rw [BitVec.add_zero] at left
  rw [methodHeap, clobber_frame _ _ _ _ _ low]
  erw [(args.storeField 16 8 (by decide)).read_store, (args.storeField 8 8 (by decide)).read_store,
    left.read_store]

/-- Both methods return three words, pop the actual link and use
the standard synthetic return for all other registers. -/
def methodReturn (s : State) (heap : Memory) (x y z : Word) : State :=
  let back := resume s x heap
  { back with regs := put (put back.regs 3 y) 1 z }

/-- The restored thread, base pointer and zero vector do not depend on
any volatile register. Memory outside the stated effect is preserved. -/
theorem methodReturn_abi {n : Nat} (x y z : Word)
    (frame : Framed s.mem heap 0x7000 n) :
    Next.Resumes (fun addr => n ≤ (addr - 0x7000).toNat) s (methodReturn s heap x y z) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro addr held
  have away : DisjointRead 0x7000 n addr 1 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero]
    exact held
  simpa [word, methodReturn, resume] using frame.byte away (show 0 < 1 by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
