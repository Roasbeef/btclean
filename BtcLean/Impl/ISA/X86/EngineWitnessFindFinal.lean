import BtcLean.Impl.ISA.X86.EngineWitnessFindScan
import BtcLean.Impl.ISA.X86.ExecuteRemovalReturn

/-!
  # The last x86-64 script suffix and three saved result words

  Checked claims:
  * The terminal stores and call fit below the saved BP.
  * At the end of the script, the final move receives the computed
    one-past destination, original script start and count zero.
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

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The stores at the terminal hit and their link cannot overwrite the
BP saved at +120 or any words above it. -/
theorem findFinal_frame :
    Framed m (findFinal m findSP deletedPtr n) (findSP - 8) 128 := by
  unfold findFinal
  rw [show findSP + 112 = findSP - 8 + 120 by decide,
    show findSP + 96 = findSP - 8 + 104 by decide,
    show findSP + 88 = findSP - 8 + 96 by decide]
  intro a k gap
  have lo : DisjointRead findSP 8 a k := gap.storeField 8 8 (by decide)
  rw [lo.read_store]
  erw [(gap.storeField 96 8 (by decide)).read_store,
    (gap.storeField 104 8 (by decide)).read_store, (gap.storeField 120 8 (by decide)).read_store]

/-- All three words saved for the hit epilogue survive the move. -/
theorem findFinal_read (frame : Framed (findFinal m findSP deletedPtr n) heap deletedPtr 25) :
    readLE heap (findSP + 112) 8 = deletedPtr ∧
    readLE heap (findSP + 88) 8 = word n ∧ readLE heap (findSP + 96) 8 = 25 := by
  unfold Framed at frame
  unfold findFinal at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [frame, DisjointRead.read_store, readLE_store64, and_true]

/-- The checked suffix test and final stores supply the original
source, first free byte and zero count to the linked mover. -/
theorem FindLast.tail (state : FindLast h bytes output true s)
    (path : CheckedTrace permissions s t) (pc : t.pc = btcdAMD64FindAndDeleteBase + 552)
    (same : t.mem = s.mem)
    (caller : t.regs 4 = findSP + 8 ∧ t.regs 5 = findSP + 120 ∧ t.regs 14 = 0x6000 ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0) :
    ∃ u, CheckedTrace permissions s u ∧ u.pc = btcdAMD64MemmoveBase ∧
      u.regs 4 = findSP ∧ u.regs 5 = findSP + 120 ∧ u.regs 14 = 0x6000 ∧
      u.regs 46 = 0 ∧ u.regs 47 = 0 ∧
      u.regs 0 = deletedPtr + word output.length ∧ u.regs 3 = 0x9000 ∧ u.regs 1 = 0 ∧
      u.mem = findFinal s.mem findSP deletedPtr output.length := by
  obtain ⟨_, length, cap, pos, count, addr⟩ := state.saved
  obtain ⟨_, _, _, _, script, size, capacity, _⟩ := state.view.slots
  have code := state.view.code.code 3 rfl
  rw [← same] at length cap pos count addr script size capacity code
  obtain ⟨_, v, step, next, mem, top, bp, go, lo, hi, _, base, limit, endAt,
    total, zero, src⟩ := findTail (fs := t.fsBase) (f := t.flags) code.1 code.2.1
      (readable (by decide)) caller.1 pos size length state.room count capacity script cap addr
  rw [← pc] at step
  obtain ⟨_, u, call, site, saved, stack, rp, thread, low, high, _, dest, source, n⟩ :=
    findPublish (m := v.mem) (fs := v.fsBase) (f := v.flags) (by rw [mem]; exact code.1) code.2.1
      (writable (by decide) (by decide)) top limit base endAt total
  rw [← next] at call
  refine ⟨u, path.trans (step.trans call), site, stack, rp.trans (bp.trans caller.2.1),
    thread.trans (go.trans caller.2.2.1), low.trans (lo.trans caller.2.2.2.1),
    high.trans (hi.trans caller.2.2.2.2), dest, source.trans src, n.trans zero, ?_⟩
  rw [saved, mem, same]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
