import BtcLean.Impl.ISA.X86.EngineWitnessFindWrites

/-!
  # Preparing the actual x86-64 retained-interval copy

  Checked claims:
  * Each loop entry reaches a single runtime call with both
    measured slices, the cursor distance and its own link.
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

/-- The linked bounds checks and three output saves preserve the
source interval, pass its actual length and select the next free
byte in the result. -/
theorem FindAt.prepare (state : FindAt h bytes idx cut output changed s) :
    ∃ u, CheckedTrace permissions s u ∧ u.pc = btcdAMD64MemmoveBase ∧
      u.regs 4 = findSP ∧ u.regs 5 = findSP + 120 ∧ u.regs 14 = 0x6000 ∧
      u.regs 46 = 0 ∧ u.regs 47 = 0 ∧
      u.regs 0 = deletedPtr + word output.length ∧
      u.regs 3 = 0x9000 + word (if cut < 25 then cut else 0) ∧
      u.regs 1 = word (idx - cut) ∧
      u.mem = findLocalsSaved s.mem idx (output ++ findChunk h cut idx).length changed := by
  have bound : idx ≤ 25 := by have := state.cursor; simp at this; omega
  obtain ⟨cursor, prev, size, length, bit, base⟩ := state.args
  have image := state.view.code.code 3 rfl
  obtain ⟨_, t, path, pc, stores, top, bp, go, lo, hi, _, ptr, src, cap, lenAt,
    count, total⟩ :=
    findRoom (fs := s.fsBase) (f := s.flags) image.1 image.2.1 (readable (by decide))
      (writable (by decide) (by decide)) state.caller.1 cursor prev size length bit
      state.view.slots.2.2.2.2.2.2.1 state.view.before state.room.1 state.room.2 bound
  rw [← state.pc] at path
  have code := Eval.preserve path image.1 image.2.1
  obtain ⟨_, u, step, call, mem, frame, rp, thread, low, high, _, dest, source, n⟩ :=
    findEmit (fs := t.fsBase) (f := t.flags) code image.2.1 (writable (by decide) (by decide))
      top cap (ptr.trans base) lenAt total
  rw [← pc] at step
  refine ⟨u, path.trans step, call, frame, rp.trans (bp.trans state.caller.2.1),
    thread.trans (go.trans state.caller.2.2.1),
    low.trans (lo.trans state.caller.2.2.2.1), high.trans (hi.trans state.caller.2.2.2.2),
    dest, source.trans src, n.trans count, ?_⟩
  rw [mem, stores, List.length_append, findChunk_length state.view.size bound]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
