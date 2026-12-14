import BtcLean.Impl.ISA.X86.EngineWitnessEqualTrue

/-!
  # The common x86-64 equality push

  Checked claims:
  * Both encodings reload the engine from the original spill.
  * The linked capacity and write barrier checks take the direct
    path through all four stores to opcodeEqual +340.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (priorSpan)

variable {s t : State} {bit : Bool} {a : Word} {n : Nat}

/-- Both comparison branches retain all reads below window six
except for the optional allocator return link. -/
theorem Encoded.readAt (enc : Encoded bit s t) (low : a.toNat + n ≤ (window 6).toNat)
    (gap : DisjointRead (equalFrame + 288) 8 a n) :
    readLE t.mem a n = readLE s.mem a n := by
  rw [enc.mem, boolHeap_keep bit s.mem (priorSpan low) gap]

/-- The handler reloads the same engine pointer after the comparison
returns and after the optional allocator has returned. -/
theorem Encoded.engine (enc : Encoded bit s t) (run : Compared v s) :
    readLE t.mem (equalFrame + 448#64) 8 = window 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := run
  rw [enc.readAt (by decide) (separate (by decide) (by decide) (by decide)), mem]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [comparedMemory, nippedWith, beforeSecond, equalSpill, beforeFirst, equalSaved,
      DisjointRead.read_store]
  exact readLE_store64 ..

/-- The array retains two occupied slots and the same total capacity. -/
theorem Encoded.header (enc : Encoded bit s t)
    (head : SliceAt s.mem (window 0 + 288) (window 2) 2 1003) :
    SliceAt t.mem (window 0 + 288) (window 2) 2 1003 := by
  refine ⟨(enc.readAt (by decide) ?_).trans head.1,
    (enc.readAt (by decide) ?_).trans head.2.1, (enc.readAt (by decide) ?_).trans head.2.2⟩
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The four stores finish with the active frame still in place. -/
def PlacedEqual (bit : Bool) (t out : State) : Prop :=
  CheckedTrace permissions t out ∧ out.pc = btcdAMD64OpcodeEqualBase + 340 ∧
  out.regs 4 = equalFrame + 296 ∧ out.regs 5 = equalFrame + 400 ∧ out.regs 14 = 0x6000 ∧
  out.fsBase = t.fsBase ∧ out.regs 46 = 0 ∧ out.regs 47 = 0 ∧
  out.mem = StackPush.write t.mem (window 0) (window 2) 2 (boolPtr bit) (boolLen bit) (boolLen bit)

/-- The spare array slot and the disabled barrier select direct
publication for both the empty and one-byte slice. -/
theorem Encoded.place (enc : Encoded bit s t) (run : Compared v s)
    (head : SliceAt s.mem (window 0 + 288) (window 2) 2 1003)
    (env : Setup permissions live old t.mem) (code : EqualCode t.mem) :
    ∃ out, PlacedEqual bit t out := by
  have hot := code.equal
  have entry := equalRoom (r := t.regs) (f := t.flags) (fs := t.fsBase) (d := 2)
    (slots := 1003) hot.1 hot.2.1 (readable (by decide)) (readable (by decide))
    enc.stack.1 (enc.engine run) (enc.header head) (by decide) (by decide)
  rw [← enc.pc] at entry
  obtain ⟨_, u, path, pc, top, bp, th, tls, l, h, vm, main, depth, len, ptr, mem⟩ := entry
  have engine : Allocated permissions live old (window 0) 440 :=
    allocate initial (by decide) (by decide)
  have array : Allocated permissions live old (window 2) 72 :=
    allocate (fun _ h => lt_of_lt_of_le h.1 (by decide)) (by decide) (by decide)
  have write : UserSpan permissions.writable (StackPush.slot (window 2) 2) 24 :=
    array.2.1.field 48 24 (by decide)
  have store := equalStore (m := u.mem) (r := u.regs) (f := u.flags) (fs := u.fsBase) (d := 2)
    (by rw [mem]; exact hot.1) hot.2.1 (missesText engine.2.1 hot.2.1)
    (missesText write hot.2.1) engine.2.1 write
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
    env.flag (by rw [mem]; exact env.disabled) vm main depth (ptr.trans enc.data.2)
  rw [← pc] at store
  obtain ⟨_, post, fill, dest, rsp, base, g, seg, lo, hi, done⟩ := store
  refine ⟨post, path.trans fill, dest, rsp.trans (top.trans enc.stack.1),
    base.trans (bp.trans enc.stack.2), g.trans (th.trans enc.thread.1), seg.trans tls,
    lo.trans (l.trans enc.zero.1), hi.trans (h.trans enc.zero.2), ?_⟩
  rw [done, mem, len, enc.data.1]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
