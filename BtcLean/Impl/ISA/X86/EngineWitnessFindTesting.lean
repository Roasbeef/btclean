import BtcLean.Impl.ISA.X86.EngineWitnessFindHeader

/-!
  # One checked x86-64 deletion test

  Checked claims:
  * A miss retains the cursor. A hit consumes the entire
    twenty-byte push and starts a new comparison at 23.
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

/-- All prefix comparisons start with the retained output saved
and the actual input cursor in DI. -/
structure FindTesting (h bytes : List UInt8) (idx : Nat) (output : List UInt8)
    (changed : Bool) (s : State) : Prop where
  /-- The original arguments and code are still available. -/
  view : FindView h bytes s.mem
  /-- The next three stores save this cursor and change flag. -/
  pc : s.pc = btcdAMD64FindAndDeleteBase + 356
  /-- The same caller frame is active. -/
  caller : s.regs 4 = findSP + 8 ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The actual widths, cursor and flag are in registers. -/
  args : s.regs 2 = word (Script.pushEncoding bytes).length ∧ s.regs 6 = 25 ∧
    s.regs 7 = word idx ∧ s.regs 8 = (if changed then 1 else 0)
  /-- The output header is saved across comparison. -/
  saved : FindHeader output.length s.mem
  /-- The cursor denotes a real opcode boundary. -/
  cursor : idx ∈ [0, 1, 2, 23, 24, 25]
  /-- The output fits within the consumed prefix. -/
  room : output.length ≤ idx
  /-- The emitted bytes remain at the output pointer. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletedPtr + word i) = output[i].toBitVec

/-- The two bounds checks, comparison and branch return to the caller
with a miss or the precise twenty-byte push removed at offset two. -/
theorem FindTesting.once (test : FindTesting h bytes idx output changed s) :
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      ((¬(idx = 2 ∧ bytes = h) ∧ FindMarked h bytes idx output changed t) ∨
       ((idx = 2 ∧ bytes = h) ∧ FindTesting h bytes 23 output true t)) := by
  have code := test.view.code.code 3 rfl
  have bound : idx ≤ 25 := by have := test.cursor; simp at this; omega
  obtain ⟨width, len, pos, bit⟩ := test.args
  obtain ⟨_, u, path, site, writes, top, bp, g, lo, hi, _, count, total, cursor, skip⟩ :=
    findTest (fs := s.fsBase) (f := s.flags) code.1 code.2.1
      (writable (by decide) (by decide)) test.caller.1 width len pos bit
      bound (signatureTotal test.view.limit)
  rw [← test.pc] at path
  have first : Framed s.mem u.mem (findSP - 8) 128 := by rw [writes]; exact findTestFrame
  have view := test.view.after (.locals first)
  have saved : FindLocals idx output.length changed u.mem := by rw [writes]; exact test.saved.test
  obtain ⟨v, next, branch, stack, base, go, low, high, frame, n, cap, atIdx, flag, eq⟩ :=
    view.resultAt saved site ⟨top, bp.trans test.caller.2.1, g.trans test.caller.2.2.1,
      lo.trans test.caller.2.2.2.1, hi.trans test.caller.2.2.2.2⟩ count total cursor
      test.cursor skip
  have image := (view.after (FindFrame.locals (heap := v.mem) fun _ _ gap =>
    frame _ _ (by simpa using gap.storeField 0 24 (by decide)))).code.code 3 rfl
  obtain ⟨_, t, more, mem, sp, rp, thread, bot, up, _, result⟩ :=
    findCompared (fs := v.fsBase) (f := v.flags) image.1 image.2.1 stack n cap atIdx flag
  rw [← branch] at more
  have keep : Framed s.mem t.mem (findSP - 8) 128 := by
    rw [mem]
    exact fun _ _ gap => (frame _ _ (by simpa using gap.storeField 0 24 (by decide))).trans
      (first _ _ gap)
  have kept := test.view.after (.locals keep)
  have restore : FindLocals idx output.length changed t.mem := by rw [mem]; exact saved.keep frame
  have stored : ∀ i (hi : i < output.length),
      t.mem (deletedPtr + word i) = output[i].toBitVec := fun i hi =>
    (keep.byte (separate (by decide) (by decide) (by decide))
      (hi.trans_le (test.room.trans bound))).trans (test.stored i hi)
  refine ⟨t, (path.trans next).trans more, .locals keep, ?_⟩
  rcases result with ⟨no, pc, size, same⟩ | ⟨yes, pc, size, full, advance, set⟩
  · exact .inl ⟨fun hit => (by decide : (0 : BitVec 8) ≠ 1) (no.symm.trans (eq.mpr hit)),
      kept, pc, ⟨sp, rp.trans base, thread.trans go, bot.trans low, up.trans high⟩,
      ⟨size, same⟩, restore, test.cursor, test.room, stored⟩
  have hit := eq.mp yes
  have length : (Script.pushEncoding bytes).length = 21 := by
    rw [signaturePush_length test.view.limit, hit.2, test.view.size]
    decide
  rw [hit.1, length] at advance
  exact .inr ⟨hit, kept, pc,
    ⟨sp, rp.trans base, thread.trans go, bot.trans low, up.trans high⟩,
    ⟨size, full, advance, set⟩, restore.header, by simp,
    test.room.trans (by rw [hit.1]; decide), stored⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
