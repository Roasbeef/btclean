import BtcLean.Impl.ISA.RV64.EvalReader
import BtcLean.Impl.ISA.RV64.EvalSuccess

/-!
  # First iteration on a nonempty base-version RV64 program

  The version check, cursor setup and raw size check also handle
  empty programs. Here the first byte precedes the end, so both
  choices of status pointer enter the reader loop.

  Checked claims:
  * The first iteration retains the base version and four signature arguments.
  * For either representation of a nonempty script of at most 10,000
    bytes, the loop starts with the original data pointer and end.
  * Both work vectors are empty. The conditional depth and opcode
    position are zero and the minimal-push bit comes from the caller.
  * The loop prelude writes the disabled-opcode mask at SP + 64.
  * The saved registers and stack guard remain available for return.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary guard : Word} {r regs : Nat → Word}
  {m heap : Memory} {p : Permissions} {n : Nat} {op : UInt8} {tail : List UInt8}

/-- A base-version loop entry with a live cursor, balanced conditionals
and independent opcode position and operation count. -/
def Waiting (base sp data stop : Word) (pos count : Nat) (r : Nat → Word) (t : State) : Prop :=
  t.pc = base + 372 ∧ Live r sp t.regs ∧ t.regs 22 = 0 ∧ t.regs 23 = word pos ∧
  t.regs 24 = -1 ∧ t.regs 27 = stop ∧ References t.mem sp ∧
  readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = word count ∧
  readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧ readLE t.mem (sp + 208) 8 = data ∧
  Core.Output.Header t.mem (sp + 312) 0 0 0 ∧
  readLE t.mem (sp + 336) 8 = 0 ∧ readLE t.mem (sp + 344) 8 = 0

/-- The live arguments and initialized interpreter fields before the
first reader call, including the disabled-opcode mask. -/
def First (base sp data stop : Word) (r : Nat → Word) (t : State) : Prop :=
  Waiting base sp data stop 0 0 r t ∧ readLE t.mem (sp + 64) 8 = enabledMask

private theorem rawBound {size : Word} (small : n ≤ 10000)
    (len : size = word n ∨ size = word (n + 29)) : size.toNat ≤ 10029 := by
  rcases len with rfl | rfl <;> rw [word, BitVec.toNat_ofNat] <;> omega

/-- A nonempty base script within the size limit starts its first
iteration with empty work vectors. Writes within the frame stay
below the saved canary and registers. The four signature arguments
and base version remain available. -/
theorem startLoop (mapped : Text.Mapped base body m)
    (safe : DisjointRead sp 1744 base body.size)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (version : (r 14).truncate 32 = 0) (saved : Saved m sp canary r)
    (size : DataAccess p.readable (r 11 + 28) 4) (ptr : DataAccess p.readable (r 11) 8)
    (storage : Storage m (r 11) data n) (small : n ≤ 10000)
    (endAt : data + word n = stop) (more : data.toNat < stop.toNat)
    (out : Outputs p sp r) (ex : TextAccess p base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 236, regs, m⟩ (fun t =>
      WithInputs carry (First base sp data stop r t) (SigInputs r sp data t) ∧
      Framed (pending r m) t.mem sp 1624) := by
  obtain ⟨⟨pc, rs, mem⟩, path, ⟨dest, baseVer⟩, kept, ver, len, last, put⟩ :=
    bounds (data := data) mapped safe access write aligned live version saved size small
      (storage.imp_right (fun h => ⟨h.1, h.2, ptr⟩)) ex true
  dsimp only at dest baseVer kept ver len last put
  subst pc mem
  apply afterTrace path
  obtain ⟨⟨pc, prep, mid⟩, setup, ⟨atTest, verKept, checker⟩, current, same,
      one, raw, stopReg, frame, ready, cursor, finish, limit⟩ :=
    vectors (data := data) mapped safe access write aligned kept saved ex true
  dsimp only at atTest verKept checker current same one raw stopReg frame ready
  dsimp only at cursor finish limit
  subst pc
  apply afterTrace setup
  have here := setup.mapped (path.mapped mapped ex.2) ex.2
  have endPtr := stopReg.trans (last.trans endAt)
  have bound := rawBound small len
  rw [← raw] at bound
  obtain ⟨⟨pc, loop, state⟩, tested, ⟨whereTo, readyRegs, v, endReg, minimal, spills⟩,
      testVer, testKeep⟩ :=
    testCursor here access write aligned current (same.trans ver) one bound ready out ex true
  dsimp only at whereTo readyRegs v endReg minimal spills testVer testKeep
  rw [endPtr, ite_eq_left more] at whereTo
  subst pc
  apply afterTrace tested
  obtain ⟨t, begin, addr, position, active, held, refs, depth, count, mask, writes, begun⟩ :=
    beginLoop (tested.mapped here ex.2) safe write aligned readyRegs.1 ex true
  have keep := pending_slot out spills
  have low := abovePrefix writes
  obtain ⟨dataAt, flags, exec, start, alt, top⟩ := ready
  have slots : SigSlots r sp data mid := ⟨dataAt, flags, exec, checker⟩
  have sig : SigInputs r sp data t :=
    ⟨(held 21 (by decide) (by decide) (by decide)).trans
      (testVer.trans (verKept.trans baseVer)), (slots.after testKeep).after begun⟩
  refine ⟨t, begin, WithInputs.intro ⟨⟨addr, ?_,
    (held 22 (by decide) (by decide) (by decide)).trans v,
    position, active, (held 27 (by decide) (by decide) (by decide)).trans (endReg.trans endPtr),
    refs, depth, count, (low _ (by decide) (by decide)).trans minimal, ?_, ?_, ?_, ?_⟩,
    mask⟩ sig, ?_⟩
  · simpa (disch := decide) only [Live, held] using readyRegs
  · rw [low, keep, cursor] <;> decide
  · simp (disch := decide) only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd,
      low, keep, start, true_and]
    exact ⟨finish, limit⟩
  · rw [low, keep, alt] <;> decide
  · rw [low, keep, top] <;> decide
  · intro a j gap
    exact (writes a j (fun i hi => le_trans (by decide : 104 ≤ 1624) (gap i hi))).trans
      ((spills a j (fun i hi => le_trans (by decide : 120 ≤ 1624) (gap i hi))).trans
        (pending_frame r frame a j gap))

/-- From the linked entry a nonempty, represented base program within
the size limit reaches the first reader call. The save area is intact.
Outside the private frame the only writes initialize execution data and
the optional status. The caller can recover the signature inputs. -/
theorem firstIteration (ready : Warm p m base sp)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 1744)
    (link : r 1 &&& ~~~1 = r 1) (version : (r 14).truncate 32 = 0)
    (check : Canary p m base sp guard canary r) (out : Outputs p sp r)
    (size : DataAccess p.readable (r 11 + 28) 4) (ptr : DataAccess p.readable (r 11) 8)
    (away : DisjointRead sp 1744 (r 11) 32)
    (storage : Storage m (r 11) data (op :: tail).length)
    (view : ScriptRange m data stop (op :: tail)) (small : (op :: tail).length ≤ 10000)
    (carry : Bool := false) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      WithInputs carry (First base sp data stop r t) (SigInputs r sp data t) ∧
      Framed (pending r m) t.mem sp 1744 ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped ready.text 0 1408
  have fetch := region_span ready.exec.2 fits
  have safe := region_apart ready.safe fits
  rw [BitVec.add_zero] at image fetch safe
  have ex : TextAccess p base body.size := ⟨ready.exec.1, fetch⟩
  obtain ⟨cell, pointer, cellSafe, cellGap, valid, value, guardSafe, guardGap⟩ := check
  obtain ⟨⟨pc, rs, mem⟩, init, dest, live, frame, saved⟩ :=
    initialized ready write aligned stack cell pointer cellSafe valid value guardSafe
  dsimp only at dest live frame saved
  subst pc
  have last : data + word (op :: tail).length = stop := by
    rw [← view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨t, path, ⟨first, sig⟩, writes⟩ :=
    startLoop (frame.mapped safe image) safe access write aligned live version saved
      size ptr (storage.after frame away) small last view.live out ex true
  have all : Framed (pending r m) t.mem sp 1744 :=
    fun a n gap => (writes a n (fun i hi => le_trans (by decide : 1624 ≤ 1744) (gap i hi))).trans
      (pending_frame r frame a n gap)
  have current : Canary p t.mem base sp guard canary r := by
    refine ⟨cell, ?_, cellSafe, cellGap, valid, ?_, guardSafe, guardGap⟩
    · rw [all _ _ cellSafe, pending_read m cellGap, pointer]
    · rw [all _ _ guardSafe, pending_read m guardGap, value]
  have mapping := path.mapped (init.mapped ready.text ready.exec.2) ready.exec.2
  refine ⟨t, init.trans path, WithInputs.intro first sig, all, mem, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, header, alt, top⟩ := first.1
  refine ⟨mapping, ready.exec, access, aligned, stack, link, current, saved, ?_,
    out.2.2, alt, top, header.1⟩
  exact pending_slot out writes

end BtcLean.Impl.ISA.RV64.Eval
