import BtcLean.Impl.ISA.X86.EvalLegacyReturnOne
import BtcLean.Impl.ISA.X86.LegacyHashSteps
import BtcLean.Impl.ISA.X86.WitnessHashJoin

/-!
  # A legacy call of x86-64 SignatureHash

  The request collects the registers, the stack arguments and the
  caller's objects at the linked entry. The cache argument is read but
  never used for a legacy hash, so it may be anything.

  Checked claims:
  * The prologue and the tests reach the writer setup, or the constant
    result when SINGLE has no output at the index.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open WitnessHash
open LegacyHash (AtChoice)

set_option maxRecDepth 65536

variable {p : Permissions} {sp script tx dst data : Word} {code : List UInt8} {body : TxBody}
  {i : Nat} {method : UInt8} {s : State}

/-- A call of SignatureHash for a legacy signature. The stack pointer at
entry is `sp + 792`. -/
structure Request (p : Permissions) (sp : Word) (s : State) (script data tx dst : Word)
    (code : List UInt8) (body : TxBody) (i : Nat) (method : UInt8) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 792#64
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code is mapped, and the script is a caller object. -/
  reading : Reading p sp s.fsBase script data code s.mem
  /-- The transaction with all of its records. -/
  object : Core.Legacy.Object (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp s.mem tx body
  /-- The frame, the link and the two stack arguments are readable. -/
  stack : UserSpan p.readable sp 816
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 792#64) 8).toNat < 2 ^ 47
  /-- The signature version is BASE. -/
  version : readLE s.mem (sp + 800#64) 8 = 0
  /-- RDI is the result pointer. -/
  destArg : s.regs 7 = dst
  /-- RSI is the script object. -/
  scriptArg : s.regs 6 = script
  /-- RDX is the transaction. -/
  txArg : s.regs 2 = tx
  /-- ECX is the input index. -/
  indexArg : s.regs 1 = word i
  /-- R8D is the hash type. -/
  typeArg : s.regs 8 = method.toBitVec.zeroExtend 64
  /-- The index names an input. -/
  valid : i < body.inputs.val.length
  /-- The constant result is mapped. -/
  one : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne s.mem
  /-- It is a caller range. -/
  oneRange : Foreign p sp coreAMD64LegacyOneBase 32
  /-- The result buffer is writable. -/
  write : UserSpan p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign p sp dst 32
  /-- It overlaps neither the return link nor the guard. -/
  apart : DisjointRead dst 32 (sp + 792#64) 8 ∧ DisjointRead dst 32 (s.fsBase + 40#64) 8

/-- The frame of the routine is the upper part of its stack block. -/
theorem frame_away {a : Word} {n : Nat} (h : Foreign p sp a n) : DisjointRead sp 792 a n := by
  have := h.2.clear (os := [(0#64, 792)]) (by decide) (sp + 0#64, 792) (by simp [spots])
  rwa [BitVec.add_zero] at this

/-- The prologue and the tests lead to one of two branches. -/
theorem Request.enter (r : Request p sp s script data tx dst code body i method) :
    ∃ t, AtChoice p here sp s i method t
      (LegacyHash.destination method i body.outputs.val.length) := by
  have env := r.reading.env
  have text := env.text.1
  have ex := env.text.2
  have own := env.store 0#64 792 (by decide)
  rw [BitVec.add_zero] at own
  have near : UserSpan p.readable sp 792 := by simpa using r.stack.field 0 792 (by decide)
  have few := r.object.inputCount
  have valid := r.valid
  have fits : i < 2 ^ 32 := by omega
  have guard := frame_away r.reading.tls
  have header := r.object.header.head 40 (by decide)
  have disjoint := frame_away header
  have vec := (r.object.header.head 16 (by decide)).1
  have at8 := frame_away (r.object.header.field 8 8 (by decide))
  have at0 := frame_away (r.object.header.head 8 (by decide))
  have gap := r.object.inputGap
  rw [← r.txArg] at header disjoint vec at8 at0 gap
  obtain ⟨-, u, path1, pc1, tls1, mem1, top1, a15, a14, a3, a6, a7, a8, a9⟩ :=
    LegacyHash.save (f := s.flags) (fs := s.fsBase) text ex r.top own
  rw [show here + 0 = s.pc from (BitVec.add_zero here).trans r.pc.symm] at path1
  have path1 : CheckedTrace p s u := path1
  have frame1 : Scan.Framed s.mem u.mem sp 792 := mem1.symm ▸ LegacyHash.spills_frame _ _ _
  obtain ⟨-, v, path2, pc2, tls2, mem2, top2, b15, b14, b3, b6, b1, -, b9⟩ :=
    LegacyHash.saveLocals (f := u.flags) (fs := u.fsBase) (Eval.preserve path1 text ex) ex top1 own
      (r.stack.field 800 4 (by decide)) (r.stack.field 808 8 (by decide))
      (by rw [tls1]; exact r.reading.tls.1) (by rw [tls1]; exact guard)
  rw [← pc1] at path2
  have path2 : CheckedTrace p s v := path1.trans path2
  have number : u.regs 14 = word i := by rw [a14, r.indexArg, LegacyHash.indexLow fits]
  have base : readLE u.mem (sp + 800) 8 = 0 := by
    rw [frame1 _ _ (by simpa using (show DisjointRead (sp + 0) 792 (sp + 800) 8 from
      DisjointRead.atOffsets sp (by decide)))]
    exact r.version
  have thread : readLE u.mem (s.fsBase + 40) 8 = readLE s.mem (s.fsBase + 40) 8 :=
    frame1 _ _ guard
  rw [tls1, thread, mem1, a7, number, a8, ← r.indexArg] at mem2
  have stored : v.mem = LegacyHash.saved s sp := mem2
  have frame2 : Scan.Framed s.mem v.mem sp 792 := stored.symm ▸ LegacyHash.saved_frame _ _
  obtain ⟨-, w, path3, pc3, tls3, mem3, top3, c15, c14, c3, c9, -, -⟩ :=
    LegacyHash.inputs (f := v.flags) (fs := v.fsBase) (Eval.preserve path2 text ex) ex
      (b15.trans a15) (b14.trans number) (b6.trans a6) (b1.trans (LegacyHash.versionZero base)) vec
      (by erw [frame2 _ _ at8, frame2 _ _ at0]; exact gap) few valid
  rw [← pc2] at path3
  have path3 : CheckedTrace p s w := path2.trans path3
  obtain ⟨-, x, path4, pc4, tls4, mem4, top4, d15, d14, d3, d9⟩ :=
    LegacyHash.mode (f := w.flags) (fs := w.fsBase) (Eval.preserve path3 text ex) ex
      (top3.trans top2) (Spend.xSlot own (by decide)) (Spend.xSlot near (by decide))
      (by rw [mem3, stored]; exact LegacyHash.saved_method s sp r.typeArg)
  rw [← pc3] at path4
  rw [mem3, stored] at mem4
  have choice : AtChoice p here sp s i method x
      (if Script.Sighash.isSingle method.toUInt32 then 136 else 171) :=
    ⟨path3.trans path4, pc4, tls4.trans (tls3.trans (tls2.trans tls1)), mem4, top4,
      ⟨d15.trans (c15.trans rfl), d14.trans c14⟩,
      ⟨d3.trans (c3.trans (b3.trans a3)), d9.trans (c9.trans (b9.trans a9))⟩⟩
  exact choice.branch text ex fits header.1 disjoint
    (by rw [r.txArg]; exact r.object.outputGap) r.object.outputCount

/-- The constant result returns to the caller. -/
theorem Request.constant (r : Request p sp s script data tx dst code body i method) {t : State}
    (h : AtChoice p here sp s i method t 2143) :
    ∃ u, CheckedTrace p s u ∧ WitnessHash.Returned sp dst Script.Sighash.one.bytes s u := by
  have env := r.reading.env
  have frame := h.frame
  have own := env.store 0#64 792 (by decide)
  rw [BitVec.add_zero] at own
  have near : UserSpan p.readable sp 800 := by simpa using r.stack.field 0 800 (by decide)
  have block : DisjointRead dst 32 sp 800 := by
    have low : DisjointRead dst 32 sp 792 := (frame_away r.dest).flip
    intro j lt
    by_cases small : j < 792
    · exact low j small
    have := r.apart.1 (j - 792) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rwa [show 792 + (j - 792) = j by omega] at this
  have image : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne t.mem := by
    have keep : Changes (spots sp [(0#64, 792)]) s.mem t.mem :=
      Changes.framed frame (by simp [spots])
    exact keep.mapped (r.oneRange.2.clear (by decide)) r.one
  obtain ⟨y, back, mem, bytes⟩ := h.returnOne env.text.1 env.text.2 r.top
    (by rw [r.top]; exact r.link) near r.reading.tls.1 image r.oneRange.1
    (by rw [r.destArg]; exact r.write) (by rw [r.destArg]; exact block)
    (by rw [r.destArg]; exact r.apart.2) (frame_away r.reading.tls)
  rw [r.destArg] at mem
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := back.kept
  obtain ⟨z, w, path, -, step, same⟩ := back.path
  obtain rfl : w = y := same
  refine ⟨_, (h.path.trans path).tail step, back.link, back.top, back.result.trans r.destArg,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩, back.thread.1, back.thread.2.trans r.direction,
    ?_, ?_⟩
  · rw [back.result, r.destArg] at bytes
    exact ShaReply.reads (by rw [Script.Sighash.one_bytes]; rfl)
      (by rw [Script.Sighash.one_bytes]; decide) bytes
  · have first := spots_block (rs := []) (z := zone)
      (Changes.framed frame (by simp [spots]) : Changes ([] ++ spots sp [(0#64, 792)]) _ _)
      (by decide)
    refine (first.mono (by simp)).trans ?_
    rw [mem]
    exact Changes.framed (LegacyHash.oneStore_frame _ _) (by simp)

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
