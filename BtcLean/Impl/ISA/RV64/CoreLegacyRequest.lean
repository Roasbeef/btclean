import BtcLean.Impl.ISA.RV64.CoreLegacyLoops
import BtcLean.Impl.ISA.RV64.CoreLegacyTrailer
import BtcLean.Impl.ISA.RV64.WitnessHashJoin

/-!
  # A legacy call of RV64 SignatureHash

  The request collects the registers and the caller's objects at the
  linked entry. The amount and the cache are never used for a legacy hash.

  Checked claims:
  * The prologue leads to the setup, or to the constant result when SINGLE
    has no output at the index.
  * The epilogue returns the digest and restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (isSingle)
open CoreSha (Service library saved)
open Eval.WitnessHash

set_option maxRecDepth 65536

/-- A call of SignatureHash for a legacy signature. The stack pointer at
entry is `sp + 832`. -/
structure Request (p : Permissions) (sp cell guard : Word) (s : State) (script data tx dst : Word)
    (code : List UInt8) (ext : Bool) (body : TxBody) (i : Nat) (method : UInt8) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 832#64
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The code is mapped, and the script is a caller object. -/
  reading : Reading p sp cell guard script data code ext s.mem
  /-- The transaction with all of its records. -/
  object : Core.Legacy.Object p.readable zone sp s.mem tx body
  /-- The transaction is aligned. -/
  txEven : tx.toNat % 8 = 0
  /-- So are the input records. -/
  inputsEven : (readLE s.mem tx 8).toNat % 8 = 0
  /-- So are the output records. -/
  outputsEven : (readLE s.mem (tx + 24#64) 8).toNat % 8 = 0
  /-- The signature version in A6 is BASE. -/
  version : s.regs 16 = 0
  /-- A0 is the result pointer. -/
  destArg : s.regs 10 = dst
  /-- A1 is the script object. -/
  scriptArg : s.regs 11 = script
  /-- A2 is the transaction. -/
  txArg : s.regs 12 = tx
  /-- A3 is the input index. -/
  indexArg : s.regs 13 = word i
  /-- A4 is the hash type. -/
  typeArg : s.regs 14 = fullWord method
  /-- The index names an input. -/
  valid : i < body.inputs.val.length
  /-- The linked multiplier for the input count is a caller range. -/
  thirteen : Foreign p sp coreRV64InverseThirteenBase 8
  /-- It is the inverse of thirteen. -/
  inputInverse : readLE s.mem coreRV64InverseThirteenBase 8 = 5675921253449092805
  /-- The linked multiplier for the output count is a caller range. -/
  five : Foreign p sp coreRV64InverseFiveBase 8
  /-- It is the inverse of five. -/
  outputInverse : readLE s.mem coreRV64InverseFiveBase 8 = 14757395258967641293
  /-- The table entry of the constant result is a caller range. -/
  oneSlot : Foreign p sp coreRV64LegacyOneSlotBase 8
  /-- The entry holds the address of the constant. -/
  oneEntry : readLE s.mem coreRV64LegacyOneSlotBase 8 = coreRV64LegacyOneBase
  /-- The constant result is mapped. -/
  one : Mapped coreRV64LegacyOneBase coreRV64LegacyOne s.mem
  /-- It is a caller range. -/
  oneRange : Foreign p sp coreRV64LegacyOneBase 32
  /-- The result buffer is writable. -/
  write : Span p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign p sp dst 32
  /-- It overlaps neither the constant, the guard nor its table entry. -/
  apart : DisjointRead dst 32 coreRV64LegacyOneBase 32 ∧ DisjointRead dst 32 0xd04a98 8 ∧
    DisjointRead dst 32 cell 8

variable {p : Permissions} {sp cell guard script data tx dst : Word} {code : List UInt8}
  {ext : Bool} {body : TxBody} {i : Nat} {method : UInt8} {s : State} {hash : List UInt8}

/-- The table entry of the guard is a caller range. -/
theorem Reading.got {m : Memory} (rd : Reading p sp cell guard script data code ext m) :
    Foreign p sp 0xd04a98 8 := ⟨rd.seen.slotRead.2, by
  have := rd.seen.slotGap
  rwa [show sp - BitVec.ofNat 64 4096 = sp + below.1 from below_eq sp] at this⟩

/-- The guard is a caller range. -/
theorem Reading.word {m : Memory} (rd : Reading p sp cell guard script data code ext m) :
    Foreign p sp cell 8 := ⟨rd.seen.read.2, by
  have := rd.seen.gap
  rwa [show sp - BitVec.ofNat 64 4096 = sp + below.1 from below_eq sp] at this⟩

/-- The registers and the memory after the first tests. -/
theorem Request.enter
    (r : Request p sp cell guard s script data tx dst code ext body i method) :
    CheckedArrives p s (fun t =>
      t.pc = here + (if isSingle method.toUInt32 = true ∧ body.outputs.val.length ≤ i
        then 1278 else 166) ∧
      t.mem = storeLE 8 (framed s.mem sp guard s.regs) (sp + 8#64) (fullWord method &&& 31#64) ∧
      Entered sp tx script dst i s.regs t.regs) := by
  have rd := r.reading
  have few := r.object.inputCount
  have valid := r.valid
  have run := CoreLegacy.enter rd.env r.top r.txArg r.indexArg r.version
    (r.object.header.head 8 (by decide)) (r.object.header.field 8 8 (by decide)) r.txEven
    r.object.inputGap few valid r.thirteen r.inputInverse rd.got rd.seen.slot rd.word
    rd.seen.read.1
  rw [rd.seen.value, r.scriptArg, r.destArg] at run
  obtain ⟨t, path, pc, mem, live⟩ := run
  obtain ⟨pc0, regs, heap⟩ := s
  obtain rfl : pc0 = here := r.pc
  have first := framed_changes heap sp guard regs
  have in0 : Within [(0#64, 832)] := by decide
  have env1 := rd.env.within first in0
  have obj := r.object.after first in0
  have slot : Within [(8#64, 8)] := by decide
  have store (w : Word) : Changes (spots sp [(8#64, 8)]) (framed heap sp guard regs)
      (storeLE 8 (framed heap sp guard regs) (sp + 8#64) w) :=
    spotStore (r := (8#64, 8)) (by simp) (by decide) _ _
  have full : readLE (framed heap sp guard regs) (sp + 48#64) 8 = fullWord method :=
    ((framed_kept heap sp guard regs).regs (48#64, 14) (by simp [table])).trans r.typeArg
  have head := r.object.header
  have run := kindSite (r := t.regs) (method := method) (n := body.outputs.val.length) env1 live
    full
    (CoreSpend.field_access head.1 r.txEven 24#64 8 (by decide) (by decide))
    (CoreSpend.field_access head.1 r.txEven 32#64 8 (by decide) (by decide))
    (fun w => ⟨(head.field 24 8 (by decide)).keep (store w) slot,
      (head.field 32 8 (by decide)).keep (store w) slot,
      (r.five.keep (store w) slot).trans ((r.five.keep first in0).trans r.outputInverse)⟩)
    obj.outputGap obj.outputCount (by omega)
    (CoreSpend.first_access r.five.1 (by decide) 8 (by decide) (by decide))
  obtain ⟨u, more, pc2, mem2, live2⟩ := run
  obtain ⟨pc1, r1, m1⟩ := t
  obtain rfl : pc1 = _ := pc
  obtain rfl : m1 = _ := mem
  exact ⟨u, path.trans more, pc2, mem2, live2⟩

/-- From the guard check with a stored result the routine returns. -/
theorem Request.leave
    (r : Request p sp cell guard s script data tx dst code ext body i method) {b : Memory}
    {v : State} (held : Kept b sp guard s.regs) {os : List (Word × Nat)}
    (first : Changes (spots sp os) s.mem b) (fit : Within os)
    (pc : v.pc = here + 788) (top : v.regs 2 = sp) (gp : v.regs 3 = s.regs 3)
    (tp : v.regs 4 = s.regs 4) (change : Changes ((dst, 32) :: spots sp hot) b v.mem)
    (digest : ShaReply.argument v.mem dst 32 = hash) :
    Served p (library p) (Returned sp dst hash s) v := by
  have rd := r.reading
  have sound : Within hot := by decide
  have env0 := rd.env.within first fit
  have env : Env p sp v.mem := by
    refine env0.after change fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact r.write
    · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
      exact env0.store o.1 o.2 (sound o inside)
  have away {a : Word} {n : Nat} (one : DisjointRead dst 32 a n)
      (two : Clear (spots sp hot) a n) : Clear ((dst, 32) :: spots sp hot) a n := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one
    · exact two q mem
  have link := (change.read (away r.apart.2.1 (rd.got.2.clear sound))).trans
    ((rd.got.keep first fit).trans rd.seen.slot)
  have value := (change.read (away r.apart.2.2 (rd.word.2.clear sound))).trans
    ((rd.word.keep first fit).trans rd.seen.value)
  have rest := held.after change fun q mem =>
    away (r.dest.2.clear (os := slots) (by decide) (sp + q.1, q.2)
      (List.mem_map.mpr ⟨q, mem, rfl⟩)).flip
      (clearSpot sp q.1 q.2 ((by decide : ∀ q ∈ slots, ∀ r ∈ hot, ∀ j : Fin q.2,
        r.2 ≤ (q.1 + BitVec.ofNat 64 j.val - r.1).toNat) q mem))
  obtain ⟨c, q, mem⟩ := v
  obtain rfl : c = here + 788#64 := pc
  obtain ⟨u, path, e1, e2, e3, e4, e5⟩ := finish env top rest rd.seen.slotRead link
    rd.seen.read value r.link ⟨gp, tp⟩
  refine .code path (.done ⟨e1, e3.trans r.top.symm, e4.trans r.destArg, e5, ?_, ?_⟩)
  · rw [e2]
    exact digest
  · rw [e2]
    have low := spots_block (z := zone) (rs := []) (os := os) first fit
    exact (low.mono (by simp)).trans (spots_block (z := zone) (rs := [(dst, 32)]) change sound)

/-- SINGLE without an output copies the constant one. -/
theorem constantSite {m : Memory} {g : Nat → Word} (env : Env p sp m) (top : g 2 = sp)
    (dst_ : g 10 = dst) (read : DataAccess p.readable coreRV64LegacyOneSlotBase 8)
    (entry : readLE m coreRV64LegacyOneSlotBase 8 = coreRV64LegacyOneBase) :
    CheckedArrives p ⟨here + 1278, g, m⟩ (fun t => Call .copy sp g m dst 1298#64 t ∧
      t.regs 11 = coreRV64LegacyOneBase ∧ t.regs 12 = 32#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have kept : ∀ j ∈ saved, g j = g j := fun _ _ => rfl
  change DataAccess p.readable (here + 7028038#64) 8 at read
  change readLE m (here + 7028038#64) 8 = _ at entry
  rv_steps 1 linked ex linked [entry]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, dst_, by rv_saved kept⟩, rfl, rfl⟩

/-- The copy joins the shared epilogue. -/
theorem constantNext {m : Memory} {g : Nat → Word} (env : Env p sp m) :
    CheckedArrives p ⟨here + 1298, g, m⟩ (fun t => t = ⟨here + 788, g, m⟩) := by
  have linked := env.text.1
  have ex := env.text.2
  rv_steps 1 linked ex linked [] 788
  exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
