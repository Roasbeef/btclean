import BtcLean.Impl.ISA.X86.LegacyHashRead

/-!
  # The number of separators in x86-64 SignatureHash

  The counting loop visits every token of the script code. A read that
  fails ends it.

  Checked claims:
  * The loop reaches the CompactSize writer for every script.
  * The length is the script length less the reference count.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreAMD64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash (countCodeSeparators opCodeSeparator)
open WitnessHash
open CheckSig (Linked)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script data ctx : Word} {base m : Memory}
  {g : Nat → Word} {t : State} {code : List UInt8} {cnt pos : Nat}

/-- The fixed facts of the serializer while it reads the script. -/
structure Reading (p : Permissions) (sp fs script data : Word) (code : List UInt8) (m : Memory) :
    Prop where
  /-- All linked code is mapped. -/
  linked : Linked p m
  /-- The stack block may be used. -/
  env : Env p sp m
  /-- The stack guard is a caller range. -/
  tls : Foreign p sp (fs + 40#64) 8
  /-- The script object is a caller object. -/
  obj : Script p sp m script data code

/-- These facts survive every write in the stack block. -/
theorem Reading.after {heap : Memory} {os : List (Word × Nat)}
    (h : Reading p sp fs script data code m) (keep : Changes (spots sp os) m heap)
    (fit : Within os) : Reading p sp fs script data code heap := by
  refine ⟨h.linked.changes keep fun r mem => ?_, h.env.within keep fit, h.tls, h.obj.after keep fit⟩
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact h.env.store o.1 o.2 (fit o own)

/-- The counting loop from any token boundary. -/
theorem countLoop (rd : Reading p sp fs script data code base) (body : g 3 = script)
    (hash : g 13 = ctx)
    (h : Point sp fs base (spots sp scanning) (counting g sp script cnt) 484#64 t)
    (raw : t.regs 0 = resize false (readLE t.mem (script + 28#64) 4))
    (cursor : readLE t.mem (sp + 168#64) 8 = data + word pos)
    (first : readLE t.mem (sp + 8#64) 8 = data) (slot : readLE t.mem (sp + 56#64) 8 = ctx)
    (inside : pos ≤ code.length) (few : cnt ≤ pos)
    (sum : cnt + countCodeSeparators (code.drop pos) = countCodeSeparators code) :
    ∃ tmp, Changes (spots sp scanning) base tmp ∧ readLE tmp (sp + 8#64) 8 = data ∧
      CheckedArrives p t (fun u => Call .count sp fs (copying g sp) tmp ctx 553#64 u ∧
        u.regs 6 = word (code.length - countCodeSeparators code)) := by
  induction left : code.length - pos using Nat.strongRecOn generalizing pos t cnt with
  | _ rem ih =>
  subst left
  have now := rd.after h.mem (by decide)
  have small := now.obj.small
  obtain ⟨-, u, path1, call, r7, r2, r1, r6⟩ := countAsk h now.env now.obj raw
  obtain ⟨v, path2, pt, keep, result⟩ := readStep now.linked now.env now.tls now.obj inside cursor
    call (path1.direction.trans h.direction) (by decide) r7 r2 r1 r6 h.mem (by decide)
  have path := path1.trans path2
  have after := now.after keep (by decide)
  have first := (keep.read (clearSpot sp 8#64 8 (by decide))).trans first
  have slot := (keep.read (clearSpot sp 56#64 8 (by decide))).trans slot
  unfold Core.ReadResult at result
  cases read : Scan.read (code.drop pos) with
  | none =>
    rw [read] at result
    obtain rfl : cnt = countCodeSeparators code := by
      rw [← sum, (Core.separators_none read).1, Nat.add_zero]
    obtain ⟨user, w, path3, last⟩ := countDone pt after.env after.obj (by omega) result.1 body hash
      slot
    exact ⟨v.mem, pt.mem, first, by rw [h.pc]; decide, w, path.trans path3, last⟩
  | some pair =>
    obtain ⟨tok, rest⟩ := pair
    rw [read] at result
    obtain ⟨yes, name, moved⟩ := result
    obtain ⟨sum, inside, more⟩ := Core.count_step read sum
    obtain ⟨-, w, path3, pt3, mem3, raw3⟩ := countMore pt after.env after.obj (by omega) yes name
    rw [← mem3] at first slot moved raw3
    obtain ⟨tmp, change, start, -, z, path4, last⟩ := ih (code.length - (pos + tok.byteSize))
      (by omega) pt3 raw3 (moved.trans (by rw [BitVec.add_assoc, Counts.add])) first slot inside
      (by split <;> omega) sum rfl
    exact ⟨tmp, change, start, by rw [h.pc]; decide, z, (path.trans path3).trans path4,
      last⟩

/-- From the first byte of the serializer to the CompactSize writer. -/
theorem countScript (rd : Reading p sp fs script data code t.mem) {rs : List (Word × Nat)}
    (h : Point sp fs m rs g 397#64 t) (body : g 3 = script) (hash : g 13 = ctx) :
    ∃ tmp, Changes (spots sp scanning) t.mem tmp ∧ readLE tmp (sp + 8#64) 8 = data ∧
      CheckedArrives p t (fun u => Call .count sp fs (copying g sp) tmp ctx 553#64 u ∧
        u.regs 6 = word (code.length - countCodeSeparators code)) := by
  obtain ⟨-, u, path, pc, top, tls, kept, mem, raw⟩ := startSite h rd.env rd.obj body hash
  have change : Changes (spots sp scanning) t.mem u.mem := by
    rw [mem]
    unfold scanned
    exact ((spotStore (r := (8#64, 8)) (by simp [scanning]) (by decide) _ _).trans
      (spotStore (r := (56#64, 8)) (by simp [scanning]) (by decide) _ _)).trans
      (spotStore (r := (168#64, 8)) (by simp [scanning]) (by decide) _ _)
  have size := (rd.obj.object.field 28 4 (by decide)).keep change (by decide)
  obtain ⟨tmp, more, start, -, v, path2, last⟩ := countLoop (pos := 0) (cnt := 0) rd body hash
    ⟨pc, top, kept, tls, path.direction.trans h.direction, change⟩ (raw.trans (by rw [size]))
    (by rw [mem, scanned, Scan.read_eight]; exact (BitVec.add_zero _).symm)
    (by rw [mem, scanned]; stack_reads) (by rw [mem, scanned]; stack_reads) (Nat.zero_le _) le_rfl
    (Nat.zero_add _)
  exact ⟨tmp, more, start, by rw [h.pc]; decide, v, path.trans path2, last⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
