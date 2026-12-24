import BtcLean.Impl.ISA.X86.LegacyHashCopy
import BtcLean.Impl.ISA.X86.LegacyHashCount
import BtcLean.Impl.ISA.X86.LegacyHashServe

/-!
  # The serialized script code in x86-64 SignatureHash

  The two loops together write the script code of the signed input. The
  script may have any length below 2^31 and need not parse.

  Checked claims:
  * The message grows by the reference serialization of the script code.
  * Only the hash context, the loop locals and the stack below the frame
    change.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreAMD64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash (countCodeSeparators removeCodeSeparators opCodeSeparator
  serializeLegacyScriptCode)
open BtcLean.Serialize
open WitnessHash
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script data : Word} {base m : Memory}
  {g : Nat → Word} {t : State} {code out head : List UInt8} {start pos : Nat}
  {post : State → Prop}

/-- The ranges that the serializer changes. -/
def scripting : List (Word × Nat) := (mainAt, 104) :: scanning

/-- A piece of the script as the source of a write. -/
theorem piece_source (obj : Script p sp m script data code) {a b : Nat} (le : a ≤ b)
    (fit : b ≤ code.length) :
    (word (b - a)).toNat = b - a ∧ Foreign p sp (data + word a) (b - a) ∧
      ShaReply.argument m (data + word a) (word (b - a)) = Core.piece code a b := by
  have small := obj.small
  exact ⟨Counts.value (by omega), obj.payload.field a (b - a) (by omega),
    slice_part obj.bytes (by omega) (by omega)⟩

/-- A write from the frame keeps the bound on the changes. -/
theorem wrote {back : Word} {G : Nat → Word} {v w : State} {os : List (Word × Nat)}
    (h : Point sp fs v.mem (spots sp quiet) G back w) (before : Changes (spots sp os) base v.mem)
    (sub : ∀ q ∈ quiet, q ∈ os) : Point sp fs base (spots sp os) G back w :=
  ⟨h.pc, h.top, h.kept, h.tls, h.direction, before.trans (spots_mono h.mem sub)⟩

/-- The copying loop from any token boundary. -/
theorem copyLoop (rd : Reading p sp fs script data code base) (body : g 3 = script)
    (hash : g 13 = sp + mainAt) (small : head.length + code.length < 2 ^ 63)
    (next : ∀ v, Point sp fs base (spots sp scripting) (copying g sp) 903#64 v →
      Buffered v.mem (sp + mainAt) (head ++ removeCodeSeparators code) →
      Served p (library p) post v)
    (h : Point sp fs base (spots sp scripting) (copying g sp) 617#64 t)
    (data_ : Buffered t.mem (sp + mainAt) (head ++ out))
    (cursor : readLE t.mem (sp + 168#64) 8 = data + word pos)
    (first : readLE t.mem (sp + 8#64) 8 = data + word start)
    (cp : Core.Copying code out start pos) : Served p (library p) post t := by
  induction left : code.length - pos using Nat.strongRecOn generalizing pos start out t with
  | _ rem ih =>
  subst left
  have now := rd.after h.mem (by decide)
  have short := now.obj.small
  have order := cp.order
  have inside := cp.inside
  have room := cp.room
  obtain ⟨-, u, path1, call, r7, r2, r1, r6⟩ := copyAsk h now.env now.obj body
  obtain ⟨v, path2, pt, keep, result⟩ := readStep now.linked now.env now.tls now.obj cp.inside
    cursor call (path1.direction.trans h.direction) (by decide) r7 r2 r1 r6 h.mem
    (by decide)
  refine .code (path1.trans path2) ?_
  have after := now.after keep (by decide)
  have first := (keep.read (clearSpot sp 8#64 8 (by decide))).trans first
  have data_ := data_.changes keep (clearSpot sp mainAt 104 (by decide))
  unfold Core.ReadResult at result
  cases read : Scan.read (code.drop pos) with
  | none =>
    rw [read] at result
    obtain ⟨no, -, moved⟩ := result
    obtain ⟨fit, whole⟩ := cp.last read
    rw [BitVec.add_assoc, Counts.add] at moved
    by_cases all : start = code.length
    · subst all
      obtain ⟨-, w, path3, pt3, mem3⟩ := copyEmpty pt after.env after.obj body no first
      exact .code path3 (next w pt3 (cp.done ▸ mem3 ▸ data_))
    · obtain ⟨-, w, path3, call, r6, r2⟩ := copyLast pt after.env after.obj body hash no (by omega)
        first moved (by omega) fit
      refine .code path3 ?_
      obtain ⟨len, from_, bytes⟩ := piece_source after.obj (a := start) (by omega) fit
      refine serveWrite call (path3.direction.trans pt.direction) after.env (by decide) r6 r2
        data_ bytes (len.symm ▸ from_.1) (len.symm ▸ from_.2.clear (by decide)) ?_
        fun z pt4 more => ?_
      · rw [List.length_append, Core.piece_length fit]
        omega
      · rw [List.append_assoc, whole] at more
        exact next z (wrote pt4 pt.mem (by decide)) more
  | some pair =>
    obtain ⟨tok, rest⟩ := pair
    rw [read] at result
    obtain ⟨yes, name, moved⟩ := result
    by_cases sep : tok.opcode = opCodeSeparator
    · obtain ⟨skip, one⟩ := cp.skip read sep
      have beyond := skip.inside
      rw [BitVec.add_assoc, Counts.add, one] at moved
      obtain ⟨-, w, path3, call, r6, r2⟩ := copySkip pt after.env yes hash
        (name.trans (by rw [sep]; rfl)) first moved (by omega) (by omega)
      refine .code path3 ?_
      rw [show pos + 1 - start - 1 = pos - start by omega] at r2
      obtain ⟨len, from_, bytes⟩ := piece_source after.obj (a := start) order inside
      refine serveWrite call (path3.direction.trans pt.direction) after.env (by decide) r6 r2
        data_ bytes (len.symm ▸ from_.1) (len.symm ▸ from_.2.clear (by decide)) ?_
        fun z pt4 more => ?_
      · rw [List.length_append, Core.piece_length inside]
        omega
      · have pt5 := wrote pt4 pt.mem (by decide : ∀ q ∈ quiet, q ∈ scripting)
        have moved := (pt4.mem.read (clearSpot sp 168#64 8 (by decide))).trans moved
        obtain ⟨-, y, path5, pc, top, tls, kept, mem⟩ := copyNext pt5
          (rd.after pt5.mem (by decide)).env moved
        have step : Changes (spots sp [(8#64, 8)]) z.mem y.mem := by
          rw [mem]
          exact spotStore (r := (8#64, 8)) (by simp) (by decide) _ _
        refine .code path5 (ih (code.length - (pos + 1)) (by omega) (out := out ++
          Core.piece code start pos) (start := pos + 1) (pos := pos + 1) ⟨pc, top, kept, tls,
            path5.direction.trans pt5.direction, pt5.mem.trans (spots_mono step (by decide))⟩ ?_
            ((step.read (clearSpot sp 168#64 8 (by decide))).trans moved)
            (by rw [mem, Scan.read_eight]) skip rfl)
        rw [← List.append_assoc]
        exact more.changes step (clearSpot sp mainAt 104 (by decide))
    · have keepc := cp.keep read sep
      have inside := keepc.inside
      have more := (Core.separators_some read).2.1
      obtain ⟨-, w, path3, pt3, mem3⟩ := copyMore pt after.env yes sep name
      rw [BitVec.add_assoc, Counts.add] at moved
      exact .code path3 (ih (code.length - (pos + tok.byteSize)) (by omega) pt3 (mem3 ▸ data_)
        (mem3 ▸ moved) (mem3 ▸ first) keepc rfl)

/-- The whole script code of the signed input. -/
theorem scriptCode (rd : Reading p sp fs script data code t.mem) {rs : List (Word × Nat)}
    (h : Point sp fs m rs g 397#64 t) (body : g 3 = script) (hash : g 13 = sp + mainAt)
    (data_ : Buffered t.mem (sp + mainAt) head) (small : head.length < 2 ^ 62)
    (next : ∀ v, Point sp fs t.mem (spots sp scripting) (copying g sp) 903#64 v →
      Buffered v.mem (sp + mainAt) (head ++ serializeLegacyScriptCode code) →
      Served p (library p) post v) : Served p (library p) post t := by
  obtain ⟨tmp, change, first, -, u, path, call, r6⟩ := countScript rd h body hash
  have short := rd.obj.small
  have after := rd.after change (by decide)
  have nine := CompactSize.encode_length_le
    (UInt64.ofNat (code.length - countCodeSeparators code))
  refine .code path (serveCount call (path.direction.trans h.direction) after.env (by decide) r6
    (data_.changes change (clearSpot sp mainAt 104 (by decide)))
    (input := CompactSize.encode (UInt64.ofNat (code.length - countCodeSeparators code)))
    rfl (by omega) fun v pt more => ?_)
  have pt1 := wrote (v := ⟨0, fun _ => 0, u.flags, tmp, 0⟩) pt
    (spots_mono change (by decide : ∀ q ∈ scanning, q ∈ scripting)) (by decide)
  have first := (pt.mem.read (clearSpot sp 8#64 8 (by decide))).trans first
  obtain ⟨-, w, path2, pc, top, tls, kept, mem⟩ := copyStart pt1
    (rd.after pt1.mem (by decide)).env first
  have step : Changes (spots sp [(168#64, 8)]) v.mem w.mem := by
    rw [mem]
    exact spotStore (r := (168#64, 8)) (by simp) (by decide) _ _
  refine .code path2 (copyLoop (start := 0) (pos := 0) (out := [])
    (head := head ++ CompactSize.encode (UInt64.ofNat (code.length - countCodeSeparators code)))
    rd body hash ?_ (fun z pt2 all => next z pt2 ?_)
    ⟨pc, top, kept, tls, path2.direction.trans pt.direction,
      pt1.mem.trans (spots_mono step (by decide))⟩ ?_ ?_ ?_ (.zero code))
  · rw [List.length_append]
    omega
  · rw [serializeLegacyScriptCode, ← List.append_assoc]
    exact all
  · rw [List.append_nil]
    exact more.changes step (clearSpot sp mainAt 104 (by decide))
  · rw [mem, Scan.read_eight]
    exact (BitVec.add_zero _).symm
  · exact ((step.read (clearSpot sp 8#64 8 (by decide))).trans first).trans (BitVec.add_zero _).symm

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
