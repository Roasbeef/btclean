import BtcLean.Impl.ISA.RV64.CoreLegacyFlow

/-!
  # The record of one input in RV64 legacy signature hashing

  Checked claims:
  * The signed input gets the script code and its sequence.
  * Any other input gets an empty script and its sequence, or sequence
    zero under NONE and SINGLE.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (serializeLegacyScriptCode emptyScript)
open BtcLean.Serialize
open CoreSha (Service library)
open Core.Sha (Buffered)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard script data tx gp tp : Word} {base m : Memory}
  {code : List UInt8} {ext : Bool} {body : TxBody} {i j q : Nat} {method : UInt8}
  {bytes : List UInt8} {t : State} {post : State → Prop} {x : TxIn}

/-- A read at the stack pointer misses every listed range. -/
theorem clearTop (sp : Word) {os : List (Word × Nat)} (n : Nat)
    (gap : ∀ q ∈ os, ∀ i : Fin n, q.2 ≤ (0#64 + BitVec.ofNat 64 i.val - q.1).toNat) :
    Clear (spots sp os) sp n := by
  have := clearSpot sp 0#64 n gap
  rwa [BitVec.add_zero] at this

/-- The store at the stack pointer changes only the first slot. -/
theorem topStore (v : Word) : Changes (spots sp [(0#64, 8)]) m (storeLE 8 m sp v) := by
  have := spotStore (r := (0#64, 8)) (os := [(0#64, 8)]) (o := 0#64) (n := 8) (sp := sp) (by simp)
    (by decide) m v
  rwa [BitVec.add_zero] at this

/-- The slot at the stack pointer is read back. -/
theorem topRead (m : Memory) (sp v : Word) : readLE (storeLE 8 m sp v) sp 8 = v :=
  Scan.read_eight ..

/-- The sequence of the input record at the stored distance is written. -/
theorem sequenceTail (sg : Signing p sp cell guard script data tx code ext body i method base)
    (h : Flow sp script tx gp tp i base j bytes 656 t)
    (slot : readLE t.mem sp 8 = word (104 * q)) (found : body.inputs.val[q]? = some x)
    (room : bytes.length + 4 < 2 ^ 64)
    (next : ∀ v, Flow sp script tx gp tp i base j (bytes ++ Codec.encode x.sequence) 678 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.mem
  have row := now.object.input q x found
  refine h.copy (o := 144#64) (ts := [(144#64, 4)]) sg.env ?_
    (spotStore (r := (144#64, 4)) (by simp) (by decide) _ _)
    ((stored_field ..).trans row.sequence) room (by decide) fun v _ _ flow => next v flow
  obtain ⟨pc, r, m⟩ := t
  obtain rfl : pc = _ := h.pc
  exact sequenceSite now.env h.live now.locals slot rfl now.header
    (now.field found 72#64 (by decide) (by decide))

/-- The signed input takes the script code and its sequence. -/
theorem signedTail (sg : Signing p sp cell guard script data tx code ext body i method base)
    (h : Flow sp script tx gp tp i base j bytes 358 t)
    (slot : readLE t.mem sp 8 = word (104 * q)) (found : body.inputs.val[q]? = some x)
    (room : bytes.length < 2 ^ 62)
    (next : ∀ v, Flow sp script tx gp tp i base j
      (bytes ++ serializeLegacyScriptCode code ++ Codec.encode x.sequence) 678 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.mem
  refine scriptCode now.toReading h.pc h.live h.data room fun v pc keep live grown => ?_
  refine sequenceTail sg ⟨pc, live, h.mem.trans (StackBlock.spots_cover keep (by decide)), grown⟩
    ((keep.read (clearTop sp 8 (by decide))).trans slot) found ?_ next
  have short := sg.small
  have one := CompactSize.encode_length_le
    (UInt64.ofNat (code.length - Script.Sighash.countCodeSeparators code))
  have two := Core.Legacy.copy_le code
  rw [List.length_append, serializeLegacyScriptCode, List.length_append]
  omega

/-- Clearing the local script changes only that object. -/
theorem emptied_changes (m : Memory) (sp : Word) :
    Changes (spots sp [(504#64, 32)]) m (emptied m sp) := by
  have one (o : Word) (m : Memory) (fit : (o - 504#64).toNat + 8 ≤ 32) :
      Changes (spots sp [(504#64, 32)]) m (storeLE 8 m (sp + o) 0#64) :=
    spotStore (r := (504#64, 32)) (by simp) fit _ _
  exact ((((one 504#64 _ (by decide)).trans (one 512#64 _ (by decide))).trans
    (one 520#64 _ (by decide))).trans (one 528#64 _ (by decide)))

/-- The size field of the cleared script is zero. -/
theorem emptied_size (m : Memory) (sp : Word) : readLE (emptied m sp) (sp + 532#64) 4 = 0 :=
  X86.StackReads.cleared _ sp 528#64

/-- An input that is not signed ends with the sequence that the hash type
selects. -/
theorem otherTail (sg : Signing p sp cell guard script data tx code ext body i method base)
    (h : Flow sp script tx gp tp i base j bytes 588 t) (other : j ≠ i)
    (found : body.inputs.val[j]? = some x) (room : bytes.length < 2 ^ 62)
    (next : ∀ v, Flow sp script tx gp tp i base j (bytes ++ Codec.encode emptyScript ++
      Codec.encode (if clears method then 0 else x.sequence)) 678 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have one : (Codec.encode emptyScript).length = 1 := rfl
  have now := sg.after h.mem
  have many := sg.object.inputCount
  have valid := sg.valid
  obtain ⟨active, -⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨pc, r, m⟩ := t
  obtain rfl : pc = _ := h.pc
  obtain ⟨u, path, call, live, r11⟩ := choiceOther now.env h.live other (by omega) (by omega)
  have temps := emptied_changes m sp
  have total := h.mem.trans (StackBlock.spots_cover (qs := hot) temps (by decide))
  refine .code path (serveCount call (sg.env.within total (by decide)) (by decide) r11
    (h.data.changes temps (clearSpot sp mainAt 104 (by decide)))
    (input := Codec.encode emptyScript) rfl (by omega) fun v pt grown => ?_)
  have size := (pt.mem.read (clearSpot sp 532#64 4 (by decide))).trans (emptied_size m sp)
  have flow : Flow sp script tx gp tp i base j (bytes ++ Codec.encode emptyScript) 618 v :=
    ⟨pt.pc, live.served pt, total.trans (StackBlock.spots_cover pt.mem (by decide)), grown⟩
  have now := sg.after flow.mem
  have room1 : (bytes ++ Codec.encode emptyScript).length + 4 < 2 ^ 64 := by
    rw [List.length_append, one]
    omega
  obtain ⟨pc, r, m2⟩ := v
  obtain rfl : pc = _ := flow.pc
  cases clear : clears method with
  | true =>
    refine flow.copy (o := 148#64) (ts := [(148#64, 4)]) sg.env
      (zeroSite now.env flow.live now.locals size clear)
      (spotStore (r := (148#64, 4)) (by simp) (by decide) _ _) (x := 0) ?_ room1 (by decide)
      fun w _ _ last => ?_
    · rw [Btcd.RiscV.readLE_store32]
      decide
    · obtain ⟨pc, r, m3⟩ := w
      obtain rfl : pc = _ := last.pc
      obtain ⟨y, path, pc4, mem4, live4⟩ := zeroNext (sg.after last.mem).env last.live
      exact .code path (next y (by simpa [clear] using last.on pc4 mem4 live4))
  | false =>
    obtain ⟨y, path, pc4, mem4, live4⟩ := keepSite now.env flow.live now.locals size clear
    have step : Changes (spots sp [(0#64, 8)]) m2 y.mem := mem4 ▸ topStore _
    refine .code path (sequenceTail sg (q := j) ⟨pc4, live4,
      flow.mem.trans (StackBlock.spots_cover step (by decide)),
      flow.data.changes step (clearSpot sp mainAt 104 (by decide))⟩ (by rw [mem4, topRead]) found
      room1 fun v last => next v (by simpa [clear] using last))

end BtcLean.Impl.ISA.RV64.CoreLegacy
