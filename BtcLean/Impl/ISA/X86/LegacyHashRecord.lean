import BtcLean.Impl.ISA.X86.LegacyHashSteps

/-!
  # The script and sequence of one legacy input

  After the outpoint the signed input takes the script code and its own
  sequence. Every other input takes an empty script. NONE and SINGLE
  replace the sequence of these inputs by zero.

  Checked claims:
  * Each arm appends the reference script field and sequence.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash (serializeLegacyScriptCode emptyScript)
open BtcLean.Serialize
open WitnessHash
open LegacyHash (clearSequence)
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script tx dst off back : Word}
  {base : Memory} {data : Word} {code : List UInt8} {body : TxBody} {i j k q : Nat}
  {method : UInt8} {bytes input : List UInt8} {t u : State} {post : State → Prop} {x : TxIn}

/-- A block without a store keeps the message. -/
theorem Flow.on (h : Flow sp fs base script tx j bytes off t)
    (pt : Point sp fs base (spots sp hot) u.regs back u) (same : u.mem = t.mem)
    (live : Live sp script tx k u.regs) : Flow sp fs base script tx k bytes back u :=
  ⟨pt, live, same ▸ h.data⟩

/-- A 32-bit load and store keep the low half of the word. -/
theorem narrow (w : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 w)).truncate 32 = w.truncate 32 := by simp

/-- The sequence of the input record at the stored distance is written. -/
theorem sequenceTail (sg : Signing p sp fs script data tx dst code body i method base)
    (h : Flow sp fs base script tx j bytes 903#64 t)
    (slot : readLE t.mem (sp + 16#64) 8 = word (104 * q)) (found : body.inputs.val[q]? = some x)
    (room : bytes.length + 4 < 2 ^ 64)
    (next : ∀ v, Flow sp fs base script tx (j + 1) (bytes ++ Codec.encode x.sequence) 947#64 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.point.mem
  have row := now.object.input q x found
  exact h.copy sg.env (sequenceSite h.point now.env h.live slot rfl
      (now.object.header.head 8 (by decide)).1 (row.record.field 72 4 (by decide)).1)
    ((narrow _).trans row.sequence) room (by decide) fun _ v _ _ _ flow => next v flow

/-- The signed input takes the script code and its sequence. -/
theorem signedTail (sg : Signing p sp fs script data tx dst code body i method base)
    (h : Flow sp fs base script tx j bytes 397#64 t)
    (slot : readLE t.mem (sp + 16#64) 8 = word (104 * q)) (found : body.inputs.val[q]? = some x)
    (room : bytes.length < 2 ^ 62)
    (next : ∀ v, Flow sp fs base script tx (j + 1)
      (bytes ++ serializeLegacyScriptCode code ++ Codec.encode x.sequence) 947#64 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.point.mem
  refine scriptCode now.toReading h.point h.live.script h.live.hash h.data room
    fun v pt grown => ?_
  refine sequenceTail (j := j) sg ⟨⟨pt.pc, pt.top, fun _ _ => rfl, pt.tls, pt.direction,
    h.point.mem.trans (StackBlock.spots_cover pt.mem (by decide))⟩, ?_, grown⟩
    ((pt.mem.read (clearSpot sp 16#64 8 (by decide))).trans slot) found ?_ next
  · exact ⟨(pt.kept 3 (by decide)).trans h.live.script,
      (pt.kept 13 (by decide)).trans h.live.hash, (pt.kept 14 (by decide)).trans h.live.index,
      (pt.kept 15 (by decide)).trans h.live.tx⟩
  · have short := sg.obj.small
    have one := CompactSize.encode_length_le
      (UInt64.ofNat (code.length - Script.Sighash.countCodeSeparators code))
    have two := Core.Legacy.copy_le code
    rw [List.length_append, serializeLegacyScriptCode, List.length_append]
    omega

/-- Clearing the local script changes only that object. -/
theorem emptied_changes (m : Memory) (sp : Word) :
    Changes (spots sp [(512#64, 32)]) m (emptied m sp) := by
  have one (o : Word) (m : Memory) (fit : (o - 512#64).toNat + 8 ≤ 32) :
      Changes (spots sp [(512#64, 32)]) m (storeLE 8 m (sp + o) 0#64) :=
    spotStore (r := (512#64, 32)) (by simp) fit _ _
  exact ((((one 512#64 _ (by decide)).trans (one 520#64 _ (by decide))).trans
    (one 528#64 _ (by decide))).trans (one 536#64 _ (by decide)))

/-- The size field of the cleared script is zero. -/
theorem emptied_size (m : Memory) (sp : Word) : readLE (emptied m sp) (sp + 540#64) 4 = 0 := by
  exact StackReads.cleared _ sp 536#64

/-- An input that is not signed writes the length zero. -/
theorem emptyStep (sg : Signing p sp fs script data tx dst code body i method base)
    (h : Flow sp fs base script tx j bytes 720#64 t)
    (room : bytes.length + 1 < 2 ^ 64)
    (next : ∀ v, Changes (spots sp ((512#64, 32) :: quiet)) t.mem v.mem →
      readLE v.mem (sp + 540#64) 4 = 0 →
      Flow sp fs base script tx j (bytes ++ Codec.encode emptyScript) 750#64 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.point.mem
  obtain ⟨-, u, path, call, live, r6⟩ := emptySite h.point now.env h.live
  have temps := emptied_changes t.mem sp
  have total := h.point.mem.trans (StackBlock.spots_cover (qs := hot) temps (by decide))
  refine .code path (serveCount call (path.direction.trans h.point.direction)
    (sg.env.within total (by decide)) (by decide) r6
    (h.data.changes temps (clearSpot sp mainAt 104 (by decide)))
    (input := Codec.encode emptyScript) rfl room fun v pt grown => ?_)
  refine next v ?_ ((pt.mem.read (clearSpot sp 540#64 4 (by decide))).trans (emptied_size _ _))
    ⟨⟨pt.pc, pt.top, fun _ _ => rfl, pt.tls, pt.direction,
      total.trans (StackBlock.spots_cover pt.mem (by decide))⟩, live.saved pt.kept, grown⟩
  exact (spots_mono temps (by simp)).trans (spots_mono pt.mem (by simp +contextual))

/-- An input that is not signed ends at one of two places. -/
theorem otherTail (sg : Signing p sp fs script data tx dst code body i method base)
    (h : Flow sp fs base script tx j bytes 720#64 t)
    (slot : readLE t.mem (sp + 16#64) 8 = word (104 * q)) (found : body.inputs.val[q]? = some x)
    (room : bytes.length < 2 ^ 62)
    (zero : clearSequence method = true → ∀ v, Flow sp fs base script tx j
      (bytes ++ Codec.encode emptyScript ++ Codec.encode (0 : UInt32)) 830#64 v →
      Served p (library p) post v)
    (keep : clearSequence method = false → ∀ v, Flow sp fs base script tx (j + 1)
      (bytes ++ Codec.encode emptyScript ++ Codec.encode x.sequence) 947#64 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have one : (Codec.encode emptyScript).length = 1 := rfl
  refine emptyStep sg h (by omega) fun u change size flow => ?_
  have now := sg.after flow.point.mem
  have room1 : (bytes ++ Codec.encode emptyScript).length + 4 < 2 ^ 64 := by
    rw [List.length_append, one]
    omega
  cases clear : clearSequence method with
  | true =>
    exact flow.copy sg.env (zeroSite flow.point now.env flow.live now.locals size clear)
      (x := 0) rfl room1 (by decide) fun _ v _ _ _ last => zero clear v last
  | false =>
    obtain ⟨-, v, path, pt, mem, live⟩ :=
      keepSite flow.point now.env flow.live now.locals size clear
    refine .code path (sequenceTail sg (flow.on pt mem live) ?_ found room1 (keep clear))
    rw [mem]
    exact (change.read (clearSpot sp 16#64 8 (by decide))).trans slot

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
