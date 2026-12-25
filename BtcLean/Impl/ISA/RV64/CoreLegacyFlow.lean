import BtcLean.Impl.ISA.Core.LegacyMessage
import BtcLean.Impl.ISA.Core.LegacyObject
import BtcLean.Impl.ISA.RV64.CoreLegacyCode
import BtcLean.Impl.ISA.RV64.CoreLegacyInput
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The state of the RV64 legacy signature hash between two calls

  Checked claims:
  * The caller's objects and the fixed locals survive every write of the
    loops.
  * A block that ends in a call of Write appends the bytes that it passes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Sha (Buffered)
open Eval.WitnessHash
open CoreSpend (field_access)

set_option maxRecDepth 65536

/-- The caller's objects and the fixed locals of one legacy signature
hash. -/
structure Signing (p : Permissions) (sp cell guard script data tx : Word) (code : List UInt8)
    (ext : Bool) (body : TxBody) (i : Nat) (method : UInt8) (m : Memory) : Prop
    extends Reading p sp cell guard script data code ext m where
  /-- The transaction with all of its records. -/
  object : Core.Legacy.Object p.readable zone sp m tx body
  /-- The transaction is aligned. -/
  txEven : tx.toNat % 8 = 0
  /-- So are the input records. -/
  inputsEven : (readLE m tx 8).toNat % 8 = 0
  /-- So are the output records. -/
  outputsEven : (readLE m (tx + 24#64) 8).toNat % 8 = 0
  /-- The fixed locals. -/
  locals : Locals m sp i (Core.Legacy.inputCount body method.toUInt32) method
  /-- The index names an input. -/
  valid : i < body.inputs.val.length

/-- The state of the loops between two calls. -/
structure Flow (sp script tx gp tp : Word) (i : Nat) (base : Memory) (j : Nat)
    (bytes : List UInt8) (off : Word) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = here + off
  /-- The live registers. -/
  live : Live sp script tx gp tp i j t.regs
  /-- The changes since the loops started. -/
  mem : Changes (spots sp hot) base t.mem
  /-- The message so far. -/
  data : Buffered t.mem (sp + mainAt) bytes

variable {p : Permissions} {sp cell guard script data tx gp tp off back src len v o : Word}
  {base tmp m heap : Memory} {code : List UInt8} {ext : Bool} {body : TxBody} {i j k q : Nat}
  {method : UInt8} {bytes input : List UInt8} {t : State} {post extra : State → Prop}
  {ts : List (Word × Nat)}

/-- These facts survive every write of the loops. -/
theorem Signing.after (h : Signing p sp cell guard script data tx code ext body i method m)
    (keep : Changes (spots sp hot) m heap) :
    Signing p sp cell guard script data tx code ext body i method heap :=
  ⟨h.toReading.after keep (by decide), h.object.after keep (by decide), h.txEven,
    ((h.object.header.head 8 (by decide)).keep keep (by decide)) ▸ h.inputsEven,
    ((h.object.header.field 24 8 (by decide)).keep keep (by decide)) ▸ h.outputsEven,
    h.locals.after keep, h.valid⟩

/-- The first header field can be loaded. -/
theorem Signing.header (h : Signing p sp cell guard script data tx code ext body i method m) :
    DataAccess p.readable tx 8 :=
  CoreSpend.first_access h.object.header.1 h.txEven 8 (by decide) (by decide)

/-- A 32-bit field of an input record can be loaded. -/
theorem Signing.field (h : Signing p sp cell guard script data tx code ext body i method m)
    {x : TxIn} (found : body.inputs.val[q]? = some x) (o : Word) (fit : o.toNat + 4 ≤ 76)
    (part : o.toNat % 4 = 0) :
    DataAccess p.readable (readLE m tx 8 + word (104 * q) + o) 4 := by
  refine field_access (h.object.input q x found).record.1 ?_ o 4 fit ⟨by decide, part⟩
  have even := h.inputsEven
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- A block without a store keeps the message. -/
theorem Flow.on {u : State} (h : Flow sp script tx gp tp i base j bytes off t)
    (pc : u.pc = here + back) (same : u.mem = t.mem) (live : Live sp script tx gp tp i k u.regs) :
    Flow sp script tx gp tp i base k bytes back u :=
  ⟨pc, live, same ▸ h.mem, same ▸ h.data⟩

/-- A block that fills at most the locals `ts` and then calls Write. -/
theorem Flow.write (h : Flow sp script tx gp tp i base j bytes off t) (env : Env p sp base)
    (run : CheckedArrives p t (fun u => Call .write sp u.regs tmp (sp + mainAt) back u ∧
      Live sp script tx gp tp i k u.regs ∧ extra u ∧ u.regs 11 = src ∧ u.regs 12 = len))
    (temps : Changes (spots sp ts) t.mem tmp)
    (sub : ∀ q ∈ ts, ∃ r ∈ hot, (q.1 - r.1).toNat + q.2 ≤ r.2)
    (gap : ∀ q ∈ ts, ∀ i : Fin 104, q.2 ≤ (mainAt + BitVec.ofNat 64 i.val - q.1).toNat)
    (arg : ShaReply.argument tmp src len = input) (read : Span p.readable src len.toNat)
    (away : Clear (spots sp quiet) src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64) (even : (here + back).toNat % 2 = 0)
    (next : ∀ u v, extra u → (∀ q ∈ saved, v.regs q = u.regs q) →
      Changes (spots sp (ts ++ quiet)) t.mem v.mem → Changes (spots sp quiet) tmp v.mem →
      Flow sp script tx gp tp i base k (bytes ++ input) back v → Served p (library p) post v) :
    Served p (library p) post t := by
  obtain ⟨u, path, call, live, more, r11, r12⟩ := run
  have total := h.mem.trans (StackBlock.spots_cover temps sub)
  refine .code path (serveWrite call (env.within total (by decide)) even r11 r12
    (h.data.changes temps (clearSpot sp mainAt 104 gap)) arg read away fits fun v pt grown => ?_)
  refine next u v more pt.kept ?_ pt.mem ⟨pt.pc, live.served pt,
    total.trans (StackBlock.spots_cover pt.mem (by decide)), grown⟩
  exact (spots_mono temps fun q mem => List.mem_append_left _ mem).trans
    (spots_mono pt.mem fun q mem => List.mem_append_right _ mem)

/-- A block that fills locals, copies a 32-bit field to one of them and
then writes it. -/
theorem Flow.copy (h : Flow sp script tx gp tp i base j bytes off t) (env : Env p sp base)
    (run : CheckedArrives p t (fun u => Call .write sp u.regs tmp (sp + mainAt) back u ∧
      Live sp script tx gp tp i k u.regs ∧ u.regs 11 = sp + o ∧ u.regs 12 = 4#64))
    (temps : Changes (spots sp ts) t.mem tmp) {x : UInt32}
    (val : (readLE tmp (sp + o) 4).truncate 32 = x.toBitVec) (fits : bytes.length + 4 < 2 ^ 64)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Changes (spots sp (ts ++ quiet)) t.mem v.mem →
      Changes (spots sp quiet) tmp v.mem →
      Flow sp script tx gp tp i base k (bytes ++ Codec.encode x) back v →
      Served p (library p) post v)
    (sub : ∀ q ∈ ts, ∃ r ∈ hot, (q.1 - r.1).toNat + q.2 ≤ r.2 := by decide)
    (span : (o - below.1).toNat + 4 ≤ 4928 := by decide)
    (gap : ∀ q ∈ ts, ∀ i : Fin 104,
      q.2 ≤ (mainAt + BitVec.ofNat 64 i.val - q.1).toNat := by decide)
    (far : ∀ q ∈ quiet, ∀ i : Fin 4, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat := by decide) :
    Served p (library p) post t :=
  h.write (extra := fun _ => True) env (run.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2⟩)
    temps sub gap (SerializerWord.read32 (v := x) val) (env.load o 4 span) (clearSpot sp o 4 far)
    fits even fun _ v _ _ change quick flow => next v change quick flow

/-- A stored 32-bit field is read back. -/
theorem stored_field (m : Memory) (a w : Word) :
    (readLE (storeLE 4 m a (signed w)) a 4).truncate 32 = w.truncate 32 := by
  rw [Btcd.RiscV.readLE_store32]
  refine Eq.trans ?_ (signed_low w)
  simp

end BtcLean.Impl.ISA.RV64.CoreLegacy
