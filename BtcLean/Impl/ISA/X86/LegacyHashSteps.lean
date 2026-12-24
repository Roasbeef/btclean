import BtcLean.Impl.ISA.Core.LegacyMessage
import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.X86.LegacyHashCode
import BtcLean.Impl.ISA.X86.LegacyHashInput

/-!
  # Single writes of the legacy serializer

  Every write from the loops follows one pattern. A block may fill one
  local, and the call appends its source to the message.

  Checked claims:
  * A write keeps the live registers and every local outside the call.
  * A local copy of a 32-bit field appends its encoding.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open WitnessHash
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script tx dst off back src len v o : Word}
  {base tmp : Memory} {data : Word} {code : List UInt8} {body : TxBody} {i j k : Nat}
  {method : UInt8} {bytes input : List UInt8} {t : State} {post extra : State → Prop}
  {ts : List (Word × Nat)}

/-- The caller's objects and the fixed locals of one legacy signature
hash. -/
structure Signing (p : Permissions) (sp fs script data tx dst : Word) (code : List UInt8)
    (body : TxBody) (i : Nat) (method : UInt8) (m : Memory) : Prop
    extends Reading p sp fs script data code m where
  /-- The transaction with all of its records. -/
  object : Core.Legacy.Object (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp m tx body
  /-- The fixed locals. -/
  locals : Locals m sp dst i (Core.Legacy.inputCount body method.toUInt32) method
  /-- The index names an input. -/
  valid : i < body.inputs.val.length

/-- These facts survive every write of the loops. -/
theorem Signing.after {m heap : Memory}
    (h : Signing p sp fs script data tx dst code body i method m)
    (keep : Changes (spots sp hot) m heap) :
    Signing p sp fs script data tx dst code body i method heap :=
  ⟨h.toReading.after keep (by decide), h.object.after keep (by decide), h.locals.after keep,
    h.valid⟩

/-- The state of the loops between two calls. -/
structure Flow (sp fs : Word) (base : Memory) (script tx : Word) (j : Nat) (bytes : List UInt8)
    (off : Word) (t : State) : Prop where
  /-- Control and the changes since the loops started. -/
  point : Point sp fs base (spots sp hot) t.regs off t
  /-- The live registers. -/
  live : Live sp script tx j t.regs
  /-- The message so far. -/
  data : Buffered t.mem (sp + mainAt) bytes

/-- The live registers are callee-saved. -/
theorem Live.saved {a b : Nat → Word} (h : Live sp script tx j a)
    (same : ∀ q ∈ saved, b q = a q) : Live sp script tx j b :=
  ⟨(same 3 (by decide)).trans h.script, (same 13 (by decide)).trans h.hash,
    (same 14 (by decide)).trans h.index, (same 15 (by decide)).trans h.tx⟩

/-- A block that fills at most the locals `ts` and then calls Write. -/
theorem Flow.write (h : Flow sp fs base script tx j bytes off t) (env : Env p sp base)
    (run : CheckedArrives p t (fun u => Call .write sp fs u.regs tmp (sp + mainAt) back u ∧
      Live sp script tx k u.regs ∧ extra u ∧ u.regs 6 = src ∧ u.regs 2 = len))
    (temps : Changes (spots sp ts) t.mem tmp)
    (sub : ∀ q ∈ ts, ∃ r ∈ hot, (q.1 - r.1).toNat + q.2 ≤ r.2)
    (gap : ∀ q ∈ ts, ∀ i : Fin 104, q.2 ≤ (mainAt + BitVec.ofNat 64 i.val - q.1).toNat)
    (arg : ShaReply.argument tmp src len = input) (read : UserSpan p.readable src len.toNat)
    (away : Clear (spots sp quiet) src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64) (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ u v, extra u → (∀ q ∈ saved, v.regs q = u.regs q) →
      Changes (spots sp (ts ++ quiet)) t.mem v.mem → Changes (spots sp quiet) tmp v.mem →
      Flow sp fs base script tx k (bytes ++ input) back v → Served p (library p) post v) :
    Served p (library p) post t := by
  obtain ⟨-, u, path, call, live, more, r6, r2⟩ := run
  have total := h.point.mem.trans (StackBlock.spots_cover temps sub)
  refine .code path (serveWrite call (path.direction.trans h.point.direction)
    (env.within total (by decide)) user r6 r2 (h.data.changes temps (clearSpot sp mainAt 104 gap))
    arg read away fits fun v pt grown => ?_)
  refine next u v more pt.kept ?_ pt.mem ⟨⟨pt.pc, pt.top, fun _ _ => rfl, pt.tls, pt.direction,
    total.trans (StackBlock.spots_cover pt.mem (by decide))⟩, live.saved pt.kept, grown⟩
  exact (spots_mono temps fun q mem => List.mem_append_left _ mem).trans
    (spots_mono pt.mem fun q mem => List.mem_append_right _ mem)

/-- A block that copies a 32-bit field to a local and then writes it. -/
theorem Flow.copy (h : Flow sp fs base script tx j bytes off t) (env : Env p sp base)
    (run : CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 4 t.mem (sp + o) v) (sp + mainAt) back u ∧
      Live sp script tx k u.regs ∧ extra u ∧ u.regs 6 = sp + o ∧ u.regs 2 = 4#64))
    {x : UInt32} (val : v.truncate 32 = x.toBitVec) (fits : bytes.length + 4 < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ u v, extra u → (∀ q ∈ saved, v.regs q = u.regs q) →
      Changes (spots sp ([(o, 4)] ++ quiet)) t.mem v.mem →
      Flow sp fs base script tx k (bytes ++ Codec.encode x) back v → Served p (library p) post v)
    (room : (o - 128#64).toNat + 4 ≤ 48 := by decide)
    (span : (o - below.1).toNat + 4 ≤ 4896 := by decide)
    (gap : ∀ q ∈ [(o, 4)], ∀ i : Fin 104,
      q.2 ≤ (mainAt + BitVec.ofNat 64 i.val - q.1).toNat := by decide)
    (far : ∀ q ∈ quiet, ∀ i : Fin 4, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat := by decide) :
    Served p (library p) post t := by
  refine h.write env run (spotStore (r := (o, 4)) (by simp) (by simp) _ _) ?_ gap
    (SerializerWord.read32 (v := x) ?_) (env.load o 4 span) (clearSpot sp o 4 far) fits user
    fun u v more same change _ => next u v more same change
  · intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨(128#64, 48), by simp [hot], room⟩
  · rw [Btcd.RiscV.readLE_store32]
    simpa using val

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
