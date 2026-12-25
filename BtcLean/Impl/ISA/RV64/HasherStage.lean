import BtcLean.Impl.ISA.Core.Bip143.OutputRow
import BtcLean.Impl.ISA.RV64.HasherWriter

/-!
  # Calls to the services from a hashing routine

  Between calls the routine holds its context and the caller's pointers
  in callee-saved registers. A stage records them, the bound on every
  write so far and the message in the hash context. A checked block
  leads to a call and the contract leads back to the next stage.

  Checked claims:
  * Each reached call satisfies the shared entry conditions.
  * A Write appends the bytes that it reads from its source.
  * The output serializer appends the encoding of its output.
  * Finalize stores the SHA-256 digest of the message.
  * memcpy gives its destination the bytes of its source.
  * The next stage starts at the return address.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash (below below_eq codeAway aligned_add saved_all)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

open BtcLean.Serialize
open Core.Sha (Buffered)
open Core.Bip143 (OutputRow outputBytes)
open StackBlock (spots)
open ShaReply (argument)

variable {R : Routine} {p : Permissions} {sp c obj off back src len dst : Word} {m tmp : Memory}
  {rs ts : List (Word × Nat)} {g g' : Nat → Word} {bytes input : List UInt8} {s t u : State}
  {k : Service} {post extra : State → Prop}

/-- A checked block to a service entry, followed by any reply, reaches
the return point with the same bound on changed bytes. -/
theorem Point.serve (h : Point R sp m rs g off t) (env : Env R p sp m)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2)
    (run : CheckedArrives p t (fun u => Call R k sp g' tmp obj back u ∧ extra u))
    (temps : Changes rs t.mem tmp) (even : (R.base + back).toNat % 2 = 0)
    (needs : ∀ u, Call R k sp g' tmp obj back u → extra u → k.needs p u)
    (writes : ∀ u, Call R k sp g' tmp obj back u → extra u → ∀ r ∈ k.writes u, r ∈ rs)
    (next : ∀ u v, Call R k sp g' tmp obj back u → extra u →
      Changes (k.writes u) u.mem v.mem → k.effect u v → Point R sp m rs g' back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  obtain ⟨u, path, call, more⟩ := run
  have change : Changes rs m u.mem := call.mem ▸ h.mem.trans temps
  have code := env.after change own
  have entry : CoreSha.Entry p u k := by
    refine ⟨call.pc, code.services k, by rw [call.top]; exact env.aligned,
      by rw [call.link]; exact even, ?_⟩
    rw [call.top, below_eq]
    have fit : (below.1 - below.1).toNat + 4096 ≤ R.size := by simpa using R.room
    exact ⟨env.load below.1 4096 fit, env.store below.1 4096 fit⟩
  have ready : (library p).ready u := ⟨k, entry, needs u call more⟩
  refine .code path (.call ready (CoreSha.library_replies ready) fun v reply => ?_)
  obtain ⟨ret, all⟩ := reply
  obtain ⟨delta, effect⟩ := all k call.pc
  exact next u v call more delta effect ⟨ret.pc.trans call.link, ret.top.trans call.top,
    fun j mem => (ret.kept j mem).trans (call.kept j mem),
    change.trans (delta.mono (writes u call more))⟩

/-- The context is a receiver for every hash service. -/
theorem Writer.receiver (w : Writer R p sp c m rs) (call : Call R k sp g' tmp (sp + c) back u) :
    CoreSha.Receiver p u := by
  unfold CoreSha.Receiver CoreSha.Below
  rw [call.obj, call.top, below_eq]
  exact ⟨(w.env.get w.slot).1, w.env.load c 104 w.fits, w.env.store c 104 w.fits, w.apart⟩

/-- The two ranges changed by the services that write a receiver. -/
theorem Writer.pair (w : Writer R p sp c m rs) (call : Call R k sp g' tmp (sp + c) back u) :
    ∀ r ∈ [(u.regs 2 - 4096, 4096), (u.regs 10, 104)], r ∈ rs := by
  rw [call.top, below_eq, call.obj]
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact w.low
  · exact w.obj

/-- The stack range below the frame. -/
theorem below_gap (call : Call R k sp g' tmp obj back u) {a : Word} {n : Nat}
    (gap : DisjointRead (sp + below.1) 4096 a n) : CoreSha.Below u a n := by
  unfold CoreSha.Below
  rwa [call.top, below_eq]

/-- The routine at a fixed offset with a message in its context. -/
structure Stage (R : Routine) (sp : Word) (m : Memory) (rs : List (Word × Nat)) (c : Word)
    (g : Nat → Word) (bytes : List UInt8) (off : Word) (t : State) : Prop
    extends Point R sp m rs g off t where
  /-- The context represents the bytes written so far. -/
  data : Buffered t.mem (sp + c) bytes

/-- The context keeps its message up to the service entry. -/
theorem Stage.entry (h : Stage R sp m rs c g bytes off t)
    (call : Call R k sp g' tmp (sp + c) back u)
    (temps : Changes ts t.mem tmp) (gap : Clear ts (sp + c) 104) :
    Buffered u.mem (u.regs 10) bytes := by
  rw [call.mem, call.obj]
  exact h.data.changes temps gap

/-- A call to Write appends the bytes read from its source. -/
theorem Stage.write (h : Stage R sp m rs c g bytes off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .write sp g' tmp (sp + c) back u ∧
      u.regs 11 = src ∧ u.regs 12 = len))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts (sp + c) 104)
    (arg : argument tmp src len = input) (read : Span p.readable src len.toNat)
    (apart : DisjointRead (sp + c) 104 src len.toNat)
    (low : DisjointRead (sp + below.1) 4096 src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64) (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Stage R sp m rs c g' (bytes ++ input) back v → v.regs 10 = sp + c →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w.env w.own run (temps.mono sub) even
    (fun u call more => ⟨w.receiver call, ?_⟩) (fun u call _ => w.pair call)
    (fun u v call more _ effect pt => ?_)
  · rw [more.1, more.2]
    exact ⟨read, by rw [call.obj]; exact apart, below_gap call low⟩
  · obtain ⟨grow, result⟩ := effect
    rw [more.1, more.2, call.mem, arg] at grow
    have := grow bytes (call.mem ▸ h.entry call temps gap) fits
    rw [call.obj] at this result
    exact next v ⟨pt, this⟩ result

/-- A call to the output serializer appends the encoded output. -/
theorem Stage.output {row data : Word} {out : TxOut} {os : List (Word × Nat)}
    (h : Stage R sp m (spots sp os) c g bytes off t) (w : Writer R p sp c m (spots sp os))
    (fit : Within R os)
    (run : CheckedArrives p t (fun u => Call R .output sp g' t.mem (sp + c) back u ∧
      u.regs 11 = readLE t.mem row 8 ∧ u.regs 12 = row + 8#64))
    (rec : OutputRow p.readable R.zone sp m row data out) (aligned : row.toNat % 8 = 0)
    (fits : bytes.length + (Codec.encode out).length < 2 ^ 64)
    (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Stage R sp m (spots sp os) c g' (bytes ++ Codec.encode out) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have now := rec.after h.mem fit
  have clear {a : Word} {n : Nat} (f : Foreign R p sp a n) := f.2.clear fit
  refine h.toPoint.serve w.env w.own run Changes.refl even
    (fun u call more => ⟨w.receiver call, ?_⟩) (fun u call _ => w.pair call)
    (fun u v call more _ effect pt => ?_)
  · have size := now.decode
    unfold CoreSha.Source
    rw [more.2, call.mem, size.1, size.2, call.obj]
    have script := rec.record.field 8 32 (by decide)
    exact ⟨aligned_add aligned (by decide) (by decide),
      ⟨script.1, clear script (sp + c, 104) w.obj,
        below_gap call (clear script (sp + below.1, below.2) w.low)⟩,
      ⟨rec.payload.1, clear rec.payload (sp + c, 104) w.obj,
        below_gap call (clear rec.payload (sp + below.1, below.2) w.low)⟩⟩
  · have grow : Core.Sha.Absorbed u.mem v.mem (u.regs 10)
        (outputBytes u.mem (u.regs 11) (u.regs 12)) := effect
    rw [more.1, more.2, call.mem, now.encode, call.obj] at grow
    exact next v ⟨pt, grow bytes h.data fits⟩

/-- Finalize stores the SHA-256 digest of the message at its destination. -/
theorem Stage.finalize (h : Stage R sp m rs c g bytes off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .finalize sp g' tmp (sp + c) back u ∧
      u.regs 11 = dst))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts (sp + c) 104)
    (out : (dst, 32) ∈ rs) (apart : DisjointRead (sp + c) 104 dst 32)
    (low : DisjointRead (sp + below.1) 4096 dst 32) (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Point R sp m rs g' back v → argument v.mem dst 32 = Sha256.sha256 bytes →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w.env w.own run (temps.mono sub) even
    (fun u call more => ⟨w.receiver call, ?_⟩) (fun u call more => ?_)
    (fun u v call more _ effect pt => ?_)
  · rw [more, call.obj]
    exact ⟨w.own _ out, apart, below_gap call low⟩
  · intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact w.pair call _ (by simp)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact w.pair call _ (by simp)
    · rw [List.mem_singleton.mp mem, more]
      exact out
  · have digest := effect bytes (h.entry call temps gap)
    rw [more] at digest
    exact next v pt digest

/-- The constructor installs an empty message. -/
theorem Point.construct (h : Point R sp m rs g off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .construct sp g' tmp (sp + c) back u ∧ True))
    (temps : Changes rs t.mem tmp) (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Stage R sp m rs c g' [] back v → Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.serve w.env w.own run temps even
    (fun u call _ => w.receiver call) (fun u call _ => w.pair call)
    (fun u v call _ _ effect pt => ?_)
  have data : Buffered v.mem (u.regs 10) [] := effect
  rw [call.obj] at data
  exact next v ⟨pt, data⟩

/-- memcpy copies its source to the destination and changes nothing else
but the stack below the frame. -/
theorem Point.copy (h : Point R sp m rs g off t) (env : Env R p sp m)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) (scratch : (sp + below.1, below.2) ∈ rs)
    (run : CheckedArrives p t (fun u => Call R .copy sp g' tmp dst back u ∧
      u.regs 11 = src ∧ u.regs 12 = len))
    (temps : Changes rs t.mem tmp) (out : (dst, len.toNat) ∈ rs)
    (read : Span p.readable src len.toNat) (apart : DisjointRead dst len.toNat src len.toNat)
    (low : DisjointRead (sp + below.1) 4096 src len.toNat)
    (low' : DisjointRead (sp + below.1) 4096 dst len.toNat) (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Point R sp m rs g' back v → argument v.mem dst len = argument tmp src len →
      Changes [(sp + below.1, below.2), (dst, len.toNat)] tmp v.mem →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have ranges {u : State} (call : Call R .copy sp g' tmp dst back u) (more : u.regs 12 = len) :
      Service.writes u .copy = [(sp + below.1, below.2), (dst, len.toNat)] := by
    change [(u.regs 2 - 4096, 4096), (u.regs 10, (u.regs 12).toNat)] = _
    rw [call.top, below_eq, call.obj, more]
    rfl
  refine h.serve env own run temps even (fun u call more => ?_) (fun u call more => ?_)
    (fun u v call more delta effect pt => ?_)
  · change Span _ _ _ ∧ CoreSha.Below _ _ _ ∧ CoreSha.Source _ _ _ _ _
    unfold CoreSha.Source
    rw [more.1, more.2, call.obj]
    exact ⟨own _ out, below_gap call low', read, apart, below_gap call low⟩
  · rw [ranges call more.2]
    simpa using ⟨scratch, out⟩
  · rw [ranges call more.2, call.mem] at delta
    have same := effect.1
    rw [more.1, more.2, call.obj, call.mem] at same
    exact next v pt same delta

end BtcLean.Impl.ISA.RV64.Hasher
