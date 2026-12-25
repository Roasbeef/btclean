import BtcLean.Impl.ISA.Core.Bip143.OutputRow
import BtcLean.Impl.ISA.X86.HasherCall
import BtcLean.Impl.ISA.X86.HasherPoint
import BtcLean.Impl.ISA.X86.HasherWriter
import BtcLean.Impl.ISA.X86.WitnessHashStage

/-!
  # Calls to the hash services from an x86-64 hashing routine

  A stage records the live registers, the bound on every write so far and
  the message in the hash context. A checked block leads to a call and
  the contract leads back to the next stage.

  Checked claims:
  * Each reached call satisfies the shared entry conditions.
  * A Write appends the bytes that it reads from its source.
  * The output serializer appends the encoding of its output.
  * Finalize stores the SHA-256 digest of the message.
  * The next stage starts at the pushed return address. The call changes
    only the ranges of its service and the stack below the frame.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open CoreSha (Service library)
open Core.Sha (Buffered)
open Core.Bip143 (OutputRow outputBytes scriptLength scriptData)
open Eval.WitnessHash (below below_eq link_eq linkIn saved)
open StackBlock (spots)
open ShaReply (argument)

set_option maxRecDepth 65536

variable {R : Routine} {p : Permissions} {sp fs c obj off back src len dst : Word}
  {m tmp : Memory} {rs ts : List (Word × Nat)} {g g' : Nat → Word} {bytes input : List UInt8}
  {s t u : State} {k : Service} {post : State → Prop}

/-- The ranges that one call changes, including its return link. -/
def spent (sp c : Word) : List (Word × Nat) := [(sp + below.1, below.2), (sp + c, 104)]

/-- A checked block to a service entry, followed by any reply, reaches
the return point with the same bound on changed bytes. -/
theorem Point.serve {extra : State → Prop} (h : Point R sp fs m rs g off t)
    (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R k sp fs g' tmp (sp + c) back u ∧ extra u))
    (temps : Changes rs t.mem tmp) (user : (R.base + back).toNat < 2 ^ 47)
    (needs : ∀ u, Call R k sp fs g' tmp (sp + c) back u → extra u → k.needs p u)
    (writes : ∀ u, Call R k sp fs g' tmp (sp + c) back u → extra u →
      ∀ r ∈ k.writes u, r ∈ rs ∨ r = (sp + below.1, 4096))
    (next : ∀ u v, Call R k sp fs g' tmp (sp + c) back u → extra u →
      Changes (k.writes u) u.mem v.mem → k.effect u v → Point R sp fs m rs g' back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  obtain ⟨_, u, path, call, more⟩ := run
  have pushed : Changes rs tmp u.mem := call.mem ▸ linkIn sp _ tmp w.low
  have change := (h.mem.trans temps).trans pushed
  have code := w.env.after change w.own
  have link : readLE u.mem (u.regs 4) 8 = R.base + back := by
    rw [call.top, call.mem, Scan.read_eight]
  have align : (sp - 8).toNat % 16 = 8 := by
    have := w.env.aligned
    rw [BitVec.toNat_sub]
    change (2 ^ 64 - 8 + sp.toNat) % 2 ^ 64 % 16 = 8
    omega
  have low : (below.1 - below.1).toNat + 4096 ≤ R.size := (by decide : _ ≤ 4104).trans R.room
  have entry : CoreSha.Entry p u k := by
    refine ⟨call.pc, code.services k, by rw [call.top]; exact align, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, by rw [link]; exact user⟩
      rw [call.top]
      exact link_eq sp ▸ w.env.load 18446744073709551608#64 8 R.room
    · exact path.direction.trans h.direction
    · rw [call.top, below_eq]
      exact ⟨w.env.load below.1 4096 low, w.env.store below.1 4096 low⟩
    · unfold CoreSha.Below
      rw [call.top, below_eq, call.obj]
      exact ⟨w.env.load c 104 w.fits, w.env.store c 104 w.fits, w.apart⟩
  have ready : (library p).ready u := ⟨k, entry, needs u call more⟩
  refine .code path (.call ready (CoreSha.library_replies ready) fun v reply => ?_)
  obtain ⟨ret, all⟩ := reply
  obtain ⟨delta, effect⟩ := all k call.pc
  refine next u v call more delta effect
    ⟨ret.pc.trans link, ?_, fun j mem => (ret.kept j mem).trans (call.kept j mem),
      ret.tls.trans call.tls, ret.direction, change.trans ?_⟩
  · rw [ret.top, call.top, BitVec.sub_add_cancel]
  · intro x gap
    refine delta x fun r mem => ?_
    rcases writes u call more r mem with inside | rfl
    · exact gap r inside
    · exact (by decide : 4096 ≤ 4104).trans (gap _ w.low)

/-- The two ranges changed by every service except Finalize. -/
theorem writes_in (call : Call R k sp fs g' tmp (sp + c) back u) (kind : k ≠ .finalize)
    (own : (sp + c, 104) ∈ rs) : ∀ r ∈ k.writes u, r ∈ rs ∨ r = (sp + below.1, 4096) := by
  have two : k.writes u = [(u.regs 4 - 4096, 4096), (u.regs 7, 104)] := by
    cases k <;> first | rfl | exact absurd rfl kind
  rw [two, call.top, below_eq, call.obj]
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inr rfl
  · exact .inl own

/-- One call changes only the stack below the frame and the context. -/
theorem spent_changes {v : State} (call : Call R k sp fs g' tmp (sp + c) back u)
    (kind : k ≠ .finalize) (delta : Changes (k.writes u) u.mem v.mem) :
    Changes (spent sp c) tmp v.mem := by
  have pushed : Changes (spent sp c) tmp u.mem := call.mem ▸ linkIn sp _ tmp (by simp [spent])
  refine pushed.trans fun x away => delta x fun r mem => ?_
  rcases writes_in (rs := spent sp c) call kind (by simp [spent]) r mem with inside | rfl
  · exact away r inside
  · exact (by decide : 4096 ≤ 4104).trans (away (sp + below.1, below.2) (by simp [spent]))

/-- The routine at a fixed offset with a message in its context. -/
structure Stage (R : Routine) (sp fs : Word) (m : Memory) (rs : List (Word × Nat)) (c : Word)
    (g : Nat → Word) (bytes : List UInt8) (off : Word) (t : State) : Prop
    extends Point R sp fs m rs g off t where
  /-- The context represents the bytes written so far. -/
  data : Buffered t.mem (sp + c) bytes

/-- The stack range below the frame. -/
theorem below_gap (call : Call R k sp fs g' tmp obj back u) {a : Word} {n : Nat}
    (gap : DisjointRead (sp + below.1) 4104 a n) : CoreSha.Below u a n := by
  unfold CoreSha.Below
  rwa [call.top, below_eq]

/-- Pushing the link preserves every source outside the call stack. -/
private theorem pushed_argument (call : Call R k sp fs g' tmp obj back u)
    (gap : DisjointRead (sp + below.1) 4104 src len.toNat) :
    argument u.mem src len = argument tmp src len := by
  rw [call.mem]
  exact Changes.argument (rs := [(sp + below.1, below.2)]) (linkIn sp _ tmp (by simp))
    (Clear.single gap)

/-- Pushing the link preserves the context. -/
theorem Writer.entry (w : Writer R p sp c m rs) (call : Call R k sp fs g' tmp (sp + c) back u)
    (data : Buffered tmp (sp + c) bytes) : Buffered u.mem (u.regs 7) bytes := by
  rw [call.mem, call.obj]
  exact data.changes
    (linkIn (rs := [(sp + below.1, below.2)]) sp _ tmp (by simp)) (Clear.single w.apart)

/-- The context keeps its message up to the service entry. -/
theorem Stage.entry (h : Stage R sp fs m rs c g bytes off t) (w : Writer R p sp c m rs)
    (call : Call R k sp fs g' tmp (sp + c) back u) (temps : Changes ts t.mem tmp)
    (gap : Clear ts (sp + c) 104) : Buffered u.mem (u.regs 7) bytes :=
  w.entry call (h.data.changes temps gap)

/-- A call to Write appends the bytes read from its source. The context
may be prepared by the block before the call. -/
theorem Point.write (h : Point R sp fs m rs g off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .write sp fs g' tmp (sp + c) back u ∧
      u.regs 6 = src ∧ u.regs 2 = len))
    (temps : Changes rs t.mem tmp) (data : Buffered tmp (sp + c) bytes)
    (arg : argument tmp src len = input) (read : UserSpan p.readable src len.toNat)
    (apart : DisjointRead (sp + c) 104 src len.toNat)
    (low : DisjointRead (sp + below.1) 4104 src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64) (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage R sp fs m rs c g' (bytes ++ input) back v →
      Changes (spent sp c) tmp v.mem → Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.serve w run temps user
    (fun u call more => ?_) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call more delta effect pt => ?_)
  · change CoreSha.Source p u (u.regs 6) (u.regs 2).toNat
    rw [more.1, more.2]
    exact ⟨read, by rw [call.obj]; exact apart, below_gap call low⟩
  · obtain ⟨grow, -⟩ := effect
    rw [more.1, more.2, pushed_argument call low, arg] at grow
    have := grow bytes (w.entry call data) fits
    rw [call.obj] at this
    exact next v ⟨pt, this⟩ (spent_changes call (by decide) delta)

/-- A call to Write appends the bytes read from its source. -/
theorem Stage.write (h : Stage R sp fs m rs c g bytes off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .write sp fs g' tmp (sp + c) back u ∧
      u.regs 6 = src ∧ u.regs 2 = len))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts (sp + c) 104)
    (arg : argument tmp src len = input) (read : UserSpan p.readable src len.toNat)
    (apart : DisjointRead (sp + c) 104 src len.toNat)
    (low : DisjointRead (sp + below.1) 4104 src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64) (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage R sp fs m rs c g' (bytes ++ input) back v →
      Changes (spent sp c) tmp v.mem → Served p (library p) post v) :
    Served p (library p) post t :=
  h.toPoint.write w run (temps.mono sub) (h.data.changes temps gap) arg read apart low fits user
    next

/-- A call to the output serializer appends the encoded output. -/
theorem Stage.output {row data : Word} {out : TxOut} {os : List (Word × Nat)}
    (h : Stage R sp fs m (spots sp os) c g bytes off t) (w : Writer R p sp c m (spots sp os))
    (fit : Within R os)
    (run : CheckedArrives p t (fun u => Call R .output sp fs g' t.mem (sp + c) back u ∧
      u.regs 6 = readLE t.mem row 8 ∧ u.regs 2 = row + 8#64))
    (rec : OutputRow (user p) R.zone sp m row data out)
    (fits : bytes.length + (Codec.encode out).length < 2 ^ 64)
    (canonical : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage R sp fs m (spots sp os) c g' (bytes ++ Codec.encode out) back v →
      Changes (spent sp c) t.mem v.mem → Served p (library p) post v) :
    Served p (library p) post t := by
  have entry {u : State} (call : Call R .output sp fs g' t.mem (sp + c) back u) :
      OutputRow (user p) R.zone sp u.mem row data out :=
    rec.after (h.mem.trans (call.mem ▸ linkIn sp _ t.mem w.low)) fit
  have clear {a : Word} {n : Nat} (f : Foreign R p sp a n) := f.2.clear fit
  refine h.toPoint.serve w run Changes.refl canonical
    (fun u call more => ?_) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call more delta effect pt => ?_)
  · have size := (entry call).decode
    change CoreSha.Source p u (u.regs 2) 32 ∧
      CoreSha.Source p u (scriptData u.mem (u.regs 2)) (scriptLength u.mem (u.regs 2))
    rw [more.2, size.1, size.2]
    have script := rec.record.field 8 32 (by decide)
    unfold CoreSha.Source
    rw [call.obj]
    exact ⟨⟨script.1, clear script (sp + c, 104) w.obj,
        below_gap call (clear script (sp + below.1, below.2) w.low)⟩,
      ⟨rec.payload.1, clear rec.payload (sp + c, 104) w.obj,
        below_gap call (clear rec.payload (sp + below.1, below.2) w.low)⟩⟩
  · have grow : Core.Sha.Absorbed u.mem v.mem (u.regs 7)
        (outputBytes u.mem (u.regs 6) (u.regs 2)) := effect
    have same : readLE t.mem row 8 = readLE u.mem row 8 :=
      ((rec.record.head 8 (by decide)).keep h.mem fit).trans
        (rec.value.trans (entry call).value.symm)
    rw [more.1, more.2, same, (entry call).encode] at grow
    have := grow bytes (h.entry w call (ts := []) Changes.refl (by simp [Clear])) fits
    rw [call.obj] at this
    exact next v ⟨pt, this⟩ (spent_changes call (by decide) delta)

/-- Finalize stores the SHA-256 digest of the message at its destination. -/
theorem Stage.finalize (h : Stage R sp fs m rs c g bytes off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .finalize sp fs g' tmp (sp + c) back u ∧
      u.regs 6 = dst))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts (sp + c) 104)
    (out : (dst, 32) ∈ rs) (apart : DisjointRead (sp + c) 104 dst 32)
    (low : DisjointRead (sp + below.1) 4104 dst 32) (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Point R sp fs m rs g' back v → argument v.mem dst 32 = Sha256.sha256 bytes →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w run (temps.mono sub) user
    (fun u call more => ?_) (fun u call more => ?_) (fun u v call more _ effect pt => ?_)
  · change UserSpan p.writable (u.regs 6) 32 ∧ DisjointRead (u.regs 7) 104 (u.regs 6) 32 ∧
      CoreSha.Below u (u.regs 6) 32
    rw [more, call.obj]
    exact ⟨w.own _ out, apart, below_gap call low⟩
  · intro r mem
    change r ∈ [(u.regs 4 - 4096, 4096), (u.regs 7, 104), (u.regs 6, 32)] at mem
    rw [call.top, below_eq, call.obj, more] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inr rfl
    · exact .inl w.obj
    · exact .inl out
  · have digest := effect bytes (h.entry w call temps gap)
    rw [more] at digest
    exact next v pt digest

/-- The constructor installs an empty message. -/
theorem Point.construct (h : Point R sp fs m rs g off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .construct sp fs g' tmp (sp + c) back u ∧ True))
    (temps : Changes rs t.mem tmp) (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage R sp fs m rs c g' [] back v → Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.serve w run temps user
    (fun _ _ _ => trivial) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call _ _ effect pt => ?_)
  have data : Buffered v.mem (u.regs 7) [] := effect
  rw [call.obj] at data
  exact next v ⟨pt, data⟩

end BtcLean.Impl.ISA.X86.Hasher
