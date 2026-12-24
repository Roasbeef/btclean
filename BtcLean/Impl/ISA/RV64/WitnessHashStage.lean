import BtcLean.Impl.ISA.RV64.WitnessHashWriter

/-!
  # Calls to the services from RV64 SignatureHash

  Between calls the routine holds its context, script and transaction
  pointers in callee-saved registers. A stage records them, the bound
  on every write so far and the message in the hash context. A checked
  block leads to a call and the contract leads back to the next stage.

  Checked claims:
  * Each reached call satisfies the shared entry conditions.
  * A Write appends the bytes that it reads from its source.
  * A CompactSize call appends the encoded count.
  * Finalize stores the SHA-256 digest of the message.
  * memcpy gives its destination the bytes of its source.
  * The next stage starts at the return address.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

open BtcLean.Serialize
open Core.Sha (Buffered)
open ShaReply (argument)

variable {p : Permissions} {sp c obj off back src len dst : Word} {m tmp : Memory}
  {rs ts : List (Word × Nat)} {g g' : Nat → Word} {bytes input : List UInt8} {s t u : State}
  {k : Service} {post extra : State → Prop}

/-- A checked block to a service entry, followed by any reply, reaches
the return point with the same bound on changed bytes. -/
theorem Point.serve (h : Point sp m rs g off t) (env : Env p sp m)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2)
    (run : CheckedArrives p t (fun u => Call k sp g' tmp obj back u ∧ extra u))
    (temps : Changes rs t.mem tmp) (even : (here + back).toNat % 2 = 0)
    (needs : ∀ u, Call k sp g' tmp obj back u → extra u → k.needs p u)
    (writes : ∀ u, Call k sp g' tmp obj back u → extra u → ∀ r ∈ k.writes u, r ∈ rs)
    (next : ∀ u v, Call k sp g' tmp obj back u → extra u →
      Changes (k.writes u) u.mem v.mem → k.effect u v → Point sp m rs g' back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  obtain ⟨u, path, call, more⟩ := run
  have change : Changes rs m u.mem := call.mem ▸ h.mem.trans temps
  have code := env.after change own
  have entry : CoreSha.Entry p u k := by
    refine ⟨call.pc, code.services k, by rw [call.top]; exact env.aligned,
      by rw [call.link]; exact even, ?_⟩
    rw [call.top, below_eq]
    exact ⟨env.load below.1 4096 (by decide), env.store below.1 4096 (by decide)⟩
  have ready : (library p).ready u := ⟨k, entry, needs u call more⟩
  refine .code path (.call ready (CoreSha.library_replies ready) fun v reply => ?_)
  obtain ⟨ret, all⟩ := reply
  obtain ⟨delta, effect⟩ := all k call.pc
  exact next u v call more delta effect ⟨ret.pc.trans call.link, ret.top.trans call.top,
    fun j mem => (ret.kept j mem).trans (call.kept j mem),
    change.trans (delta.mono (writes u call more))⟩

/-- The context is a receiver for every hash service. -/
theorem Writer.receiver (w : Writer p sp c m rs) (call : Call k sp g' tmp (sp + c) back u) :
    CoreSha.Receiver p u := by
  unfold CoreSha.Receiver CoreSha.Below
  rw [call.obj, call.top, below_eq]
  exact ⟨(w.env.get w.slot).1, w.env.load c 104 w.fits, w.env.store c 104 w.fits, w.apart⟩

/-- The two ranges changed by the services that write a receiver. -/
theorem Writer.pair (w : Writer p sp c m rs) (call : Call k sp g' tmp (sp + c) back u) :
    ∀ r ∈ [(u.regs 2 - 4096, 4096), (u.regs 10, 104)], r ∈ rs := by
  rw [call.top, below_eq, call.obj]
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact w.low
  · exact w.obj

/-- The stack range below the frame. -/
theorem below_gap (call : Call k sp g' tmp obj back u) {a : Word} {n : Nat}
    (gap : DisjointRead (sp + below.1) 4096 a n) : CoreSha.Below u a n := by
  unfold CoreSha.Below
  rwa [call.top, below_eq]

/-- The routine at a fixed offset with a message in its context. -/
structure Stage (sp : Word) (m : Memory) (rs : List (Word × Nat)) (c : Word)
    (g : Nat → Word) (bytes : List UInt8) (off : Word) (t : State) : Prop
    extends Point sp m rs g off t where
  /-- The context represents the bytes written so far. -/
  data : Buffered t.mem (sp + c) bytes

/-- The context keeps its message up to the service entry. -/
theorem Stage.entry (h : Stage sp m rs c g bytes off t) (call : Call k sp g' tmp (sp + c) back u)
    (temps : Changes ts t.mem tmp) (gap : Clear ts (sp + c) 104) :
    Buffered u.mem (u.regs 10) bytes := by
  rw [call.mem, call.obj]
  exact h.data.changes temps gap

/-- A call to Write appends the bytes read from its source. -/
theorem Stage.write (h : Stage sp m rs c g bytes off t) (w : Writer p sp c m rs)
    (run : CheckedArrives p t (fun u => Call .write sp g' tmp (sp + c) back u ∧
      u.regs 11 = src ∧ u.regs 12 = len))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts (sp + c) 104)
    (arg : argument tmp src len = input) (read : Span p.readable src len.toNat)
    (apart : DisjointRead (sp + c) 104 src len.toNat)
    (low : DisjointRead (sp + below.1) 4096 src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64) (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Stage sp m rs c g' (bytes ++ input) back v → v.regs 10 = sp + c →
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

/-- A call to the CompactSize writer appends the encoded count. -/
theorem Stage.count (h : Stage sp m rs c g bytes off t) (w : Writer p sp c m rs)
    (run : CheckedArrives p t (fun u => Call .count sp g' tmp (sp + c) back u ∧
      u.regs 11 = src))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts (sp + c) 104)
    (arg : CompactSize.encode (UInt64.ofBitVec src) = input)
    (fits : bytes.length + input.length < 2 ^ 64) (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Stage sp m rs c g' (bytes ++ input) back v → Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w.env w.own run (temps.mono sub) even
    (fun u call _ => w.receiver call) (fun u call _ => w.pair call)
    (fun u v call more _ effect pt => ?_)
  have grow := effect
  simp only [Service.effect] at grow
  rw [more, arg] at grow
  have := grow bytes (h.entry call temps gap) fits
  rw [call.obj] at this
  exact next v ⟨pt, this⟩

/-- Finalize stores the SHA-256 digest of the message at its destination. -/
theorem Stage.finalize (h : Stage sp m rs c g bytes off t) (w : Writer p sp c m rs)
    (run : CheckedArrives p t (fun u => Call .finalize sp g' tmp (sp + c) back u ∧
      u.regs 11 = dst))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts (sp + c) 104)
    (out : (dst, 32) ∈ rs) (apart : DisjointRead (sp + c) 104 dst 32)
    (low : DisjointRead (sp + below.1) 4096 dst 32) (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Point sp m rs g' back v → argument v.mem dst 32 = Sha256.sha256 bytes →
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

/-- Reset installs an empty message and returns its receiver. -/
theorem Point.reset (h : Point sp m rs g off t) (w : Writer p sp c m rs)
    (run : CheckedArrives p t (fun u => Call .reset sp g' t.mem (sp + c) back u ∧ True))
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Stage sp m rs c g' [] back v → v.regs 10 = sp + c →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.serve w.env w.own run Changes.refl even
    (fun u call _ => w.receiver call) (fun u call _ => w.pair call)
    (fun u v call _ _ effect pt => ?_)
  obtain ⟨data, result⟩ := effect
  rw [call.obj] at data result
  exact next v ⟨pt, data⟩ result

/-- The constructor installs an empty message. -/
theorem Point.construct (h : Point sp m rs g off t) (w : Writer p sp c m rs)
    (run : CheckedArrives p t (fun u => Call .construct sp g' tmp (sp + c) back u ∧ True))
    (temps : Changes rs t.mem tmp) (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Stage sp m rs c g' [] back v → Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.serve w.env w.own run temps even
    (fun u call _ => w.receiver call) (fun u call _ => w.pair call)
    (fun u v call _ _ effect pt => ?_)
  have data : Buffered v.mem (u.regs 10) [] := effect
  rw [call.obj] at data
  exact next v ⟨pt, data⟩

/-- memcpy copies its source to the destination and changes nothing else
but the stack below the frame. -/
theorem Point.copy (h : Point sp m rs g off t) (env : Env p sp m)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) (scratch : (sp + below.1, below.2) ∈ rs)
    (run : CheckedArrives p t (fun u => Call .copy sp g' tmp dst back u ∧
      u.regs 11 = src ∧ u.regs 12 = len))
    (temps : Changes rs t.mem tmp) (out : (dst, len.toNat) ∈ rs)
    (read : Span p.readable src len.toNat) (apart : DisjointRead dst len.toNat src len.toNat)
    (low : DisjointRead (sp + below.1) 4096 src len.toNat)
    (low' : DisjointRead (sp + below.1) 4096 dst len.toNat) (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Point sp m rs g' back v → argument v.mem dst len = argument tmp src len →
      Changes [(sp + below.1, below.2), (dst, len.toNat)] tmp v.mem →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have ranges {u : State} (call : Call .copy sp g' tmp dst back u) (more : u.regs 12 = len) :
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

/-- memset changes only the destination and the stack below the frame. -/
theorem Point.fill (h : Point sp m rs g off t) (env : Env p sp m)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) (scratch : (sp + below.1, below.2) ∈ rs)
    (run : CheckedArrives p t (fun u => Call .fill sp g' tmp dst back u ∧ u.regs 12 = len))
    (temps : Changes rs t.mem tmp) (out : (dst, len.toNat) ∈ rs)
    (low : DisjointRead (sp + below.1) 4096 dst len.toNat) (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Point sp m rs g' back v →
      Changes [(sp + below.1, below.2), (dst, len.toNat)] tmp v.mem →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have ranges {u : State} (call : Call .fill sp g' tmp dst back u) (more : u.regs 12 = len) :
      Service.writes u .fill = [(sp + below.1, below.2), (dst, len.toNat)] := by
    change [(u.regs 2 - 4096, 4096), (u.regs 10, (u.regs 12).toNat)] = _
    rw [call.top, below_eq, call.obj, more]
    rfl
  refine h.serve env own run temps even (fun u call more => ?_) (fun u call more => ?_)
    (fun u v call more delta _ pt => ?_)
  · change Span _ _ _ ∧ CoreSha.Below _ _ _
    rw [more, call.obj]
    exact ⟨own _ out, below_gap call low⟩
  · rw [ranges call more]
    simpa using ⟨scratch, out⟩
  · rw [ranges call more, call.mem] at delta
    exact next v pt delta

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
