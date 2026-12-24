import BtcLean.Impl.ISA.X86.WitnessHashFrame

/-!
  # Calls to the hash services from x86-64 SignatureHash

  Between calls the routine holds its context, script and transaction
  pointers in callee-saved registers. A stage records them, the bound
  on every write so far and the message in the hash context. A checked
  block leads to a call and the contract leads back to the next stage.

  Checked claims:
  * Each reached call satisfies the shared entry conditions.
  * A Write appends the bytes that it reads from its source.
  * A CompactSize call appends the encoded count.
  * The next stage starts at the pushed return address.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

/-- The registers that every service returns unchanged. -/
def saved : List Nat := [3, 5, 12, 13, 14, 15]

/-- The routine's control state at a fixed offset, with a bound on all
bytes changed since the memory `m`. -/
structure Point (sp fs : Word) (m : Memory) (rs : List (Word × Nat)) (g : Nat → Word)
    (off : Word) (t : State) : Prop where
  /-- The program counter in SignatureHash. -/
  pc : t.pc = here + off
  /-- The stack pointer is at the bottom of the frame. -/
  top : t.regs 4 = sp
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, t.regs j = g j
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- Only the listed ranges have changed. -/
  mem : Changes rs m t.mem

/-- The state at a service entry. The memory is `tmp` with the return
link pushed on top. -/
structure Call (k : Service) (sp fs : Word) (g : Nat → Word) (tmp : Memory) (obj back : Word)
    (u : State) : Prop where
  /-- The linked entry of the service. -/
  pc : u.pc = k.base
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The only further write is the return link. -/
  mem : u.mem = storeLE 8 tmp (sp - 8) (here + back)
  /-- The stack pointer addresses the link. -/
  top : u.regs 4 = sp - 8
  /-- RDI is the receiver. -/
  obj : u.regs 7 = obj
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, u.regs j = g j

variable {p : Permissions} {sp fs ctx off back src len : Word} {m tmp : Memory}
  {rs : List (Word × Nat)} {g g' : Nat → Word} {bytes input : List UInt8} {s t u : State}
  {k : Service} {post : State → Prop} {extra : State → Prop}

/-- Four KiB under the pushed link is the lowest part of the block. -/
theorem below_eq (sp : Word) : sp - 8 - 4096 = sp + below.1 := by
  rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- The hash receiver is usable by a service called from this frame. -/
structure Receiver (p : Permissions) (sp ctx : Word) : Prop where
  /-- The receiver is readable. -/
  read : UserSpan p.readable ctx 104
  /-- The receiver is writable. -/
  write : UserSpan p.writable ctx 104
  /-- The receiver is apart from the stack used by calls. -/
  apart : DisjointRead (sp + below.1) 4104 ctx 104

/-- The pushed return link lies in the stack range below the frame. -/
theorem linkIn (sp v : Word) (m : Memory) (low : (sp + below.1, below.2) ∈ rs) :
    Changes rs m (storeLE 8 m (sp - 8) v) := by
  refine Changes.store (off := 4096) low (by decide) ?_ m v
  rw [link_eq, BitVec.add_assoc]
  exact congrArg (sp + ·) (by decide)

/-- A checked block to a service entry, followed by any reply, reaches
the return point with the same bound on changed bytes. -/
theorem Point.serve (h : Point sp fs m rs g off t) (env : Env p sp m)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2)
    (low : (sp + below.1, below.2) ∈ rs)
    (run : CheckedArrives p t (fun u => Call k sp fs g' tmp ctx back u ∧ extra u))
    (temps : Changes rs t.mem tmp) (obj : Receiver p sp ctx)
    (user : (here + back).toNat < 2 ^ 47)
    (needs : ∀ u, Call k sp fs g' tmp ctx back u → extra u → k.needs p u)
    (writes : ∀ u, Call k sp fs g' tmp ctx back u → extra u → ∀ r ∈ k.writes u, r ∈ rs ∨
      r = (sp + below.1, 4096))
    (next : ∀ u v, Call k sp fs g' tmp ctx back u → extra u → Changes (k.writes u) u.mem v.mem →
      k.effect u v → Point sp fs m rs g' back v → Served p (library p) post v) :
    Served p (library p) post t := by
  obtain ⟨_, u, path, call, more⟩ := run
  have pushed : Changes rs tmp u.mem := call.mem ▸ linkIn sp _ tmp low
  have change := (h.mem.trans temps).trans pushed
  have code := env.after change own
  have link : readLE u.mem (u.regs 4) 8 = here + back := by
    rw [call.top, call.mem, Scan.read_eight]
  have align : (sp - 8).toNat % 16 = 8 := by
    have := env.aligned
    rw [BitVec.toNat_sub]
    change (2 ^ 64 - 8 + sp.toNat) % 2 ^ 64 % 16 = 8
    omega
  have entry : CoreSha.Entry p u k := by
    refine ⟨call.pc, code.services k, by rw [call.top]; exact align, ?_, ?_, ?_, ?_⟩
    · exact ⟨by rw [call.top]; exact link_eq sp ▸ env.load 18446744073709551608#64 8 (by decide),
        by rw [link]; exact user⟩
    · exact path.direction.trans h.direction
    · rw [call.top, below_eq]
      exact ⟨env.load below.1 4096 (by decide), env.store below.1 4096 (by decide)⟩
    · unfold CoreSha.Below
      rw [call.top, below_eq, call.obj]
      exact ⟨obj.read, obj.write, obj.apart⟩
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
    · exact (by decide : 4096 ≤ 4104).trans (gap _ low)

/-- The two ranges changed by every service except Finalize. -/
theorem writes_in (call : Call k sp fs g' tmp ctx back u) (kind : k ≠ .finalize)
    (own : (ctx, 104) ∈ rs) :
    ∀ r ∈ k.writes u, r ∈ rs ∨ r = (sp + below.1, 4096) := by
  have two : k.writes u = [(u.regs 4 - 4096, 4096), (u.regs 7, 104)] := by
    cases k <;> first | rfl | exact absurd rfl kind
  rw [two, call.top, below_eq, call.obj]
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inr rfl
  · exact .inl own

/-- A message in the receiver survives changes elsewhere. -/
theorem buffered_after {heap : Memory} {qs : List (Word × Nat)} (h : Buffered m ctx bytes)
    (keep : Changes qs m heap) (gap : Clear qs ctx 104) : Buffered heap ctx bytes := by
  refine ⟨?_, (keep.read (gap.field 96 8 (by decide))).trans h.count, h.fits, ?_⟩
  · rw [← h.state]
    unfold Core.Sha.chaining
    congr 1
    funext i
    rw [keep.read (gap.field (4 * i.val) 4 (by omega))]
  intro i hi
  have fit : 32 + (Core.Sha.pending bytes).length ≤ 104 := by
    rw [Core.Sha.pending_length]
    omega
  exact (keep.byte (gap.field 32 _ fit) hi).trans (h.buffer i hi)

/-- The routine at a fixed offset with a message in its context. -/
structure Stage (sp fs : Word) (m : Memory) (rs : List (Word × Nat)) (ctx : Word)
    (g : Nat → Word) (bytes : List UInt8) (off : Word) (t : State) : Prop
    extends Point sp fs m rs g off t where
  /-- The context represents the bytes written so far. -/
  data : Buffered t.mem ctx bytes

/-- The static facts shared by all writes to one context. -/
structure Writer (p : Permissions) (sp ctx : Word) (m : Memory) (rs : List (Word × Nat)) :
    Prop where
  /-- The mapped code and stack block. -/
  env : Env p sp m
  /-- All changed ranges are writable. -/
  own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2
  /-- The stack below the frame may change. -/
  low : (sp + below.1, below.2) ∈ rs
  /-- The context may change. -/
  obj : (ctx, 104) ∈ rs
  /-- The context can be passed to a service. -/
  usable : Receiver p sp ctx

/-- The stack range below the frame. -/
theorem below_gap (call : Call k sp fs g' tmp ctx back u) {a : Word} {n : Nat}
    (gap : DisjointRead (sp + below.1) 4104 a n) : CoreSha.Below u a n := by
  unfold CoreSha.Below
  rwa [call.top, below_eq]

/-- Pushing the link preserves every source outside the call stack. -/
private theorem pushed_argument (call : Call k sp fs g' tmp ctx back u)
    (gap : DisjointRead (sp + below.1) 4104 src len.toNat) :
    ShaReply.argument u.mem src len = ShaReply.argument tmp src len := by
  rw [call.mem]
  exact Changes.argument (rs := [(sp + below.1, below.2)]) (linkIn sp _ tmp (by simp))
    (Clear.single gap)

/-- The context keeps its message up to the service entry. -/
theorem entry_data (h : Stage sp fs m rs ctx g bytes off t)
    (w : Writer p sp ctx m rs) (call : Call k sp fs g' tmp ctx back u)
    {ts : List (Word × Nat)} (temps : Changes ts t.mem tmp) (gap : Clear ts ctx 104) :
    Buffered u.mem (u.regs 7) bytes := by
  rw [call.mem, call.obj]
  exact buffered_after (buffered_after h.data temps gap)
    (linkIn (rs := [(sp + below.1, below.2)]) sp _ tmp (by simp))
    (Clear.single w.usable.apart)

/-- A call to Write appends the bytes read from its source. -/
theorem Stage.write (h : Stage sp fs m rs ctx g bytes off t) (w : Writer p sp ctx m rs)
    (run : CheckedArrives p t (fun u => Call .write sp fs g' tmp ctx back u ∧
      u.regs 6 = src ∧ u.regs 2 = len))
    {ts : List (Word × Nat)} (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs)
    (gap : Clear ts ctx 104)
    (arg : ShaReply.argument tmp src len = input)
    (read : UserSpan p.readable src len.toNat)
    (apart : DisjointRead ctx 104 src len.toNat)
    (low : DisjointRead (sp + below.1) 4104 src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage sp fs m rs ctx g' (bytes ++ input) back v → v.regs 0 = ctx →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w.env w.own w.low run (temps.mono sub) w.usable user
    (fun u call more => ?_) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call more _ effect pt => ?_)
  · change CoreSha.Source p u (u.regs 6) (u.regs 2).toNat
    rw [more.1, more.2]
    exact ⟨read, by rw [call.obj]; exact apart, below_gap call low⟩
  · obtain ⟨grow, result⟩ := effect
    rw [more.1, more.2, pushed_argument call low, arg] at grow
    have := grow bytes (entry_data h w call temps gap) fits
    rw [call.obj] at this result
    exact next v ⟨pt, this⟩ result

/-- A call to the CompactSize writer appends the encoded count. -/
theorem Stage.count (h : Stage sp fs m rs ctx g bytes off t) (w : Writer p sp ctx m rs)
    (run : CheckedArrives p t (fun u => Call .count sp fs g' tmp ctx back u ∧
      u.regs 6 = src))
    {ts : List (Word × Nat)} (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs)
    (gap : Clear ts ctx 104)
    (arg : CompactSize.encode (UInt64.ofBitVec src) = input)
    (fits : bytes.length + input.length < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage sp fs m rs ctx g' (bytes ++ input) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w.env w.own w.low run (temps.mono sub) w.usable user
    (fun _ _ _ => trivial) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call more _ effect pt => ?_)
  have grow := effect
  simp only [Service.effect] at grow
  rw [more, arg] at grow
  have := grow bytes (entry_data h w call temps gap) fits
  rw [call.obj] at this
  exact next v ⟨pt, this⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
