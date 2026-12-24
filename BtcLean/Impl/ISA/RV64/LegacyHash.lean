import BtcLean.Impl.ISA.RV64.ExecuteSigningClosure
import BtcLean.Impl.ISA.RV64.ExecuteSigningDriver
import BtcLean.Impl.ISA.RV64.LegacyReturn
import BtcLean.Impl.ISA.RV64.LegacyWork

/-!
  # The hash call inside RV64 calcSignatureHash

  Checked claims:
  * The allocation of the result and the closure leave the edited copy in
    place.
  * The state at the hash call satisfies its entry condition.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s t : State}
  {tx : TxBody}

/-- The copy stays in place when no held byte changes. -/
theorem Work.after (work : Work p H S c tx m) (same : ∀ x, Held p H S c m x → heap x = m x)
    (grown : ∀ x, H.live m x → H.live heap x) : Work p H S c tx heap := by
  have still {x : Word} (h : Held p H S c m x) : Held p H S c heap x :=
    ⟨h.read, ⟨grown x h.safe.live, h.safe.user, h.safe.high⟩, h.away, h.apart⟩
  exact ⟨(work.spans.body same).trans work.body,
    spans_mono (fun _ => still) (work.spans.kept same), aligned_after same work.spans work.lined⟩

/-- The state before the hash call. -/
structure Hashing (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call)
    (method : UInt8) (tx : TxBody) (m : Memory) (out : Word) (t : State) : Prop where
  /-- Execution is at the entry of the hash routine. -/
  pc : t.pc = btcdRV64DoubleHashRawBase
  /-- The return link. -/
  back : t.regs 1 = btcdRV64CalcSignatureHashBase + 502
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The closure argument. -/
  arg : t.regs 10 = c.sp + 208
  /-- The closure. -/
  captured : readLE t.mem (c.sp + 208) 8 = btcdRV64CalcSignatureHashFuncBase ∧
    readLE t.mem (c.sp + 216) 8 = c.work ∧
    readLE t.mem (c.sp + 224) 4 = method.toBitVec.zeroExtend 64
  /-- The saved pointer of the result. -/
  saved : readLE t.mem (c.sp + 232) 8 = out
  /-- The result buffer can be read and written. -/
  buffer : Span p.readable out 32 ∧ Span p.writable out 32
  /-- It was free. -/
  fresh : ∀ i < 32, ¬H.live m (out + word i)
  /-- It is in use. -/
  live : ∀ i < 32, H.live t.mem (out + word i)
  /-- The edited copy. -/
  work : Work p H S c tx t.mem
  /-- The saved words. -/
  slots : Slots c method t.mem
  /-- One digest was taken from the heap. -/
  calm : Calm H S c (H.charge 32) m t.mem

private theorem closure_store {sp : Word} {off n : Nat} (low : 208 ≤ off) (high : off + n ≤ 240)
    (m : Memory) (v : Word) :
    Changes [(sp + 208, 32)] m (storeLE n m (sp + BitVec.ofNat 64 off) v) := by
  refine .store (off := off - 208) (List.mem_singleton_self _) (by omega) ?_ _ _
  rw [BitVec.add_assoc, show (208 : Word) = BitVec.ofNat 64 208 from rfl, ← BitVec.ofNat_add,
    show 208 + (off - 208) = off by omega]

private theorem capture_writes {sp out : Word} :
    Changes [(sp + 208, 32)] m (signingClosure m sp out) :=
  ((closure_store (off := 232) (n := 8) (by decide) (by decide) _ _).trans
    (closure_store (off := 208) (n := 8) (by decide) (by decide) _ _)).trans
    (closure_store (off := 216) (n := 8) (by decide) (by decide) _ _)

private theorem tag_writes {sp : Word} : Changes [(sp + 208, 32)] m (signingTag m sp) :=
  closure_store (off := 224) (n := 4) (by decide) (by decide) _ _

/-- The closure lies in the inner part of the frame. -/
private theorem closure_inner (h : Changes [(c.sp + 208, 32)] m heap) :
    Changes c.inner m heap := by
  intro x off
  refine h x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have away := off _ (List.mem_singleton_self _)
  have bound := c.sp.isLt
  have place := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at away ⊢
  omega

/-- The fields of the closure. -/
private theorem closure_reads {sp out kind : Word} {m : Memory}
    (saved : readLE m (sp + 272) 4 = kind) (small : kind &&& 0xffffffff = kind) :
    let heap := signingTag (signingClosure m sp out) sp
    readLE heap (sp + 208) 8 = btcdRV64CalcSignatureHashFuncBase ∧
    readLE heap (sp + 216) 8 = sp + 72 ∧ readLE heap (sp + 224) 4 = kind ∧
    readLE heap (sp + 232) 8 = out := by
  have tag : readLE (signingClosure m sp out) (sp + 272) 4 = kind := by
    unfold signingClosure
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact saved
  dsimp only
  unfold signingTag
  rw [tag]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    unfold signingClosure
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · rw [read_four, small]
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  unfold signingClosure
  repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact Scan.read_eight _ _ _

/-- The allocation and the closure lead to the hash call. -/
theorem hashing (env : Env p H S c code s.mem) (frame : Frame p H S c code.length)
    (work : Work p H S c tx s.mem) (slots : Slots c method s.mem)
    (pc : s.pc = btcdRV64CalcSignatureHashBase + 460) (stack : s.regs 2 = c.sp)
    (thread : s.regs 27 = c.thread) (room : H.charge 32 ≤ H.room s.mem)
    (make : Creates p lib H) :
    Served p lib (fun t => ∃ out, Hashing p H S c method tx s.mem out t) s := by
  have mem (t) (h : t ∈ [(btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash),
      (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
      (btcdRV64NewObjectBase, btcdRV64NewObject)]) : t ∈ texts :=
    List.mem_append_left _ (List.mem_append_left _ h)
  have main := mem _ (.head _)
  have jump := mem _ (.tail _ (.head _))
  have body := mem _ (.tail _ (.tail _ (.head _)))
  have type : (btcdRV64SingleTypeBase, btcdRV64SingleType) ∈ types := .tail _ (.head _)
  have site : ObjectSite p s.mem := ⟨(env.loaded _ main).2, frame.code _ main,
    (env.loaded _ jump).2, frame.code _ jump, (env.loaded _ body).2,
    (env.types _ type).2, (env.types _ type).1.mono fun _ h => h.read⟩
  refine make.enter site false (by simpa using pc) room fun u at_ reply => ?_
  have area {P : Word → Prop} (h : Span P (c.sp - word S.depth) (S.depth + 296)) :
      Span P c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) h (by decide)
  have sp := reply.stack.trans stack
  have kept := reply.kept
  rw [stack] at kept
  have step : Calm H S c (H.charge 32) s.mem u.mem :=
    ⟨reply.grown, fun x safe _ => kept x safe, fun i hi => kept _ (env.area.2 _ (by omega))⟩
  have here := env.after frame step
  have quiet : c.Quiet s.mem u.mem := fun i hi _ => kept _ (env.area.2 i hi)
  have text := frame.code _ main
  have apart := Deletion.codeApart (area frame.write) text.2
  obtain ⟨v, fill, vpc, vsp, vg, vm⟩ := signingCapture (r := u.regs) (here.loaded _ main).2 text
    apart (area frame.write) frame.aligned sp
  rw [← show u.pc = btcdRV64CalcSignatureHashBase + 472 from at_] at fill
  have first : Changes [(c.sp + 208, 32)] u.mem v.mem := by rw [vm]; exact capture_writes
  have mid := here.after frame (frame.inner (closure_inner first))
  obtain ⟨w, call, wpc, link, wsp, wg, arg, wm⟩ := signingDriver (r := v.regs)
    (mid.loaded _ main).2 text apart (area frame.write) (area frame.read) frame.aligned vsp
  rw [← vpc] at call
  have writes : Changes [(c.sp + 208, 32)] u.mem w.mem := first.trans (by rw [wm]; exact tag_writes)
  have inner := closure_inner writes
  have last := frame.inner inner
  have now := slots.after quiet
  have fields := closure_reads (sp := c.sp) (out := u.regs 10) now.kind (by bv_decide)
  dsimp only at fields
  rw [← vm, ← wm] at fields
  have total := step.trans last
  refine .code (fill.trans call) (.done ⟨u.regs 10, {
    pc := wpc
    back := link
    stack := wsp
    thread := wg.trans (vg.trans (reply.thread.trans thread))
    arg := arg
    captured := ⟨fields.1, fields.2.1, fields.2.2.1⟩
    saved := fields.2.2.2
    buffer := ⟨reply.read, reply.write⟩
    fresh := reply.fresh
    live := fun i hi => last.grown.live _ (reply.live i hi)
    work := (work.after (fun x h => kept x h.safe) step.grown.live).after
      (fun x h => writes x fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact h.apart) last.grown.live
    slots := now.after (Call.quiet_inner inner)
    calm := by simpa using total }⟩)

/-- The addresses of the hash call. -/
def Call.hash (c : Call) : Digest.Call :=
  ⟨c.sp, c.thread, btcdRV64CalcSignatureHashBase + 502, c.sp + 208, c.work⟩

private theorem hash_input (h : Input p H S c m x) : Digest.Input p H S c.hash m x :=
  ⟨h.read, by have := h.away; unfold Call.Off at this; exact Nat.le_trans (by omega) this, h.safe⟩

private theorem prefix_span {P : Word → Prop} {a : Word} {n k : Nat} (h : Span P a n) (le : k ≤ n) :
    Span P a k := ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩

/-- The entry condition of the hash call. -/
theorem Hashing.entry {out : Word} (h : Hashing p H S c method tx m out t)
    (env : Env p H S c code t.mem) (frame : Frame p H S c size) (room : S.fee ≤ H.room t.mem) :
    Digest.Entry p H S c.hash method.toUInt32 t := by
  have wide {b : Word} {k : Nat} (h : Span (Input p H S c t.mem) b k) :
      Span (Digest.Input p H S c.hash t.mem) b k := h.mono fun _ => hash_input
  have deep := frame.deep
  have even := frame.aligned
  have read : Span p.readable c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) frame.read (by decide)
  have bound := c.sp.isLt
  have top := env.area.1
  exact {
    pc := h.pc
    back := h.back
    even := show (btcdRV64CalcSignatureHashBase + 502 : Word) &&& ~~~1 =
      btcdRV64CalcSignatureHashBase + 502 by decide
    stack := h.stack
    thread := h.thread
    arg := h.arg
    aligned := frame.aligned
    write := prefix_span frame.write (by omega)
    read := prefix_span frame.read (by omega)
    records := fun x mine => (by omega : S.depth + 48 ≤ S.depth + 296).trans (frame.records x mine)
    area := prefix_span env.area (by decide)
    whole := env.whole
    guard := ⟨frame.guard, wide env.guard⟩
    bound := env.bound
    barrier := ⟨wide env.barrier.1, env.barrier.2⟩
    image := fun x mem => ⟨hash_input (env.image x mem).1, (env.image x mem).2⟩
    closure := by
      constructor
      · change (c.sp + 208).toNat % 8 = 0
        rw [BitVec.toNat_add]
        simp only [BitVec.reduceToNat]
        omega
      refine ⟨?_, fun i hi => ?_⟩
      · change (c.sp + 208).toNat + 20 ≤ _
        rw [BitVec.toNat_add]
        simp only [BitVec.reduceToNat]
        omega
      have at_ : c.sp + 208 + BitVec.ofNat 64 i = c.sp + BitVec.ofNat 64 (208 + i) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
        rfl
      change Digest.Input p H S c.hash t.mem (c.sp + 208 + BitVec.ofNat 64 i)
      rw [at_]
      refine ⟨read.2 _ (by omega), ?_, env.area.2 _ (by omega)⟩
      change _ ≤ (c.sp + BitVec.ofNat 64 (208 + i) - (c.sp - word S.depth)).toNat
      rw [BitVec.toNat_sub, below_nat (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    captured := by
      refine ⟨h.captured.1, ?_, ?_⟩
      · exact (congrArg (readLE t.mem · 8) (BitVec.add_assoc _ _ _)).trans h.captured.2.1
      refine (congrArg (readLE t.mem · 4) (BitVec.add_assoc _ _ _)).trans
        (h.captured.2.2.trans ?_)
      rw [UInt8.toBitVec_toUInt32]
      bv_decide
    tx := by
      have held {x : Word} (h : Held p H S c t.mem x) : Digest.Input p H S c.hash t.mem x :=
        ⟨h.read, h.away, h.safe⟩
      exact spans_mono (fun _ => held) h.work.spans
    lined := h.work.lined
    room := room }

/-- The caller's view after the return. -/
structure Answer (p : Permissions) (H : GoHeap) (c : Call) (hash : Hash256) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 240
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The result has 32 bytes and no spare capacity. -/
  size : t.regs 11 = 32 ∧ t.regs 12 = 32
  /-- It holds the hash. -/
  digest : ShaReply.argument t.mem (t.regs 10) 32 = hash.val
  /-- It can be read. -/
  read : Span p.readable (t.regs 10) 32
  /-- The buffer was free. -/
  fresh : ∀ i < 32, ¬H.live m (t.regs 10 + word i)
  /-- It is in use. -/
  live : ∀ i < 32, H.live t.mem (t.regs 10 + word i)
  /-- The routine took at most this much from the heap. -/
  grown : H.Grown spent m t.mem
  /-- Every byte that is safe for the caller stays the same, except the argument
  slots above the caller's own link slot. -/
  kept : ∀ x, H.Safe (c.sp + 240) m x → 48 ≤ (x - (c.sp + 248)).toNat → t.mem x = m x

end BtcLean.Impl.ISA.RV64.Legacy
