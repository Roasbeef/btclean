import BtcLean.Impl.ISA.X86.EvalPayloadSpareMove

/-!
  # One checked x86-64 allocation and payload transfer

  The existing stack allocation stays live, including unused slots.
  The resolved import is required only when the actual reader length
  takes the bulk branch.

  Checked claims:
  * The exact payload is copied into separate readable storage.
  * The header points at that buffer and the old live reads survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {bias fn sp fs buf ptr array elt stack a : Word} {bytes : List UInt8}
  {d count cap k : Nat} {s t : State} {response : State → Option State}

/-- The caller's live reads are retained through initialization of the vacant slot. -/
theorem SpareKept.before (keep : SpareKept (spareLive live array count) sp
    (spareSlot array d) m out)
    (env : SpareInputs p live m bias sp stack array buf d count cap bytes) :
    Heap.Preserved live (sp - 8) 8 m out :=
  fun a k inside safe => keep a k (inside.mono (fun _ h => .inl h)) safe (env.slot.2 inside)

/-- With a nonempty source, the only allocation supplies the payload.
Both checked transfer paths reach the instruction just before publication. -/
theorem spareFill (env : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (runtime : SpareRuntime p live response bias fn sp array count bytes.length m s)
    (same : s.mem = m) (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (path : CheckedTrace p s ⟨spareBase bias + 627, r, f, m, fs⟩) :
    let owned := spareLive live array count
    ∃ ptr t,
      SpareCalls p owned response bias fn sp buf ptr bytes.length s t ∧
      DataAllocation owned p ptr bytes.length ∧
      SpareFilled owned (spareBase bias) sp fs (spareSlot array d) (r 12) ptr m bytes t := by
  let owned := spareLive live array count
  let elt := spareSlot array d
  have extend {a : Word} {k : Nat} (span : Span live a k) : Span owned a k :=
    span.mono (fun _ h => .inl h)
  obtain ⟨rs, flags, heap, via, alloc, held, cur, keep⟩ :=
    spareAcquire env runtime top bp path
  obtain ⟨image, ex, text⟩ := env.handler
  have atNew := via.mapped (same ▸ image) ex text
  have frame := keep.before env
  have start := env.reader.1.1
  have stop := env.reader.1.2.1
  rw [BitVec.add_assoc] at stop
  have sameFrame (i : Nat) (ok : i + 8 ≤ 1848) :=
    frame _ _ (env.frame.2.2.field i 8 ok) ((spareLink sp).field i 8 ok)
  have target : (spareBase bias + 7077).toNat < 2 ^ 47 := by
    rw [spareBase, BitVec.add_assoc]
    exact (env.exec.2 8171 (by decide +kernel)).1
  obtain ⟨_, ⟨pc, regs, ff, mem, tls⟩, prep, site, seg, saved, rsp, dst, arg, cmp, initial⟩ :=
    sparePrepare (f := flags) (fs := fs) (m := heap) (buf := buf) atNew cur held rfl
      env.frame.1 env.slot.1 (env.slot.2 env.frame.2.2)
      ((sameFrame 288 (by decide)).trans start) ((sameFrame 296 (by decide)).trans stop)
      env.size.1 env.size.2.1 target ex
  dsimp only at site seg saved rsp dst arg cmp initial
  subst pc tls ff mem
  have reached := via.append prep
  have ready := reached.mapped (same ▸ image) ex text
  have window : 8171 + 16 ≤ coreAMD64EvalScript.size := by decide +kernel
  have cold := region_mapped env.image 8171 16
  have exec := region_span env.exec window
  have liveCold := region_span env.text window
  rw [← spareByte_eq] at cold exec liveCold
  have inlineText := reached.mapped (same ▸ cold) exec (extend liveCold)
  have offset : spareBase bias + 7077 = bias + coreAMD64EvalScriptBase + 8171#64 := by
    rw [spareBase, BitVec.add_assoc]
    rfl
  rw [← offset] at inlineText exec
  have prior : SpareKept owned sp elt m (sparePrepared heap elt (rs 0) bytes.length) :=
    fun a k span safe free =>
      (sparePrepared_frame _ _ _ _ a k free).trans (keep a k span safe free)
  have bufSpan : Span live buf bytes.length := by
    simpa using env.source.2.1.field 0 bytes.length (by simpa using env.size.2.2)
  have read : UserSpan p.readable buf bytes.length := by
    simpa using env.source.1.field 0 bytes.length (by simpa using env.size.2.2)
  have gap : DisjointRead (sp - 8) 8 buf bytes.length := by
    simpa using env.source.2.2.2.2.field 0 bytes.length (by simpa using env.size.2.2)
  have loader (bulk : 1 < bytes.length) :
      Memmove.Resolved p bias fn (sparePrepared heap elt (rs 0) bytes.length) ∧
      DisjointRead (sp - 8) 8 (bias + coreAMD64MemmoveSlot) 8 ∧
      Memmove.Runtime p owned fn response := by
    obtain ⟨⟨stub, fetch, load, wordAt, valid⟩, code, slot, apart, reply⟩ := runtime.2 bulk
    exact ⟨⟨reached.mapped (same ▸ stub) fetch (extend code), fetch, load,
      (prior.before env _ _ slot apart).trans wordAt, valid⟩, apart, reply⟩
  obtain ⟨t, copy, pc, seg, done, sp', reg, stable, bytesAt⟩ :=
    spareMove (fs := fs) ready ex text inlineText exec saved rsp dst arg env.link.2.1
      env.link.1 (extend env.link.2.2.1) env.link.2.2.2 (extend bufSpan) read gap alloc
      env.size.1 env.size.2.1 loader
  refine ⟨rs 0, t, ⟨_, reached, copy⟩, alloc, pc, seg, done, sp', reg, ?_, ?_, ?_⟩
  · exact fun a k span safe free => (stable a k span safe).trans (prior a k span safe free)
  · have slot : Span owned elt 24 :=
      (bufferLive env.storage).field (24 * d) 24 (by have := env.room; omega)
    have free := (env.slot.2 env.link.2.2.1).flip
    exact (spareInitial _ _ _ _).after fun i hi =>
      stable _ _ (slot.field i 8 hi) (free.field i 8 hi)
  · intro i hi
    exact (bytesAt i hi).trans (((prior.before env).byte bufSpan gap hi).trans
      (env.reader.2 i hi))

end BtcLean.Impl.ISA.X86.Eval.Payload
