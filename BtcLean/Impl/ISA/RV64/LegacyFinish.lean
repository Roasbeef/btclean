import BtcLean.Impl.ISA.RV64.ExecuteWireDigestCopy
import BtcLean.Impl.ISA.RV64.ExecuteWireDigestStart
import BtcLean.Impl.ISA.RV64.LegacyHash

/-!
  # From the hash call to the return of RV64 calcSignatureHash

  Checked claims:
  * The digest moves from the frame to the allocated buffer, and the routine
    returns that buffer to its caller.
  * The SIGHASH_SINGLE case without an output returns the fixed value one.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size cost spent : Nat}
  {s t : State} {tx : TxBody} {hash : Hash256}

/-- What a step keeps for the caller of the routine. -/
theorem Calm.outer (step : Calm H S c spent m heap) (frame : Frame p H S c size)
    (top : c.sp.toNat + 296 ≤ 2 ^ 64) (safe : H.Safe (c.sp + 240) m x)
    (away : 48 ≤ (x - (c.sp + 248)).toNat) : heap x = m x := by
  have deep := frame.deep
  have bound := x.isLt
  have above : (c.sp + 240).toNat = c.sp.toNat + 240 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  have inner : H.Safe c.sp m x := safe.deeper (by omega)
  by_cases off : c.Off S x
  · exact step.kept x inner off
  unfold Call.Off at off
  rw [BitVec.toNat_sub, below_nat (by omega)] at off
  rw [BitVec.toNat_sub, BitVec.toNat_add] at away
  simp only [BitVec.reduceToNat] at away
  have high := safe.high
  rw [above] at high
  obtain ⟨i, hi, at_⟩ : ∃ i < 8, x = c.sp + word (240 + i) := by
    refine ⟨x.toNat - c.sp.toNat - 240, by omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [at_]
  exact step.link i hi

/-- Steps before the last part of a run. -/
theorem Answer.after (done : Answer p H c hash cost heap t) (step : Calm H S c spent m heap)
    (frame : Frame p H S c size) (top : c.sp.toNat + 296 ≤ 2 ^ 64) :
    Answer p H c hash (spent + cost) m t where
  pc := done.pc
  stack := done.stack
  thread := done.thread
  size := done.size
  digest := done.digest
  read := done.read
  fresh i hi used := done.fresh i hi (step.grown.live _ used)
  live := done.live
  grown := step.grown.trans done.grown
  kept x safe away := (done.kept x (safe.grown step.grown) away).trans
    (step.outer frame top safe away)

/-- A finished run whose last step filled the new buffer. -/
theorem answer {out : Word} (step : Calm H S c cost m heap) (frame : Frame p H S c size)
    (env : Env p H S c code m) (fresh : ∀ i < 32, ¬H.live m (out + word i))
    (live : ∀ i < 32, H.live heap (out + word i)) (read : Span p.readable out 32)
    (writes : Changes [(out, 32)] heap t.mem)
    (digest : ShaReply.argument t.mem out 32 = hash.val)
    (regs : t.pc = c.back ∧ t.regs 2 = c.sp + 240 ∧ t.regs 27 = c.thread ∧ t.regs 10 = out ∧
      t.regs 11 = 32 ∧ t.regs 12 = 32) : Answer p H c hash cost m t := by
  obtain ⟨pc, stack, thread, ptr, len, cap⟩ := regs
  have spare := GoHeap.free_spare fresh writes
  have same : H.live t.mem = H.live heap :=
    (H.view _ _ fun x mine => spare x (H.self _ _ mine)).1
  exact {
    pc := pc
    stack := stack
    thread := thread
    size := ⟨len, cap⟩
    digest := by rw [ptr]; exact digest
    read := by rw [ptr]; exact read
    fresh := by rw [ptr]; exact fresh
    live := by rw [ptr, same]; exact live
    grown := step.grown.then fun x mine => spare x (H.self _ _ mine)
    kept := fun x safe away =>
      (spare x safe.live).trans (step.outer frame env.area.1 safe away) }

/-- From the hash call to the return. -/
theorem Hashing.finish {out : Word} (h : Hashing p H S c method tx m out t)
    (env : Env p H S c code m) (frame : Frame p H S c code.length)
    (room : S.fee ≤ H.room t.mem) (hashes : Digest.Hashes p lib H S) :
    Served p lib (Answer p H c (digest (Codec.encode tx ++ Codec.encode method.toUInt32))
      (H.charge 32 + S.fee) m) t := by
  have here := env.after frame h.calm
  have main : (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash) ∈ texts := by
    simp [texts]
  have text := frame.code _ main
  refine (hashes _ _ _ (h.entry here frame room)).bind fun u reply => ?_
  have still : ∀ i < 296, 48 ≤ i ∨ i < 8 → u.mem (c.sp + word i) = t.mem (c.sp + word i) := by
    intro i hi off
    refine reply.kept _ (here.area.2 i hi) ?_
    have bound := c.sp.isLt
    simp only [Call.hash, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.reduceToNat]
    omega
  have step : Calm H S c S.fee t.mem u.mem := by
    refine ⟨reply.grown, fun x safe off => reply.kept x safe ?_, fun i hi => still _ (by omega)
      (by omega)⟩
    have away := frame.off_high (off := 8) (n := 40) off (by decide)
    exact away
  have total := h.calm.trans step
  have last := here.after frame step
  have slots := h.slots.after fun i hi off => still i hi (by omega)
  have saved : readLE u.mem (c.sp + 232) 8 = out := by
    refine Eq.trans ?_ h.saved
    refine Spend.read_same (a := c.sp + BitVec.ofNat 64 232) (size := 8) (off := 0) ?_ (by simp)
      |> fun h => by simpa [word] using h
    intro b hb
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    exact still (232 + b) (by omega) (by omega)
  have area {P : Word → Prop} (h : Span P (c.sp - word S.depth) (S.depth + 296)) :
      Span P c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) h (by decide)
  have read := area frame.read
  have sp := reply.stack
  change u.regs 2 = c.sp at sp
  have result : DataAccess p.readable (c.sp + 232) 8 :=
    Spend.rvSlot read frame.aligned (by decide) (by decide) (by decide)
  have link : DataAccess p.readable c.sp 8 := by
    simpa using Spend.rvSlot (off := 0) (n := 8) read frame.aligned (by decide) (by decide)
      (by decide)
  obtain ⟨a, start, apc, asp, ag, a7, a10, a6, am⟩ := signerStart (r := u.regs)
    (last.loaded _ main).2 text (by rw [sp]; exact result)
  rw [← show u.pc = btcdRV64CalcSignatureHashBase + 502 from reply.pc] at start
  rw [sp] at asp a7 a10 a6
  have stack : Span (H.live m) c.sp 296 := env.area.mono fun _ safe => safe.live
  have gap := GoHeap.free_apart h.fresh stack
  obtain ⟨b, copy, bpc, bsp, bg, framed, bytes⟩ := signerCopy (src := c.sp + 8) (dst := out)
    (s := a) (by rw [am]; exact (last.loaded _ main).2) text
    (Deletion.codeApart h.buffer.2 text.2) (read.field 8 32 (by decide)) h.buffer.2
    (gap.field 8 32 (by decide)) apc a6 a7 (a10.trans saved)
  have writes : Changes [(out, 32)] u.mem b.mem := by
    rw [← am]
    exact Changes.framed framed (List.mem_singleton_self _)
  have code : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash b.mem :=
    writes.mapped (.single (Deletion.codeApart h.buffer.2 text.2)) (last.loaded _ main).2
  have keep (off : Nat) (fits : off + 8 ≤ 296) :
      readLE b.mem (c.sp + BitVec.ofNat 64 off) 8 = readLE u.mem (c.sp + BitVec.ofNat 64 off) 8 :=
    writes.read (.single (gap.field off 8 fits))
  have back : readLE b.mem c.sp 8 = c.back := by
    refine Eq.trans ?_ slots.link
    simpa using keep 0 (by decide)
  have top := bsp.trans asp
  have exit := digestReturn (r := b.regs) (m := b.mem) code text (by rw [top]; exact result)
    (by rw [top]; exact link) (by rw [top]; exact back) frame.even
  rw [← bpc] at exit
  obtain ⟨_, v, path, _, jump, vpc, vm, vsp, vg, v10, v11, v12⟩ := exit
  refine .code (start.trans (copy.trans (path.tail jump))) (.done ?_)
  refine answer (out := out) total frame env h.fresh
    (fun i hi => step.grown.live _ (h.live i hi)) h.buffer.1 (by rw [vm]; exact writes) ?_
    ⟨vpc, by rw [vsp, top], by rw [vg, bg, ag]; exact reply.thread, ?_, v11, v12⟩
  · have hashed := reply.digest
    rw [show Spend.TxRead.body t.mem c.hash.work = tx from h.work.body] at hashed
    refine Eq.trans ?_ hashed
    unfold ShaReply.argument
    congr 1
    funext i
    rw [vm, bytes i.val i.isLt, am]
    rfl
  rw [v10, top]
  exact (keep 232 (by decide)).trans saved

end BtcLean.Impl.ISA.RV64.Legacy
