import BtcLean.Impl.ISA.RV64.ExecuteSigningBegin
import BtcLean.Impl.ISA.RV64.ExecuteSigningCopy
import BtcLean.Impl.ISA.RV64.ExecuteSigningCursor
import BtcLean.Impl.ISA.RV64.ExecuteSigningLocal
import BtcLean.Impl.ISA.RV64.LegacyEdit
import BtcLean.Impl.ISA.RV64.LegacyStart

/-!
  # The transaction copy inside RV64 calcSignatureHash

  Checked claims:
  * The facts of the call give the entry condition of the transaction copy.
  * After the copy its header lies in the frame, and the first edit loop is
    ready to run.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s : State}

/-- The number of inputs and outputs stays the same. -/
theorem Env.count_after (env : Env p H S c code m) {spent : Nat}
    (step : Calm H S c spent m heap) : count heap (c.tx + 8) = count m (c.tx + 8) ∧
      count heap (c.tx + 32) = count m (c.tx + 32) := by
  rw [count, count, count, count, BitVec.add_assoc, BitVec.add_assoc]
  exact ⟨congrArg _ (step.read (env.tx.header.field 16 8 (by decide))),
    congrArg _ (step.read (env.tx.header.field 40 8 (by decide)))⟩

/-- What the copy takes from the heap stays the same. -/
theorem Env.cost_after (env : Env p H S c code m) {spent : Nat}
    (step : Calm H S c spent m heap) : Clone.cost H heap c.tx = Clone.cost H m c.tx := by
  rw [Clone.cost, Clone.cost, (env.count_after step).1, (env.count_after step).2]

/-- The addresses of the copy call. -/
def Call.clone (c : Call) : Clone.Call :=
  ⟨c.sp - word 232, c.thread, btcdRV64CalcSignatureHashBase + 136, c.tx⟩

private theorem clone_text {t : Word × Array (BitVec 8)} (mem : t ∈ Clone.texts) : t ∈ texts :=
  List.mem_append_right _ mem

private theorem clone_type {t : Word × Array (BitVec 8)} (mem : t ∈ Clone.types) : t ∈ types :=
  List.mem_append_right _ mem

private theorem clone_input (frame : Frame p H S c size) (h : Input p H S c m x) :
    Clone.Input p H c.clone m x := by
  have deep := frame.deep
  exact ⟨h.read, frame.off_low h.away (by omega) (by decide), h.lower (by omega)⟩

/-- The entry condition of the transaction copy. -/
theorem Env.clone_entry (env : Env p H S c code m) (frame : Frame p H S c code.length)
    (mem : s.mem = m) (pc : s.pc = btcdRV64ShallowCopyTxBase)
    (back : s.regs 1 = btcdRV64CalcSignatureHashBase + 136) (stack : s.regs 2 = c.sp)
    (thread : s.regs 27 = c.thread) (arg : s.regs 10 = c.tx)
    (room : Clone.cost H m c.tx ≤ H.room m) : Clone.Entry p H c.clone s := by
  subst mem
  have deep := frame.deep
  have even := frame.aligned
  have wide {b : Word} {k : Nat} (h : Span (Input p H S c s.mem) b k) :
      Span (Clone.Input p H c.clone s.mem) b k := h.mono fun _ => clone_input frame
  exact {
    pc := pc
    back := back
    even := show (btcdRV64CalcSignatureHashBase + 136 : Word) &&& ~~~1 =
      btcdRV64CalcSignatureHashBase + 136 by decide
    stack := stack.trans (BitVec.sub_add_cancel _ _).symm
    thread := thread
    arg := arg
    aligned := by
      change (c.sp - word 232).toNat % 8 = 0
      rw [below_nat (by omega)]
      omega
    write := frame.low frame.write (by omega) (by decide)
    read := frame.low frame.read (by omega) (by decide)
    area := env.below frame (by omega) (by decide)
    records := fun x mine => frame.off_low (frame.records x mine) (by omega) (by decide)
    whole := fun x low high => env.whole x low (by
      change _ < (c.sp - word 232).toNat at high
      rw [below_nat (by omega)] at high
      omega)
    tx := ⟨wide env.tx.header, wide env.tx.ins, wide env.tx.outs,
      fun j hj => wide (env.tx.input j hj), fun j hj => wide (env.tx.output j hj),
      fun j hj => wide (env.tx.unlock j hj), fun j hj => wide (env.tx.lock j hj)⟩
    lined := env.lined
    guard := ⟨frame.guard, wide env.guard⟩
    bound := by
      have bound := env.bound
      change (readLE s.mem (c.thread + 16) 8).toNat < (c.sp - word 232 + 128).toNat
      rw [BitVec.toNat_add, below_nat (by omega)]
      have area := c.sp.isLt
      simp only [BitVec.reduceToNat]
      omega
    barrier := ⟨wide env.barrier.1, env.barrier.2⟩
    types := fun t mem => ⟨wide (env.types t (clone_type mem)).1, (env.types t (clone_type mem)).2⟩
    code := fun t mem => ⟨frame.code t (clone_text mem),
      (env.loaded t (clone_text mem)).1.mono fun _ safe =>
        safe.deeper (by change (c.sp - word 232).toNat ≤ _; rw [below_nat (by omega)]; omega),
      (env.loaded t (clone_text mem)).2⟩
    room := room }

/-- The copy in terms of the edit loops. -/
def Call.copy (c : Call) (b : Spend.CopyBlocks) (m : Memory) : Copy :=
  ⟨c.sp, b.ins, b.outs, b.inRow, b.outRow, count m (c.tx + 8), count m (c.tx + 32)⟩

/-- The state before the first edit loop. The memory m is the one before the
copy. -/
structure Ready (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (method : UInt8)
    (ptr len cap : Word) (m : Memory) (b : Spend.CopyBlocks) (t : State) : Prop where
  /-- The loop starts at the first input. -/
  start : ScriptsAt (c.copy b m) t.mem c.index ptr len cap c.thread 0 t
  /-- The copy has room of its own. -/
  place : Place p (c.copy b m)
  /-- The tables, the code and the barrier flag. -/
  fixed : Fixed (c.copy b m) t.mem
  /-- The header words of the copy. -/
  head : Header (c.copy b m) method t.mem
  /-- The version word. -/
  version : (readLE t.mem (c.sp + 72) 8).truncate 32 = (readLE m c.tx 8).truncate 32
  /-- The lock time word. -/
  lockTime : (readLE t.mem (c.sp + 128) 8).truncate 32 = (readLE m (c.tx + 56) 8).truncate 32
  /-- The input records are copies. -/
  input : ∀ j < count m (c.tx + 8), ∀ i < 96,
    t.mem ((c.copy b m).input j + word i) = m (entry m (c.tx + 8) j + word i)
  /-- The output records are copies. -/
  output : ∀ j < count m (c.tx + 32), ∀ i < 32,
    t.mem ((c.copy b m).output j + word i) = m (entry m (c.tx + 32) j + word i)
  /-- The blocks can be read. -/
  read : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)), Span p.readable r.1 r.2
  /-- The blocks were free. -/
  fresh : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)),
    ∀ i < r.2, ¬H.live m (r.1 + word i)
  /-- The blocks are in use. -/
  live : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)),
    ∀ i < r.2, H.live t.mem (r.1 + word i)
  /-- The saved words. -/
  slots : Slots c method t.mem
  /-- The copy takes its four blocks from the heap. -/
  calm : Calm H S c (Clone.cost H m c.tx) m t.mem

/-- The inner part of the frame, which every step after the prologue may
write. -/
def Call.inner (c : Call) : List (Word × Nat) := [(c.sp + 56, 184)]

/-- One store in the inner part. -/
theorem inner_store {k off : Nat} (low : 56 ≤ off) (high : off + k ≤ 240) (m : Memory)
    (v : Word) : Changes c.inner m (storeLE k m (c.sp + BitVec.ofNat 64 off) v) := by
  refine .store (off := off - 56) (List.mem_singleton_self _) (by omega) ?_ _ _
  rw [BitVec.add_assoc, show (56 : Word) = BitVec.ofNat 64 56 from rfl, ← BitVec.ofNat_add,
    show 56 + (off - 56) = off by omega]

/-- A change of the inner part stays in the frame. -/
theorem Call.inner_frame (h : Changes c.inner m heap) : Changes [(c.sp, 296)] m heap := by
  intro x off
  refine h x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have away := off _ (List.mem_singleton_self _)
  have bound := c.sp.isLt
  have place := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at away ⊢
  omega

/-- It takes nothing from the heap and keeps the facts of the call. -/
theorem Frame.inner (frame : Frame p H S c size) (h : Changes c.inner m heap) :
    Calm H S c 0 m heap := by
  refine .stack frame.records (fun x off => Call.inner_frame h x fun r mem => ?_)
    fun i hi => Call.quiet_inner h _ (by omega) (by omega)
  obtain rfl := List.mem_singleton.mp mem
  have away := frame.off_high (off := 0) (n := 296) off (by decide)
  rwa [show c.sp + word 0 = c.sp from BitVec.add_zero _] at away

/-- Saving the filtered script writes the inner part only. -/
theorem script_inner {r : Nat → Word} : Changes c.inner m (signingScript m c.sp r) :=
  ((inner_store (k := 8) (off := 136) (by decide) (by decide) _ _).trans
    (inner_store (k := 8) (off := 64) (by decide) (by decide) _ _)).trans
    (inner_store (k := 8) (off := 56) (by decide) (by decide) _ _)

/-- Storing the returned header writes the inner part only. -/
theorem body_inner {r : Nat → Word} : Changes c.inner m (signingBody m c.sp r) := by
  refine Changes.trans ?_ (inner_store (k := 4) (off := 200) (by decide) (by decide) _ _)
  refine Changes.trans ?_ (inner_store (k := 8) (off := 192) (by decide) (by decide) _ _)
  refine Changes.trans ?_ (inner_store (k := 8) (off := 184) (by decide) (by decide) _ _)
  refine Changes.trans ?_ (inner_store (k := 8) (off := 176) (by decide) (by decide) _ _)
  refine Changes.trans ?_ (inner_store (k := 8) (off := 168) (by decide) (by decide) _ _)
  refine Changes.trans ?_ (inner_store (k := 8) (off := 160) (by decide) (by decide) _ _)
  refine Changes.trans ?_ (inner_store (k := 8) (off := 152) (by decide) (by decide) _ _)
  exact inner_store (k := 4) (off := 144) (by decide) (by decide) _ _

/-- Moving the header writes the inner part only. -/
theorem header_inner :
    Changes c.inner m (copyVerifier m (c.sp + 144) (c.sp + 72) 8) := by
  have framed := copyVerifier_span m (c.sp + 144) (c.sp + 72) 8 8 le_rfl (by decide)
  intro x off
  refine Changes.framed framed (List.mem_singleton_self (c.sp + 72, 8 * 8)) x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have away := off _ (List.mem_singleton_self _)
  have bound := c.sp.isLt
  have place := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at away ⊢
  omega

private theorem low_half (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- The header in the frame holds the eight returned registers. -/
theorem header_words {r : Nat → Word} {sp : Word} :
    let out := copyVerifier (signingBody m sp r) (sp + 144) (sp + 72) 8
    (readLE out (sp + 72) 8).truncate 32 = (r 10).truncate 32 ∧
    readLE out (sp + 80) 8 = r 11 ∧ readLE out (sp + 88) 8 = r 12 ∧
    readLE out (sp + 96) 8 = r 13 ∧ readLE out (sp + 104) 8 = r 14 ∧
    readLE out (sp + 112) 8 = r 15 ∧ readLE out (sp + 120) 8 = r 16 ∧
    (readLE out (sp + 128) 8).truncate 32 = (r 17).truncate 32 := by
  intro out
  have slot (i : Nat) (hi : i < 8) := copyVerifier_slot (dst := sp + 72) (src := sp + 144)
    (signingBody m sp r) 8 (by decide) (DisjointRead.atOffsets _ (by decide)) i hi
  have word_at (i off src : Nat) (hi : i < 8) (h : off = 72 + 8 * i) (k : src = 144 + 8 * i) :
      readLE out (sp + BitVec.ofNat 64 off) 8 =
        readLE (signingBody m sp r) (sp + BitVec.ofNat 64 src) 8 := by
    have eq := slot i hi
    subst h k
    rw [BitVec.add_assoc, BitVec.add_assoc, word,
      show (72 : Word) = BitVec.ofNat 64 72 from rfl,
      show (144 : Word) = BitVec.ofNat 64 144 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add] at eq
    exact eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show readLE out (sp + 72) 8 = _ from word_at 0 72 144 (by decide) rfl rfl, ← low_half]
    unfold signingBody
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact readLE_store32 _ _ _
  · rw [show readLE out (sp + 80) 8 = _ from word_at 1 80 152 (by decide) rfl rfl]
    unfold signingBody
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · rw [show readLE out (sp + 88) 8 = _ from word_at 2 88 160 (by decide) rfl rfl]
    unfold signingBody
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · rw [show readLE out (sp + 96) 8 = _ from word_at 3 96 168 (by decide) rfl rfl]
    unfold signingBody
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · rw [show readLE out (sp + 104) 8 = _ from word_at 4 104 176 (by decide) rfl rfl]
    unfold signingBody
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · rw [show readLE out (sp + 112) 8 = _ from word_at 5 112 184 (by decide) rfl rfl]
    unfold signingBody
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · rw [show readLE out (sp + 120) 8 = _ from word_at 6 120 192 (by decide) rfl rfl]
    unfold signingBody
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  rw [show readLE out (sp + 128) 8 = _ from word_at 7 128 200 (by decide) rfl rfl, ← low_half]
  unfold signingBody
  exact readLE_store32 _ _ _

end BtcLean.Impl.ISA.RV64.Legacy
