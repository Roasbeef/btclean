import BtcLean.Impl.ISA.RV64.LegacyReady
import BtcLean.Impl.ISA.Spend.ScriptTokens

/-!
  # The edited transaction inside RV64 calcSignatureHash

  Checked claims:
  * The edited copy decodes to the transaction that the legacy hash signs.
  * Every byte of it can be read, is aligned where Go loads whole words, and
    lies outside everything that the hash call may write.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (strippedScript)
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans Aligned)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {H : GoHeap} {S : Digest.Service} {c : Call} {code : List UInt8}
  {method : UInt8} {m heap : Memory} {ptr len cap x : Word} {s t : State} {b : Clone.Blocks}
  {q j : Nat}

/-- A byte of the edited copy. The hash call can read it and leaves it alone,
and the closure is built elsewhere. -/
structure Held (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (m : Memory)
    (x : Word) : Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- A runtime call leaves it alone. -/
  safe : H.Safe c.sp m x
  /-- It lies outside the ranges that the hash call writes. -/
  away : S.depth + 48 ≤ (x - (c.sp - word S.depth)).toNat
  /-- It lies outside the closure and the slot of the result pointer. -/
  apart : 32 ≤ (x - (c.sp + 208)).toNat

/-- A byte outside the stack area is far from the closure too. -/
private theorem off_held (frame : Frame p H S c size) (read : p.readable x)
    (safe : H.Safe c.sp m x) (off : c.Off S x) : Held p H S c m x where
  read := read
  safe := safe
  away := by unfold Call.Off at off; omega
  apart := frame.off_high (off := 208) (n := 32) off (by decide)

/-- What the edits start from: the surroundings of the call, the filtered
script, and the ordinary case of the hash type. The memory is the one before
the transaction copy. -/
structure Source (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call)
    (code : List UInt8) (method : UInt8) (ptr : Word) (m : Memory) : Prop where
  /-- The surroundings of the call. -/
  env : Env p H S c code m
  /-- The filtered script. -/
  bytes : Stored ptr (removeCodeSeparators code) m
  /-- It stays in place. -/
  own : Span (Input p H S c m) ptr (removeCodeSeparators code).length
  /-- The script is short. -/
  short : (removeCodeSeparators code).length < 2 ^ 31
  /-- The signed input exists. -/
  valid : c.index < count m (c.tx + 8)
  /-- SIGHASH_SINGLE has its output. -/
  regular : ¬(isSingle method.toUInt32 = true ∧ count m (c.tx + 32) ≤ c.index)

/-- The address of the edited copy. -/
def Call.work (c : Call) : Word := c.sp + 72

/-- The script that the signed input receives. -/
def Source.script (src : Source p H S c code method ptr m) : Script :=
  strippedScript code (src.short.trans (by decide))

/-- The edits write only the frame and the new records. -/
theorem Ready.spared (ready : Ready p H S c method ptr len cap m b s) (frame : Frame p H S c size)
    (signed : Signed (c.copy b m) s.mem c.index ptr len c.thread method t)
    (used : H.live m x) (off : c.Off S x) : t.mem x = s.mem x := by
  refine edits_writes signed.writes x fun r mem => ?_
  have spare {r : Word × Nat} (mem : r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32))) :
      r.2 ≤ (x - r.1).toNat := by
    have gap := GoHeap.free_apart (H := H) (b := x) (k := 1) (ready.fresh r mem)
      ⟨by have := x.isLt; omega, fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa using used⟩ 0 (by decide)
    simpa using gap
  simp only [Copy.writes, Copy.rows, Call.copy, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have away := frame.off_high (off := 0) (n := 296) off (by decide)
    rwa [show c.sp + word 0 = c.sp from BitVec.add_zero _] at away
  · exact spare (r := (b.inRow, 96 * count m (c.tx + 8))) (by simp [Clone.Blocks.ranges])
  exact spare (r := (b.outRow, 32 * count m (c.tx + 32))) (by simp [Clone.Blocks.ranges])

/-- Bytes that were in use before the copy keep their value. -/
theorem Ready.edited (ready : Ready p H S c method ptr len cap m b s) (frame : Frame p H S c size)
    (signed : Signed (c.copy b m) s.mem c.index ptr len c.thread method t) :
    Calm H S c (Clone.cost H m c.tx) m t.mem where
  grown := ready.calm.grown.then fun x mine =>
    ready.spared frame signed (H.self _ _ mine) (frame.records x mine)
  kept x safe off := (ready.spared frame signed safe.live off).trans (ready.calm.kept x safe off)
  link i hi := by
    refine (signed.writes _ fun r mem => ?_).trans (ready.calm.link i hi)
    simp only [Copy.edits, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · simp only [Call.copy, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.reduceToNat]
      omega
    · simp only [Call.copy, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.reduceToNat]
      omega
    exact ready.place.frame r mem _ (by omega)

/-- Everything known at the allocation of the result. -/
private structure At (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call)
    (code : List UInt8) (method : UInt8) (ptr : Word) (m : Memory) (b : Clone.Blocks)
    (mid heap : Memory) : Prop where
  place : Place p (c.copy b m)
  fixed : Fixed (c.copy b m) heap
  calm : Calm H S c (Clone.cost H m c.tx) m heap
  held : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)), ∀ i < r.2,
    Held p H S c heap (r.1 + word i)
  version : (readLE heap (c.sp + 72) 8).truncate 32 = (readLE m c.tx 8).truncate 32
  lockTime : (readLE heap (c.sp + 128) 8).truncate 32 = (readLE m (c.tx + 56) 8).truncate 32
  input : ∀ j < count m (c.tx + 8), ∀ i < 96,
    mid ((c.copy b m).input j + word i) = m (entry m (c.tx + 8) j + word i)
  output : ∀ j < count m (c.tx + 32), ∀ i < 32,
    mid ((c.copy b m).output j + word i) = m (entry m (c.tx + 32) j + word i)
  rows : Rows (c.copy b m) mid c.index ptr (word (removeCodeSeparators code).length)
    (isSingle method.toUInt32 && !isNone method.toUInt32)
    (isNone method.toUInt32 || isSingle method.toUInt32) heap
  ins : readLE heap (c.sp + 80) 8 =
    if anyoneCanPay method.toUInt32 then b.ins + word (8 * c.index) else b.ins
  numIn : readLE heap (c.sp + 88) 8 =
    if anyoneCanPay method.toUInt32 then 1 else word (count m (c.tx + 8))
  outs : readLE heap (c.sp + 104) 8 = b.outs
  numOut : readLE heap (c.sp + 112) 8 = word (keptOutputs (c.copy b m) c.index method)

private theorem Ready.at_ (ready : Ready p H S c method ptr
      (word (removeCodeSeparators code).length) cap m b s)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length)
    (signed : Signed (c.copy b m) s.mem c.index ptr (word (removeCodeSeparators code).length)
      c.thread method t) : At p H S c code method ptr m b s.mem t.mem := by
  have calm := ready.edited frame signed
  have same : H.live t.mem = H.live s.mem := (H.view _ _ fun x mine =>
    ready.spared frame signed (H.self _ _ mine) (frame.records x mine)).1
  have clear (off : Nat) (fits : off + 8 ≤ 296)
      (gap : off + 8 ≤ 80 ∨ 104 ≤ off ∧ off + 8 ≤ 112 ∨ 120 ≤ off) :
      Clear (c.copy b m).edits (c.sp + BitVec.ofNat 64 off) 8 := by
    intro r mem
    simp only [Copy.edits, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · apply DisjointRead.atOffsets
      intro j
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega
    · apply DisjointRead.atOffsets
      intro j
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega
    exact (ready.place.frame r mem).field off 8 fits
  have keep (off : Nat) (fits : off + 8 ≤ 296)
      (gap : off + 8 ≤ 80 ∨ 104 ≤ off ∧ off + 8 ≤ 112 ∨ 120 ≤ off) :=
    signed.writes.read (clear off fits gap)
  exact {
    place := ready.place
    fixed := ready.fixed.after ready.place (edits_writes signed.writes)
    calm := calm
    held := fun r mem i hi => off_held frame ((ready.read r mem).2 i hi)
      (GoHeap.fresh_safe src.env.whole (ready.fresh r mem i hi)
        (by rw [same]; exact ready.live r mem i hi))
      (src.env.free_off frame (ready.fresh r mem i hi))
    version := (congrArg _ (keep 72 (by decide) (by decide))).trans ready.version
    lockTime := (congrArg _ (keep 128 (by decide) (by decide))).trans ready.lockTime
    input := ready.input
    output := ready.output
    rows := signed.rows
    ins := signed.ins
    numIn := signed.numIn
    outs := (keep 104 (by decide) (by decide)).trans ready.head.outs
    numOut := signed.numOut }

variable {mid : Memory}

/-- The position in the original transaction of an input of the edited copy. -/
private def origin (c : Call) (method : UInt8) (j : Nat) : Nat :=
  if anyoneCanPay method.toUInt32 then c.index else j

private theorem At.numIn_eq (h : At p H S c code method ptr m b mid heap) :
    count heap (c.sp + 72 + 8) =
      if anyoneCanPay method.toUInt32 then 1 else count m (c.tx + 8) := by
  have few := h.place.inputs
  have eq : count heap (c.sp + 72 + 8) = (readLE heap (c.sp + 88) 8).toNat := by
    rw [count, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [eq, h.numIn]
  split
  · rfl
  exact Nat.mod_eq_of_lt (Nat.lt_trans few (by decide))

private theorem At.numOut_eq (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) : count heap (c.sp + 72 + 32) =
      if isNone method.toUInt32 then 0 else
        if isSingle method.toUInt32 then c.index + 1 else count m (c.tx + 32) := by
  have few : count m (c.tx + 32) < 2 ^ 60 := h.place.outputs
  have eq : count heap (c.sp + 72 + 32) = (readLE heap (c.sp + 112) 8).toNat := by
    rw [count, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have regular := src.regular
  rw [eq, h.numOut]
  refine word_small ?_
  rw [keptOutputs]
  split
  · decide
  split
  · rename_i single
    have : c.index < count m (c.tx + 32) := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    omega
  exact Nat.lt_trans few (by decide)

private theorem At.origin_lt (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (lt : j < count heap (c.sp + 72 + 8)) :
    origin c method j < count m (c.tx + 8) := by
  rw [h.numIn_eq] at lt
  unfold origin
  split
  · exact src.valid
  rename_i no
  rwa [ite_eq_right no] at lt

private theorem At.entry_in (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (lt : j < count heap (c.sp + 72 + 8)) :
    entry heap (c.sp + 72 + 8) j = (c.copy b m).input (origin c method j) := by
  refine Eq.trans ?_ (h.fixed.ins _ (h.origin_lt src lt))
  rw [h.numIn_eq] at lt
  rw [Spend.TxRead.entry, show c.sp + 72 + 8 = c.sp + 80 from BitVec.add_assoc _ _ _, h.ins]
  unfold origin
  split at lt
  · rename_i one
    obtain rfl : j = 0 := by omega
    rw [ite_eq_left one, ite_eq_left one]
    exact congrArg (readLE heap · 8) (BitVec.add_zero _)
  rename_i no
  rw [ite_eq_right no, ite_eq_right no]
  rfl

private theorem At.numOut_le (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (lt : j < count heap (c.sp + 72 + 32)) :
    j < count m (c.tx + 32) := by
  rw [h.numOut_eq src] at lt
  have regular := src.regular
  split at lt
  · omega
  split at lt
  · rename_i single
    have : c.index < count m (c.tx + 32) := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    omega
  exact lt

private theorem At.entry_out (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (lt : j < count heap (c.sp + 72 + 32)) :
    entry heap (c.sp + 72 + 32) j = (c.copy b m).output j := by
  refine Eq.trans ?_ (h.fixed.outs _ (h.numOut_le src lt))
  rw [Spend.TxRead.entry, show c.sp + 72 + 32 = c.sp + 104 from BitVec.add_assoc _ _ _, h.outs]
  rfl

/-- Bytes that agree decode to the same field. -/
private theorem read_through {row src : Word} {width off n : Nat}
    (same : ∀ i < width, heap (row + word i) = m (src + word i)) (fits : off + n ≤ width) :
    readLE heap (row + BitVec.ofNat 64 off) n = readLE m (src + BitVec.ofNat 64 off) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      show heap (row + BitVec.ofNat 64 (off + n)) = m (src + BitVec.ofNat 64 (off + n)) from
        same _ (by omega)]

private theorem argument_through {row src : Word} {width : Nat}
    (same : ∀ i < width, heap (row + word i) = m (src + word i)) {n : Word}
    (fits : n.toNat ≤ width) : ShaReply.argument heap row n = ShaReply.argument m src n := by
  unfold ShaReply.argument
  congr 1
  funext i
  rw [same _ (by omega)]

/-- A slice of length zero is empty. -/
private theorem empty_slice {a : Word} (len : readLE heap (a + 8) 8 = 0) :
    Spend.TxRead.script heap a = emptyScript := by
  refine congrArg Script.mk (Subtype.ext ?_)
  change Spend.TxRead.slice heap a = []
  rw [Spend.TxRead.slice, len]
  rfl

private theorem At.row_in (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (lt : q < count m (c.tx + 8)) :
    Spend.TxRead.input heap ((c.copy b m).input q) =
      Spend.LegacyInputs.replace src.script c.index method.toUInt32 q
        (Spend.TxRead.input m (entry m (c.tx + 8) q)) := by
  have row := h.rows.input q lt
  have copied := h.input q lt
  have small := src.short
  have point (i : Nat) (hi : i < 40) : heap ((c.copy b m).input q + word i) =
      m (entry m (c.tx + 8) q + word i) := (row.outpoint i hi).trans (copied i (by omega))
  have vout := read_through (off := 32) (n := 4) point (by decide)
  have seq := read_through (off := 88) (n := 4) copied (by decide)
  have script : Spend.TxRead.script heap ((c.copy b m).input q + 40) =
      if q == c.index then src.script else emptyScript := by
    have at_ := row.ptr
    have len := row.len
    by_cases same : q = c.index
    · rw [ite_eq_left same] at at_ len
      rw [ite_eq_left (beq_iff_eq.mpr same)]
      refine congrArg Script.mk (Subtype.ext ?_)
      refine Spend.TxRead.readSlice at_ ?_ (small.trans (by decide)) fun i hi => ?_
      · rw [BitVec.add_assoc]
        exact len
      exact (h.calm.byte (src.own.2 i hi)).trans (src.bytes i hi)
    rw [ite_eq_right same] at len
    rw [ite_eq_right (by simpa using same)]
    exact empty_slice (by rw [BitVec.add_assoc]; exact len)
  unfold Spend.TxRead.input Spend.LegacyInputs.replace
  rw [script, show readLE heap ((c.copy b m).input q + 32) 4 = _ from vout, row.sequence,
    show readLE mid ((c.copy b m).input q + 88) 4 = _ from seq]
  simp only [TxIn.mk.injEq]
  refine ⟨congrArg (fun id => (⟨id, _⟩ : OutPoint))
    (Subtype.ext (argument_through point (by decide))), trivial, ?_⟩
  rw [show (q == c.index) = decide (q = c.index) from rfl, Bool.and_comm]
  split <;> rfl

/-- An output record is blank or a copy. -/
private theorem At.out_cases (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (lt : j < count heap (c.sp + 72 + 32)) :
    ((isSingle method.toUInt32 = true ∧ j < c.index) ∧
      readLE heap ((c.copy b m).output j) 8 = -1 ∧
      readLE heap ((c.copy b m).output j + 16) 8 = 0) ∨
    (¬(isSingle method.toUInt32 = true ∧ j < c.index) ∧
      ∀ i < 32, heap ((c.copy b m).output j + word i) = m (entry m (c.tx + 32) j + word i)) := by
  have old := h.numOut_le src lt
  have row := h.rows.output j old
  have none : isNone method.toUInt32 = false := by
    rw [h.numOut_eq src] at lt
    by_contra yes
    rw [ite_eq_left (by simpa using yes)] at lt
    omega
  rw [none] at row
  by_cases blank : isSingle method.toUInt32 = true ∧ j < c.index
  · obtain ⟨value, _, len⟩ := row.blank (by simp [blank])
    exact .inl ⟨blank, value, len⟩
  exact .inr ⟨blank, fun i hi =>
    (row.same (by simpa using blank) i hi).trans (h.output j old i hi)⟩

private theorem At.row_out (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (lt : j < count heap (c.sp + 72 + 32)) :
    Spend.TxRead.output heap ((c.copy b m).output j) =
      if isSingle method.toUInt32 ∧ j < c.index then blankOutput else
        Spend.TxRead.output m (entry m (c.tx + 32) j) := by
  have old := h.numOut_le src lt
  rcases h.out_cases src lt with ⟨blank, value, len⟩ | ⟨blank, through⟩
  · rw [ite_eq_left blank, Spend.TxRead.output, value,
      empty_slice (by rw [BitVec.add_assoc]; exact len)]
    rfl
  have value := read_through (off := 0) (n := 8) through (by decide)
  have ptr := read_through (off := 8) (n := 8) through (by decide)
  have len := read_through (off := 16) (n := 8) through (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at value
  rw [ite_eq_right blank, Spend.TxRead.output, Spend.TxRead.output, value]
  refine congrArg (TxOut.mk _) (congrArg Script.mk (Subtype.ext ?_))
  change Spend.TxRead.slice heap ((c.copy b m).output j + 8) =
    Spend.TxRead.slice m (entry m (c.tx + 32) j + 8)
  rw [Spend.TxRead.slice, Spend.TxRead.slice, BitVec.add_assoc, BitVec.add_assoc]
  rw [show readLE heap ((c.copy b m).output j + 8) 8 = _ from ptr,
    show readLE heap ((c.copy b m).output j + (8 + 8)) 8 = _ from len]
  have lock := src.env.tx.lock j old
  unfold ShaReply.argument
  congr 1
  funext i
  refine congrArg UInt8.ofBitVec (h.calm.byte (lock.2 _ ?_))
  have small := i.isLt
  rwa [count, BitVec.add_assoc]

private theorem At.edited (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) :
    Spend.TxRead.Edited m heap c.tx c.work c.index src.script method.toUInt32 where
  version := h.version
  lockTime := by
    rw [show c.work + 56 = c.sp + 128 from BitVec.add_assoc _ _ _]
    exact h.lockTime
  numIn := h.numIn_eq
  numOut := h.numOut_eq src
  input j hj := by
    rw [show entry heap (c.work + 8) j = _ from h.entry_in src hj]
    exact h.row_in src (h.origin_lt src hj)
  output j hj := by
    rw [show entry heap (c.work + 32) j = _ from h.entry_out src hj]
    exact h.row_out src hj

private theorem empty_span {P : Word → Prop} {a : Word} : Span P a 0 :=
  ⟨a.isLt.le, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- A byte that the caller owns is held. -/
private theorem At.caller (h : At p H S c code method ptr m b mid heap)
    (frame : Frame p H S c size) {a : Word} {n : Nat} (span : Span (Input p H S c m) a n) :
    Span (Held p H S c heap) a n := span.mono fun x input => by
  have now := input.after h.calm
  exact off_held frame now.read now.safe now.away

private theorem At.lock (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length)
    (hj : j < count heap (c.sp + 72 + 32)) : Span (Held p H S c heap)
      (readLE heap ((c.copy b m).output j + 8) 8) (count heap ((c.copy b m).output j + 8)) := by
  have old := h.numOut_le src hj
  have at_ : count heap ((c.copy b m).output j + 8) =
      (readLE heap ((c.copy b m).output j + 16) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  rcases h.out_cases src hj with ⟨_, _, len⟩ | ⟨_, through⟩
  · rw [at_, len]
    exact empty_span
  have ptr : readLE heap ((c.copy b m).output j + 8) 8 =
      readLE m (entry m (c.tx + 32) j + 8) 8 :=
    read_through (off := 8) (n := 8) through (by decide)
  have len : readLE heap ((c.copy b m).output j + 16) 8 =
      readLE m (entry m (c.tx + 32) j + 16) 8 :=
    read_through (off := 16) (n := 8) through (by decide)
  have size : count m (entry m (c.tx + 32) j + 8) =
      (readLE m (entry m (c.tx + 32) j + 16) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  have span := h.caller frame (src.env.tx.lock j old)
  rwa [size, ← len, ← at_, ← ptr] at span

private theorem At.unlock (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length)
    (lt : q < count m (c.tx + 8)) : Span (Held p H S c heap)
      (readLE heap ((c.copy b m).input q + 40) 8) (count heap ((c.copy b m).input q + 40)) := by
  have row := h.rows.input _ lt
  have at_ : count heap ((c.copy b m).input q + 40) =
      (readLE heap ((c.copy b m).input q + 48) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  rw [at_, row.len, row.ptr]
  split
  · rw [word_small (src.short.trans (by decide))]
    exact h.caller frame src.own
  exact empty_span

private theorem At.header (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length) :
    Span (Held p H S c heap) c.work 64 := by
  have here := src.env.after frame h.calm
  have area := here.area.1
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Call.work, BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  have at_ : c.work + word i = c.sp + word (72 + i) := by
    rw [Call.work, BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have deep := frame.deep
  have bound := c.sp.isLt
  rw [show c.work + BitVec.ofNat 64 i = _ from at_]
  refine ⟨?_, here.area.2 _ (by omega), ?_, ?_⟩
  · exact (h.place.read.2 (72 + i) (by omega))
  · rw [BitVec.toNat_sub, below_nat (by omega), word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
  omega

private theorem At.spans (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length) :
    Spans (Held p H S c heap) heap c.work := by
  have base : c.work + 8 = c.sp + 80 := BitVec.add_assoc _ _ _
  have outs : c.work + 32 = c.sp + 104 := BitVec.add_assoc _ _ _
  have block {r : Word × Nat} (mem : r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)))
      (fits : r.1.toNat + r.2 ≤ 2 ^ 64) : Span (Held p H S c heap) r.1 r.2 :=
    ⟨fits, h.held r mem⟩
  have ins : Span (Held p H S c heap) b.ins (8 * count m (c.tx + 8)) :=
    block (r := (b.ins, _)) (by simp [Clone.Blocks.ranges]) h.place.ins.1
  have outTable : Span (Held p H S c heap) b.outs (8 * count m (c.tx + 32)) :=
    block (r := (b.outs, _)) (by simp [Clone.Blocks.ranges]) h.place.outs.1
  have inRow : Span (Held p H S c heap) b.inRow (96 * count m (c.tx + 8)) :=
    block (r := (b.inRow, _)) (by simp [Clone.Blocks.ranges]) h.place.inRow.1
  have outRow : Span (Held p H S c heap) b.outRow (32 * count m (c.tx + 32)) :=
    block (r := (b.outRow, _)) (by simp [Clone.Blocks.ranges]) h.place.outRow.1
  have valid := src.valid
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact h.header src frame
  · rw [show count heap (c.work + 8) = _ from h.numIn_eq, base, h.ins]
    split
    · exact ins.field _ 8 (by omega)
    exact ins
  · rw [outs, h.outs, ← outs]
    have fewer : count heap (c.work + 32) ≤ count m (c.tx + 32) := by
      by_contra! more
      exact absurd (h.numOut_le src more) (Nat.lt_irrefl _)
    have wide := outTable.1
    exact ⟨by omega, fun i hi => outTable.2 i (by omega)⟩
  · rw [show entry heap (c.work + 8) j = _ from h.entry_in src hj]
    exact row_span inRow (h.origin_lt src hj)
  · rw [show entry heap (c.work + 32) j = _ from h.entry_out src hj]
    exact row_span outRow (h.numOut_le src hj)
  · rw [show entry heap (c.work + 8) j = _ from h.entry_in src hj]
    exact h.unlock src frame (h.origin_lt src hj)
  rw [show entry heap (c.work + 32) j = _ from h.entry_out src hj]
  exact h.lock src frame hj

private theorem At.lined (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) : Aligned heap c.work := by
  have even := h.place.aligned
  have ins : b.ins.toNat % 8 = 0 := h.place.insAligned
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · change c.sp.toNat % 8 = 0 at even
    rw [Call.work, BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  · rw [show c.work + 8 = c.sp + 80 from BitVec.add_assoc _ _ _, h.ins]
    split
    · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    exact ins
  · rw [show c.work + 32 = c.sp + 104 from BitVec.add_assoc _ _ _, h.outs]
    exact h.place.outsAligned
  · rw [show entry heap (c.work + 8) j = _ from h.entry_in src hj]
    exact row_aligned h.place.inAligned (by decide)
  rw [show entry heap (c.work + 32) j = _ from h.entry_out src hj]
  exact row_aligned h.place.outAligned (by decide)

/-- The edited copy at the allocation of the result. -/
structure Work (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (tx : TxBody)
    (m : Memory) : Prop where
  /-- It decodes to the transaction that is signed. -/
  body : Spend.TxRead.body m c.work = tx
  /-- All its bytes stay in place until the hash is computed. -/
  spans : Spans (Held p H S c m) m c.work
  /-- It is aligned. -/
  lined : Aligned m c.work

/-- After the edits the copy is the transaction that the legacy hash signs. -/
theorem Ready.work (ready : Ready p H S c method ptr
      (word (removeCodeSeparators code).length) cap m b s)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length)
    (signed : Signed (c.copy b m) s.mem c.index ptr (word (removeCodeSeparators code).length)
      c.thread method t) :
    Work p H S c (Spend.LegacySigning.modified (Spend.TxRead.body m c.tx) c.index src.script
      method.toUInt32) t.mem :=
  have h := ready.at_ src frame signed
  ⟨(h.edited src).body src.valid src.regular, h.spans src frame, h.lined src⟩

end BtcLean.Impl.ISA.RV64.Legacy
